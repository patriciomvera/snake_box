import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s30239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 90117) (lf 90117)) (node (lf 10625612834976808763408) (lf 7527109337371195686940) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685058205) (lf 1103509465343000646) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 7305793449980110340134) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 918833285130879028) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489704943750) (lf 828737103596027912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 8560289157077627813956) (lf 16712016101) (lf 16712016101))) (node (node (lf 83417800140907063963435012) (lf 954862082686615563) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 8634112156672061128762) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 7305676342096147333132) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 101715094462601) (lf 702645109048705048) (lf 101715094462601) (lf 101715094462601)) (node (lf 30239992635415) (lf 1103483072902791176) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 7453367393773962166294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 4362592305) (lf 7453115184498247565320) (lf 4362592305) (lf 4362592305)) (node (lf 13134550210374361710628) (lf 891806190077001770) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8486466143189543338036) (lf 58827831877675) (lf 58827831877675)) (node (lf 7046995977) (lf 8781541966586139164680) (lf 7046995977) (lf 7046995977)) (lf 129207784521898)) (node (node (lf 117110136283269) (lf 954865384644313146) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 981902372551442496) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 8191237151226128269324) (lf 5704933443) (lf 5704933443)) (lf 16577650871)) (node (node (lf 102814874558611) (lf 8412526029114077249560) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 1103478675661520916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 7305703371390492999706) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 8412535047308448284716) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 675614716802023432) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 855785090176237624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 963853892201398296) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 981884780365217846) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 6789068428839538032652) (lf 129206509478091) (lf 129206509478091)) (lf 16040943847)) (node (node (lf 118209782161559) (lf 126452897726528) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 8634031101774372962380) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 8560009907512451268628) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16376365244)) (node (node (lf 1279038238836817932) (lf 7896161310237346398232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511308769138242404376) (lf 134701180977188) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1810637) (lf 7453250305681208459296) (lf 1810637) (lf 1810637)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 9150566939844758159404) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839618) (lf 738665111048454152) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266394278) (lf 891817185193279550) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 9150639002936354357302) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 7231799293808627335180) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1666396739890462770)) (node (node (lf 48929945346057) (lf 1117009263874179083) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517816152213) (lf 9150639019429028773972) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 6125057705276382412822) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 7895981168451274506268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559987) (lf 1103489673193881656) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827023) (lf 765702102512386084) (lf 1827023) (lf 1827023)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 963856087936139292) (lf 10805813393) (lf 10805813393)) (node (lf 35738356244535) (lf 134705073340504) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 891803991053746214) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637717129) (lf 1026919677798383668) (lf 15637717129) (lf 15637717129)) (node (lf 4765294601) (lf 855758701897170952) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545429098570) (lf 999907975236354118) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108257235091) (lf 1026919677798285323) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 963882476215304256) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 7453277316283856453644) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 6789122479188201341064) (lf 6641602569237720039448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93694038668630720082395158) (lf 134699301863432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901719) (lf 891795194960723990) (lf 8120901719) (lf 8120901719)) (lf 3391763))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 55528357404707) (lf 9150611967044938924060) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362477601) (lf 5682263782215928414216) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 7305766433879904206896) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 100064618266635) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 8634103146174271488052) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047159817) (lf 999873890375827464) (lf 7047159817) (lf 7047159817)) (lf 1648378493627318318)) (node (node (lf 7822230218758660702340) (lf 981886979388424203) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 1117010363385823296) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 8560181039900245147660) (lf 14430150867) (lf 14430150867)) (lf 8121032761)) (node (node (lf 119857237680274) (lf 9150404799263056248856) (lf 119857237680274) (lf 119857237680274)) (node (lf 1515577) (lf 134700107235348) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 828746999737548826) (lf 122610245066955) (lf 122610245066955)) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 918828887084367916) (lf 15369412773) (lf 15369412773)) (node (lf 6778560579) (lf 7453178234893030866952) (lf 6778560579) (lf 6778560579)) (node (lf 128108608643271) (lf 882806687940509752) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 1116992771199598646) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314800843) (lf 7453151215494289850380) (lf 129207314800843) (lf 129207314800843)) (lf 16040927409)) (node (node (lf 7896026202252887867526) (lf 136348502523968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 882786896194338836) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16040845503)) (node (node (lf 103914654638235) (lf 8412679151501408124952) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622839) (lf 134701315129382) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 7453313356075991760928) (lf 14832738461) (lf 14832738461)) (lf 3211559))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 9150638997438796218412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 747672310303211528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 891820483728162884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 94567060209708) (lf 12013723795) (lf 12013723795)) (node (lf 846771849111306380) (lf 981886979388473402) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027460) (lf 6272586616372495335436) (lf 120960038027460) (lf 120960038027460)) (lf 2007219)) (node (node (lf 48929945329673) (lf 1117010363385823243) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424759972) (lf 9150639020528540401750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 7010501420816051503126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 6375612447) (lf 6715425576528734748700) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 1103509464403476536) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967087265) (lf 7305766427282834440228) (lf 14967087265) (lf 14967087265)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1053928081825726492) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 5460866824533992112136) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 7305703380186586021930) (lf 15772442819) (lf 15772442819))) (node (node (lf 918820095555379332) (lf 3539315) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15637880969) (lf 8412634130898297126964) (lf 15637880969) (lf 15637880969)) (node (lf 7047159879) (lf 882780299661443080) (lf 7047159879) (lf 7047159879)) (node (lf 13355938164155175485482) (lf 130849266401360) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516339658901) (lf 100064618348598) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 1053954470104891456) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 7453313345080875483148) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 828750302635278472) (lf 9150359763266782461976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107957911) (lf 1103463281961631756) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 909809594007109654) (lf 5973385241) (lf 5973385241)) (lf 3162391))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 6715425585324827770924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97322144410151951708749891) (lf 7305577260705321746440) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 882802289357127728) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187857) (lf 774702701744422923) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 9150639001836842729524) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979623499) (lf 1071931485487562760) (lf 58829979623499) (lf 58829979623499)) (lf 16040943847)) (node (node (lf 47830836387863) (lf 116557292929088) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 1117012562409111616) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 7231799298206673846292) (lf 14698602707) (lf 14698602707)) (lf 136905708437736)) (node (node (lf 1286173) (lf 954846689523925016) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 1103478676466827296) (lf 35737953558553) (lf 35737953558553)) (node (lf 999920078253867162) (lf 7453376403172240179226) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473693))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 1026915279751872556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 7305631303900850290696) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 909828285167910968) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 85766202163211) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 8634031089679745056822) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173398221003) (lf 8559955859918876213260) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15973810352)) (node (node (lf 18143619768341) (lf 963886877550231636) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638464533) (lf 9150639015030982262860) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 891794095985967124) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 15973728446)) (node (node (lf 103914654638229) (lf 9150611964845915668504) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622809) (lf 1103483075184492586) (lf 16711622809) (lf 16711622809)) (node (lf 1576312102422429726) (lf 882793493264105504) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3326247))) (node (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (node (lf 15637733541) (lf 7896026217641687826484) (lf 15637733541) (lf 15637733541)) (node (lf 6912925767) (lf 765686708812726280) (lf 6912925767) (lf 6912925767)) (node (lf 8121032807) (lf 8781541999571487998020) (lf 8121032807) (lf 8121032807))) (node (node (lf 7748434236364146507923) (lf 1116987274648551468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 1116994970222854202) (lf 3288719399) (lf 3288719399)) (node (lf 120960037978252) (lf 693631313797922828) (lf 120960037978252) (lf 120960037978252)) (lf 1859795)) (node (node (lf 84628054252200188107210772) (lf 1117018059967332363) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9002857885867424645268) (lf 9150621013826612281444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 6494019608349008805910) (lf 135804653068487) (lf 135804653068487)) (lf 3260681)) (node (node (lf 4228112407) (lf 8412526031313100505116) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221082) (lf 1103490773510832196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1818784) (lf 882795692824231972) (lf 1818784) (lf 1818784)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228145) (lf 6272523563778688778248) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731139264581) (lf 855777393594843178) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 1044936279761125512) (lf 8043735278220454035508) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047094341) (lf 891787498379329544) (lf 7047094341) (lf 7047094341)) (lf 129207851638955)) (node (node (lf 117110136316053) (lf 1026920777309929483) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 1026937269984591936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525584) (lf 7453340366678639755276) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2023639)) (node (node (lf 50031738724379) (lf 7527082313574408159256) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 134699570298892) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7231844337501482516506) (lf 52232909840411) (lf 52232909840411)) (lf 3293463))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 8633886968994110799916) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 6789077433839769534472) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 891809488611885104) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 83571943931928) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064430763) (lf 9150422830154240180278) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99740291233317385855918090) (lf 6051198665889813790732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1958119)) (node (node (lf 84023517546404981246148614) (lf 119852807749643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840787) (lf 1053968763756265536) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 136905574121656)) (node (node (lf 18143888187405) (lf 1035911484024553496) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023605) (lf 1103483074781839396) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 909811792493494298) (lf 14832853205) (lf 14832853205)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 9150503889449974857772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 6272631650169745866760) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1071957873766629432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812111379) (lf 963856087935844363) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 9150566945342316298294) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 6051207673089068548108) (lf 44535388921925) (lf 44535388921925)) (lf 974899)) (node (node (lf 18143619768329) (lf 1026937269984591883) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 8634103163766457532500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 693636811892932630) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 6715389547731715719196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 32439015923739) (lf 1103486374122078256) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 1044923081460219936) (lf 14967070927) (lf 14967070927)) (lf 3309867))) (node (node (node (lf 81000834017446539126980612) (lf 3457387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 9150404814656219037748) (lf 12416508041) (lf 12416508041)) (node (lf 963883583311200390) (lf 792708306576998408) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016103) (lf 999906875724660804) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004497941) (lf 837768490630152203) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 8634040099078023069754) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 720652912099065868) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 84122774184073) (lf 1117021358502264843) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930791) (lf 1103463281693196296) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917328870719638) (lf 7453313350578433622038) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244301)) (node (node (lf 35736342749213) (lf 7822239228152575868956) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107381) (lf 1103509465208782916) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 90165859713060) (lf 7181475939) (lf 7181475939)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 10625612834976674545680) (lf 9150422815860589019164) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12684992669) (lf 1103512763877933126) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 882796791798988838) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815461) (lf 954862082686713908) (lf 15637815461) (lf 15637815461)) (node (lf 5436399685) (lf 828737104132898824) (lf 5436399685) (lf 5436399685)) (node (lf 2040041) (lf 909835982286176326) (lf 2040041) (lf 2040041))) (node (node (lf 83418980732527781374738436) (lf 963869285364187188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 9150620990736868098106) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 765688908372852748) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 88520954912905) (lf 7822122132363240767512) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 1103489669972656136) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 882787995705966614) (lf 5973401685) (lf 5973401685)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 4362592289) (lf 630578719991365640) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 1044928579018358826) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 9150548929844295155764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159889) (lf 909801896888844296) (lf 7047159889) (lf 7047159889)) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 954865381221548043) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450159) (lf 1026938369496236096) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 8560172032700990390284) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 120407060603027) (lf 8486313005409049673752) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1103483073708097556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 7453277323980437848090) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 9150404810258172526636) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 8559964864919107715080) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 7305793459875714990136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 1026904284635267083) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1026920777310011446) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 7010429357724455305228) (lf 120410282221763) (lf 120410282221763)) (lf 16040943823)) (node (node (lf 118209782145171) (lf 126450682822667) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 9150539935839179931724) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 828743701202665492) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577847519)) (node (node (lf 1279039888305586188) (lf 8043735262827291246616) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 1103509463061299236) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 7305703374689027883040) (lf 1810589) (lf 1810589)) (lf 3227941))) (node (node (node (lf 10268778629) (lf 3424613) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 8486529189186280128556) (lf 12282355879) (lf 12282355879)) (node (lf 954875284410613892) (lf 738665111585325064) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8781695141208057757862) (lf 891817185730150462) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013707411) (lf 1116978477548142603) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123812) (lf 918836583665762362) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 7305586270103599759372) (lf 112713566560397) (lf 112713566560397)) (lf 2023669)) (node (node (lf 48932092846103) (lf 981902375571374166) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447573) (lf 9150566962934502342742) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 6272631657866327261206) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 8486276978811053899804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105016045559979) (lf 1103490772705525816) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070935) (lf 792723700276658212) (lf 14967070935) (lf 14967070935)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 10805780625) (lf 981870486714056732) (lf 10805780625) (lf 10805780625)) (node (lf 11732417495893935505438) (lf 134705744511064) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 891803991590617126) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 3424627) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 1035926877187342388) (lf 12416589961) (lf 12416589961)) (node (lf 5973352519) (lf 7305793433487435923464) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098538) (lf 1044943972181147718) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339626131) (lf 1116991672695062580) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 981896874993221696) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 792710506137124876) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 720660063086346376) (lf 774702703086764056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407855638) (lf 134699301928968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 891795195497594902) (lf 5973401625) (lf 5973401625)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 8634112140179386712092) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 855780692129726512) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695879) (lf 126452897726475) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 9150611980239078457396) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101532535098593296452) (lf 1044909887320621064) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 13503516619794991923246)) (node (node (lf 7822230220957683957892) (lf 1116994971229945914) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450129) (lf 1026940568519524416) (lf 1450129) (lf 1450129)) (node (lf 14698586323) (lf 76971720179724) (lf 14698586323) (lf 14698586323)) (lf 8120901689)) (node (node (lf 119859250954395) (lf 837753097870065688) (lf 119859250954395) (lf 119859250954395)) (node (lf 35737953558581) (lf 1103472078725873686) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066907) (lf 7305766421785276301338) (lf 122610245066907) (lf 122610245066907)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 954857684640202796) (lf 15369281669) (lf 15369281669)) (node (lf 5704884293) (lf 693629114774667272) (lf 5704884293) (lf 5704884293)) (node (lf 131407277777095) (lf 891813886658396216) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 810733698323546123) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458380) (lf 8412634131997808754742) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 666609716033650700) (lf 129207314768067) (lf 129207314768067)) (lf 1949928)) (node (node (lf 963870386017198214) (lf 1117004865827602439) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 882786896731209748) (lf 117112149942421) (lf 117112149942421)) (lf 16510730462)) (node (node (lf 103914386186381) (lf 9150548914451132366872) (lf 103914386186381) (lf 103914386186381)) (node (lf 136901614297241) (lf 134701315194918) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 7305766425083811184672) (lf 1826911) (lf 1826911)) (lf 3227943))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 819754092523339828) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276964839556) (lf 747672310840082440) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908841) (lf 891820484265033796) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 94562295316491) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 1026922976333267002) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713499443340) (lf 7231817308207136849932) (lf 112713499443340) (lf 112713499443340)) (lf 2023651)) (node (node (lf 48932092846101) (lf 1035947767908483083) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857885867424759956) (lf 9150612001129799385178) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 7305649325995941199894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178761)) (node (node (lf 2080595991) (lf 810733699129049116) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 1103489673596534846) (lf 105015911276699) (lf 105015911276699)) (node (lf 1818844) (lf 855774095059959844) (lf 1818844) (lf 1818844)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1116978477548437532) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 5682227753418909384712) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 792726998811541546) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 828759099600830600) (lf 8633995059783214399540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973270537) (lf 8191237149027105013768) (lf 5973270537) (lf 5973270537)) (lf 131407411962059)) (node (node (lf 117108525703317) (lf 100059853537291) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1117004865827602496) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 828739302619283468) (lf 16040845519) (lf 16040845519)) (lf 16712130775)) (node (node (lf 828750302635262088) (lf 6715425574329711493144) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015777091751) (lf 1103475376589717516) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 8781559988681230073878) (lf 66526426865689) (lf 66526426865689)) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3539277) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 810742495222071340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 666607517010395144) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867796758692) (lf 882802289893998640) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1140957193) (lf 819738704125280280) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 837769590544482358) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174300739) (lf 5534689831825006821388) (lf 58829174300739) (lf 58829174300739)) (lf 1958123)) (node (node (lf 47832447000599) (lf 116553870213131) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 1035953265466703936) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 7305586274501646270484) (lf 14430134467) (lf 14430134467)) (lf 1121531563521933496)) (node (node (lf 18143888236565) (lf 963853888912883736) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524816023607) (lf 1103486373048336416) (lf 66524816023607) (lf 66524816023607)) (node (lf 999920078253801626) (lf 891797393983979546) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490077))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1035922479140831276) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 720650712538939400) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 909828285704781880) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 792721505079361672) (lf 954848891969896476) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915728511147) (lf 9150539923744552026166) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053962173263995074) (lf 8781316788803793485836) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1900720)) (node (node (lf 13745439023113) (lf 963886874261880843) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387139475112869924) (lf 9150548947436481200212) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098995421161226388) (lf 81369766690836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135255903944894)) (node (node (lf 103914654638221) (lf 9150620972045170425880) (lf 103914654638221) (lf 103914654638221)) (node (lf 1116994424628740248) (lf 1103489672254357546) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1576312102153994270) (lf 891800692518862880) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162411))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 8043600170231632674868) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 765686709349597192) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032805) (lf 909834882774548548) (lf 8121032805) (lf 8121032805))) (node (node (lf 1220629) (lf 1116987273641295883) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 7822338323837052616762) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 693631314334793740) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 84628054252200188107210760) (lf 1053968763756265483) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 9150639028225121796196) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 6789194535126662774806) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 6375596055) (lf 9150395794262824747036) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 1103492972534120516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1802400) (lf 8191237164420267802660) (lf 1802400) (lf 1802400)) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3457347) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228129) (lf 6493884492663606050824) (lf 35738356228129) (lf 35738356228129)) (node (lf 57731139018789) (lf 7305793452179133595690) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (node (lf 1044936280432230536) (lf 8412670159695316156468) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436383241) (lf 891787498916200456) (lf 5436383241) (lf 5436383241)) (lf 130857656139978)) (node (node (lf 99516339626117) (lf 1116992772206690358) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369121227842879504) (lf 1035944469373550656) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 7305793435686459179020) (lf 1728595) (lf 1728595)) (lf 2023607)) (node (node (lf 85231410240267290920763402) (lf 7822230218754297856024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 134699570364428) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 7305631313796454940698) (lf 50033349713947) (lf 50033349713947)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 891809489148756016) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 83567178874891) (lf 2214731785) (lf 2214731785)) (node (lf 1053944578930204834) (lf 918834384642506806) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040911023)) (node (node (lf 84023517546408279848181766) (lf 125351036977159) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 1117019159478976576) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 7231844334202947633172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007261)) (node (node (lf 10477894764999764770828) (lf 1053925882802470936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 66524279119897) (lf 1103489671851704356) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 7305649331493499338784) (lf 14832853197) (lf 14832853197)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 8634031084182186917932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 6493992579054663139336) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 7305793463174249873470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 1812127763) (lf 1812127763)) (node (lf 103915460059277) (lf 8634103147273783115830) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 6272568601973985820684) (lf 44535388921869) (lf 44535388921869)) (lf 811091)) (node (node (lf 31338296188951) (lf 1035944469373550603) (lf 31338296188951) (lf 31338296188951)) (node (lf 1387139475112755220) (lf 9150611997831264501844) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 7231844335302459260950) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 774704902110019612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629418) (lf 1103489672657010736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1827035) (lf 6789149506826970382372) (lf 1827035) (lf 1827035)) (lf 3375405))) (node (node (node (lf 81000834017453136196747268) (lf 3506539) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15637880999) (lf 837768491032854580) (lf 15637880999) (lf 15637880999)) (node (lf 1035941177349128326) (lf 792708307113869320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908967) (lf 1044942872669454404) (lf 1908967) (lf 1908967))) (node (node (lf 46731190542357) (lf 98965106720820) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 9150548933142830039098) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 6789140486433576091660) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638441930775) (lf 1103472077786349576) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 828744800714293270) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 35736342732825) (lf 8633895967397272535068) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107373) (lf 1103512763743715396) (lf 12685107373) (lf 12685107373)) (node (lf 6778806339) (lf 1044925280483475492) (lf 6778806339) (lf 6778806339)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 918820090991345692) (lf 88521223381137) (lf 88521223381137)) (node (lf 851282596235411612) (lf 16442392656) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772459235) (lf 882796792335859750) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 963869282075672628) (lf 12416491657) (lf 12416491657)) (node (lf 5973270597) (lf 7231979435594699227144) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 108857557385286) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 963869282075574283) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702695) (lf 9150639005135377612858) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8560054939110678544396) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 65425170161703) (lf 1103490769484300296) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 882787996242837526) (lf 66526426882133) (lf 66526426882133)) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 9150566931048665137180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737953509409) (lf 630578720528236552) (lf 35737953509409) (lf 35737953509409)) (node (lf 1603338648727093284) (lf 7453313364872084783152) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 9150566944242804670516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973352457) (lf 909801897425715208) (lf 5973352457) (lf 5973352457)) (lf 61030076833871)) (node (node (lf 7822122132367603810436) (lf 963872583899070522) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686289) (lf 1035945568885194816) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 891789697402585100) (lf 5839151171) (lf 5839151171)) (lf 8121147449)) (node (node (lf 120409073885339) (lf 9150395792063801491480) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1103486372243030036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 7231952423892539605018) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 837764092986343468) (lf 15369347237) (lf 15369347237)) (node (lf 8338874188302428700867) (lf 5903651732698609958920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 7453367412465659838520) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 1116976278524854279) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 1035927976698970166) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 7231790286609372577804) (lf 129206375243971) (lf 129206375243971)) (lf 16040911055)) (node (node (lf 819738705199775878) (lf 128651921014848) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388643) (lf 9150548943038434689100) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 8191183112428646236180) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577847487)) (node (node (lf 88521223397525) (lf 8412670144302153367576) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107974297) (lf 1103489671985922086) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 7453277327278972731424) (lf 14832804045) (lf 14832804045)) (lf 3309861))) (node (node (node (lf 10268844169) (lf 3457381) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 7231871349203642138632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 104459510874174) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 810742494416699403) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 954865381221597242) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 7453160222693544607756) (lf 121509793849485) (lf 121509793849485)) (lf 2007267)) (node (node (lf 18143619751945) (lf 1035945568885194763) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150611998930776129622) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907479) (lf 6493992586751244533782) (lf 65427317907479) (lf 65427317907479)) (lf 3514795)) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 134702523088952) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 7010591500505180471332) (lf 14967070927) (lf 14967070927)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 88521156264080) (lf 1026906483658850332) (lf 88521156264080) (lf 88521156264080)) (node (lf 11732417495893667069982) (lf 134706147213400) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 91265371340838) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637881009) (lf 1053941275965259828) (lf 15637881009) (lf 15637881009)) (node (lf 7047094343) (lf 7453367386077380771848) (lf 7047094343) (lf 7047094343)) (node (lf 1630363545428901930) (lf 122052099637328) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117108525670547) (lf 1116991671687872523) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 1026932871938015296) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 7231952416195958210572) (lf 16040714443) (lf 16040714443)) (lf 7986667575)) (node (node (lf 828750302635278484) (lf 7822194189957278826520) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104703966975552176150) (lf 1103509461182251016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882073) (lf 8560181045397803286550) (lf 66526426882073) (lf 66526426882073)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 9150620974244193681436) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 6789068426640514777096) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004484) (lf 7305793455477668479024) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1695919) (lf 702645113813434392) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 8634112153373526245428) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532535097922191368) (lf 999873890375893000) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 1648378493358686254)) (node (node (lf 7822230220957885309060) (lf 1116994970222805003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 1035947767908483136) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1044912086343942156) (lf 14295916739) (lf 14295916739)) (lf 66527500640313)) (node (node (lf 981886983818403986) (lf 9150422813661565763608) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813337) (lf 1103489670912180246) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245001371) (lf 855768597501820954) (lf 122610245001371) (lf 122610245001371)) (lf 3391773))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 963864884029161516) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778626117) (lf 693629115311538184) (lf 6778626117) (lf 6778626117)) (node (lf 135805324288199) (lf 891813887195267128) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715081) (lf 819740897712504843) (lf 10805715081) (lf 10805715081)) (node (lf 1351104630041640972) (lf 8633995060882726027318) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981897982156300482) (lf 666609716570521612) (lf 981897982156300482) (lf 981897982156300482)) (lf 15973810352)) (node (node (lf 963870385950048390) (lf 1117004866834595916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6863008549520194945170) (lf 8634112166567665778764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330671253) (lf 7453376399873705295892) (lf 121510330671253) (lf 121510330671253)) (lf 16510730430)) (node (node (lf 121506572230797) (lf 8634058094784834912280) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 1103509463195516966) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938767) (lf 7305793446681575456800) (lf 52232909938767) (lf 52232909938767)) (lf 3260711))) (node (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 7527091336166825705524) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 8191246189211708604484) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 1035930175722225722) (lf 1433647) (lf 1433647)) (node (lf 120960038027404) (lf 7305604284502109274124) (lf 120960038027404) (lf 120960038027404)) (lf 2023635)) (node (node (lf 31338296188937) (lf 1117012563415990362) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002839869819446395028) (lf 9150621008329054142554) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 6272640665065582018582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211529)) (node (node (lf 4228112411) (lf 7822230220953321111580) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 134702925807678) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899970208) (lf 7305793448880598712356) (lf 14899970208) (lf 14899970208)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 8633995046589074866204) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 5903588682303826657288) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 7453313361573549899818) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044936280432230564) (lf 9150503893848021368884) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047012361) (lf 8560172030501967134728) (lf 7047012361) (lf 7047012361)) (lf 131407411962027)) (node (node (lf 99516071190661) (lf 954863182198259723) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 963886874261880896) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998051014) (lf 828739303156154380) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130743)) (node (node (lf 1269787) (lf 6862999526919656341528) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 1103489670241091596) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 82469278318614) (lf 8120901657) (lf 8120901657)) (lf 3227927))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 7822230229749414133804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 666607517547266056) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8191237171017337569328) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 819738698689216523) (lf 2214731789) (lf 2214731789)) (node (lf 837765199746654370) (lf 7527109351664846848054) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979639883) (lf 5682263784414951669772) (lf 58829979639883) (lf 58829979639883)) (lf 16040943823)) (node (node (lf 84022336846697872777953286) (lf 117656804573248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 1053967664244621376) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 675621313871790100) (lf 14430134419) (lf 14430134419)) (lf 136905708437688)) (node (node (lf 18143888236557) (lf 981868287690801176) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136281) (lf 1103489671583268896) (lf 66524279136281) (lf 66524279136281)) (node (lf 990912328639266970) (lf 891797394520850458) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522845))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 1053936877918748716) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 720650713075810312) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 101160975990840) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 954848888546885643) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 8486466144289054965814) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398212802) (lf 5682272791614206427148) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974947)) (node (node (lf 31337759301653) (lf 981901276059746388) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387139475112869908) (lf 9150566961834990714964) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1044916484390453268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 991297)) (node (node (lf 121506840682637) (lf 9150638986443679940632) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 1103490771766001706) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 891800693055733792) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195179))) (node (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 8412535051706494795828) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 7231916385199915925512) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 8191264203610218119236) (lf 15638257893) (lf 15638257893))) (node (node (lf 15944596496403) (lf 819754097288069172) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 7231844329804901122060) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 84628054252200188107194376) (lf 1117019159478976523) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772796967) (lf 9150639029324633423974) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 7305703369191469744150) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 6375858207) (lf 819740898383806492) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 134703328395332) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859683) (lf 891802891542118436) (lf 1859683) (lf 1859683)) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 4362592313) (lf 7231754255613330292744) (lf 4362592313) (lf 4362592313)) (node (lf 1603338648727339076) (lf 882798990822244394) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 9150539922645040398388) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047159877) (lf 8191246156226359771144) (lf 7047159877) (lf 7047159877)) (lf 130857656139946)) (node (node (lf 117108525670533) (lf 102263641604154) (lf 117108525670533) (lf 117108525670533)) (node (lf 1369129474381430800) (lf 1053958868151468096) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839167571) (lf 882782498147827724) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 85232590831888008332066826) (lf 7896017195049270280216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1103509461450686476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 7305649328194964455450) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 819749694476828716) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 96762929479728) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 954846692946640920) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064422562) (lf 954863182198341686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813212455107) (lf 6272559594774731063308) (lf 113813212455107) (lf 113813212455107)) (lf 1958095)) (node (node (lf 84023517546408279781031942) (lf 125353386082368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 1117021358502264896) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 7305631310497920057364) (lf 1744981) (lf 1744981)) (lf 2007229)) (node (node (lf 1279039888305635348) (lf 1116976278525181976) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023577) (lf 1103490771363348516) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 7305658338692754096160) (lf 14832853149) (lf 14832853149)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 9150539918246993887276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 7231862342004387381256) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 882809985938522174) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 82814444134824463330082835) (lf 1026906483658555403) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 9150611981338590085174) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 6493929530858903093260) (lf 42336231399437) (lf 42336231399437)) (lf 811059)) (node (node (lf 48930482233367) (lf 1053958868151468043) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973740181) (lf 8634112170965712289876) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317923927) (lf 7305631311597431685142) (lf 65427317923927) (lf 65427317923927)) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 7527046286976412385308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629402) (lf 134701986283568) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038159) (lf 7010510435711887654948) (lf 14967038159) (lf 14967038159)) (lf 3440941))) (node (node (node (lf 95117487743109) (lf 3539307) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637733513) (lf 7896044232040197341236) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 7231952413996934955016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 999906875724726340) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801155093) (lf 98960341893131) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 9150566947541339553850) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7453223273088327909388) (lf 5302214727) (lf 5302214727)) (lf 2007253)) (node (node (lf 88520954929289) (lf 6641530511643681980440) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772698647) (lf 1103473177297993736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 855766398478565398) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 10625473221738958618640) (lf 9150404801462079504412) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685107357) (lf 134703462613062) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 828753596807315494) (lf 7181492323) (lf 7181492323)) (lf 3424567))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 10805813401) (lf 954848888547180572) (lf 10805813401) (lf 10805813401)) (node (lf 1564735) (lf 134705744511056) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 8191237165519779430438) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637880997) (lf 981883680853590068) (lf 15637880997) (lf 15637880997)) (node (lf 7047012421) (lf 7305766411889671651336) (lf 7047012421) (lf 7047012421)) (node (lf 61030076604459) (lf 1044943972181082182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516071190675) (lf 981883680853491723) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 954875276826345536) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 7305703363693911605260) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 101715094446217) (lf 9150287705672744402968) (lf 101715094446217) (lf 101715094446217)) (node (lf 65424633159703) (lf 1103492968507588616) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 7453376400973216923670) (lf 48934106603545) (lf 48934106603545)) (lf 3326223))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8634103132980131954716) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 5534689829625983565832) (lf 4362543153) (lf 4362543153)) (node (lf 128108474425541) (lf 828759094365454384) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 8486529193584326639668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047094281) (lf 74772696924168) (lf 7047094281) (lf 7047094281)) (lf 61030076833839)) (node (node (lf 7822230220957885309074) (lf 963872580610506763) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450157) (lf 1053959967663112256) (lf 1450157) (lf 1450157)) (node (lf 5839151123) (lf 891789697939456012) (lf 5839151123) (lf 5839151123)) (lf 8121032793)) (node (node (lf 102265051635858) (lf 819738699360550936) (lf 102265051635858) (lf 102265051635858)) (node (lf 9076653868811560468630) (lf 1103489670777962516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 7305739400187512029210) (lf 122610379350171) (lf 122610379350171)) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 9150422824656682041388) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7305604282303086018568) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 882806687403638840) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731940489) (lf 1116976279532273688) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 1053942375476887606) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 7305577262904345001996) (lf 129207314784459) (lf 129207314784459)) (lf 16040911023)) (node (node (lf 963853893275631750) (lf 128649974513675) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388627) (lf 9150566957436944203852) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 7305793440084505690132) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577716415)) (node (node (lf 88521223397517) (lf 9150539907251877609496) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1103490771497566246) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 7305739403486046912544) (lf 14832803997) (lf 14832803997)) (lf 3162407))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503646887) (lf 9150620983040286703660) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 7305658325498614562824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 7453376426261984362564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 819749693805658123) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123788) (lf 963872580610555962) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 675616915288408076) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 31337759285257) (lf 1117010364392734806) (lf 31337759285257) (lf 31337759285257)) (node (lf 103915996881045) (lf 9150621006130030886998) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 6789140491931134230550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 134702523154488) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038159) (lf 828752497295687716) (lf 14967038159) (lf 14967038159)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1035913683047809052) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 1103512766159634536) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 1044926379995103270) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907479523460) (lf 3506547) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637815433) (lf 1116991671687970868) (lf 15637815433) (lf 15637815433)) (node (lf 5436399625) (lf 882780299124572168) (lf 5436399625) (lf 5436399625)) (node (lf 1630361895557480490) (lf 127550328864848) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117110136283283) (lf 100059853537287) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 1035940071326974016) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 7305739392490930634764) (lf 14966972615) (lf 14966972615)) (lf 2040055)) (node (node (lf 828746454143238280) (lf 8043555118842196099096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 1103512759717183496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 909809593470238742) (lf 8120901717) (lf 8120901717)) (lf 3227925))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 9150638988642703196188) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 7231790284410349322248) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004452) (lf 7453367408067613327408) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 113261375783046) (lf 702645106632753163) (lf 113261375783046) (lf 113261375783046)) (node (lf 129205167038635) (lf 9150620987438333214772) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1044909887320686600) (lf 1663051) (lf 1663051)) (lf 13503516619794991923246)) (node (node (lf 47830433718291) (lf 112159246352448) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 1053962166686400576) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 6789077440436839301140) (lf 14295916691) (lf 14295916691)) (lf 13872496543862660726840)) (node (node (lf 119859250946194) (lf 918817891968090136) (lf 119859250946194) (lf 119859250946194)) (node (lf 66524279136309) (lf 134700241453078) (lf 66524279136309) (lf 66524279136309)) (node (lf 999920078253867210) (lf 7305793443383040573466) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440925))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 981879282807078956) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778691653) (lf 7231844327605877866504) (lf 6778691653) (lf 6778691653)) (node (lf 128108608413863) (lf 8560181064089500958776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 837755296490422283) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510409228) (lf 9150503894947532996662) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053955576194228418) (lf 8191020978444014092300) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1949872)) (node (node (lf 1253401) (lf 1117004865827602443) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9150621000632472748108) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 891794095449096212) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16510599358)) (node (node (lf 88521223348365) (lf 9150566928849641881624) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1103512761730449446) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 7453367399271520305184) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309863))) (node (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 7822239241346715402292) (lf 11208532105) (lf 11208532105)) (node (lf 5839052867) (lf 7305676339897124077576) (lf 5839052867) (lf 5839052867)) (node (lf 7047274597) (lf 8560181070686570725444) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 1035922479140667403) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 1053944574500143162) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 7453178237092054122508) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023603)) (node (node (lf 48932092846089) (lf 1117012562409111563) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857884217955877012) (lf 9150639022727563657306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 7305658333195195957270) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 1103509464806129726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14899970208) (lf 882795692287361060) (lf 14899970208) (lf 14899970208)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9150503880653881835548) (lf 11476967587) (lf 11476967587)) (node (lf 105015844192430) (lf 6051162634893771505672) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 828755795830571050) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1044931881714614408) (lf 7896161325630509187124) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973352517) (lf 7453376393276635529224) (lf 5973352517) (lf 5973352517)) (lf 131407411765419)) (node (node (lf 117108257235077) (lf 981884780365135883) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 981901273039798336) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 7305766414088694906892) (lf 5436448785) (lf 5436448785)) (lf 2023655)) (node (node (lf 32437539397651) (lf 810731500105793560) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 1103490769752735756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1044917583902081046) (lf 1794139) (lf 1794139)) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 7896017206044386557996) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 8559955857719852957704) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 7453376415266868084784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 837753097467133963) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 8486340043499488362550) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99740291179273090748661770) (lf 5903624713299868942348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943791)) (node (node (lf 84023517438318590189256710) (lf 119855827861568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1117018059967332416) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8559964871516177481748) (lf 14698569923) (lf 14698569923)) (lf 1121531563521933496)) (node (node (lf 15944730714125) (lf 1026904284635594776) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542169) (lf 1103473179177041956) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810651) (lf 8560181047596826542106) (lf 1810651) (lf 1810651)) (lf 3178785))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1116987273641459756) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 8560009900915381501960) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1044936275599753272) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 9150548930943806783542) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 5903633720499123699724) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 48929945346069) (lf 981901273039798283) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363446580124630417428) (lf 8486529211176512684116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098999269653250196) (lf 7305604289999667413014) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162371)) (node (node (lf 121506572181645) (lf 6641602571436743295004) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 1103509463463952426) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070935) (lf 8560181050895361425440) (lf 14967070935) (lf 14967070935)) (lf 3244331))) (node (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637815463) (lf 8486322028001467220020) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768159698950) (lf 7305703361494888349704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 107758045757508) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004465171) (lf 819754091852234763) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 9150539925943575281722) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7305631306099873546252) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 88520954929301) (lf 1117021359509012586) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772796951) (lf 1103458883646619656) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 7305739397988488773654) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195149)) (node (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 134703328460868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 891802892078989348) (lf 6913040483) (lf 6913040483)) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 7305541231908302716936) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 7453376411968333201450) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647215) (lf 3539321) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 8412679166894570913844) (lf 1400875) (lf 1400875)) (node (lf 5973254153) (lf 8560181037701221892104) (lf 5973254153) (lf 5973254153)) (lf 130857655943338)) (node (node (lf 117110136348821) (lf 102258876825611) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381414416) (lf 1117009263874179136) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107603027) (lf 882782498684698636) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 85232590957989897410068490) (lf 8043591147639215128600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 1103469879568367636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 7305658335394219212826) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 7896026213243641315372) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 675614716265152520) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 1044931877553242160) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 954846689523597323) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 963870381587300406) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 6493920523659648335884) (lf 120410416455883) (lf 120410416455883)) (lf 1958063)) (node (node (lf 100615582834835) (lf 125351036977163) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 8486457149184428113996) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 720657310145576980) (lf 48933972254741) (lf 48933972254741)) (lf 1810621)) (node (node (lf 1279039888305635340) (lf 9150503878454858579992) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11511056563710617616408) (lf 134701180911652) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810645) (lf 7305676353091263610912) (lf 1810645) (lf 1810645)) (lf 3293473))) (node (node (node (lf 1677795333) (lf 3375461) (lf 1677795333) (lf 1677795333)) (node (lf 88859811120685952352403462) (lf 9150548925446248644652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 7305649318299359805448) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394310) (lf 882809986475393086) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 1116978477548142599) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 9150620988537844842550) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 6789077436038792790028) (lf 44535388872717) (lf 44535388872717)) (lf 679987)) (node (node (lf 31337759301641) (lf 1117009264881107028) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996995733) (lf 9150621005030519259220) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 8560009908611962896406) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 7822194192156302082076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414162721943142426) (lf 1103486374658949176) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827031) (lf 7305676355290286866468) (lf 1827031) (lf 1827031)) (lf 3457325))) (node (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589989) (lf 9150422829054728552500) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575865442438) (lf 7305739390291907379208) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908965) (lf 1044942872669519940) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 918833285130780683) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 9150611983537613340730) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 738667310608580620) (lf 6375989323) (lf 6375989323)) (lf 2007221)) (node (node (lf 101715631349911) (lf 6715317487938654404632) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307680295) (lf 1103475376321282056) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553853078) (lf 7305793441184017317910) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 10625612834976808796184) (lf 837755296893321244) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12685058221) (lf 134703462678598) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 855775194571587622) (lf 6913024067) (lf 6913024067)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p30239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a439c8a710e521ae453886a902f205c441485b902e216a41ac8171069216642c88809007216440147c590b21f1242bc87f10ad1ef643f87bc8eb7228c3ad47c191461f02370c8910dc1206e44786e08f1322343704763910e1b82218c81b086103763c480dc801f1d8c007475f8ebe003a3aec75d001d1d6e3ad800e8eaf1d5c0074f2980a23ca2789c0db009e3cf2786c5c71e2503660f280d89daf0fe4786473780863b5a317c6fb0c5d0db637f836c86df1bfc1b7426980b209a2398c6f90e61154637e855088f7016c23d414b80ae052a0a6c0570299019e02a80668293015c0a4414780ae051a316c6fb0c5918ce37d86328c631bec31845578dfa155a2a9c6fd0aa5153e37e854e8aab1bf42aa436b8dfe0daa1b8c6ff06e10da637f83688e231be439b447d80b611f223fc05b08fd11e602d84788cf31c4433c4ec58dfe3b12761c43b1d853a5602c8e949f1f0b843a0482985de01b441440d980d603640d9819a9f1b18440124f8b81be051602b81449f131f9c18e4f87859a3e163f987df910a1f7a7a6c0bd1e993e0e30286a09f03032410641db80ae05f40a241d983b61cfc0ec47e58e261cc23eac7e50fa93d4e05b805104220b1c76782589e9f0afc18d448180b61202414cf4f0549205635987508f9f216440a47a78f4e1f3a001c1f100051df640b88288eb303040378f530eb21df27acc0d702a204d23c1cf59054d096e028825a81431e0c0504f5389ea3d4a7bfc323015d20763d0881c9d9b01347664f7d878e0e7a7bdc643111221b2763cec701413ca617b8f28904f228c4134f79860602ba7bbc329015d3cfe0508f3f026d3dd606885f29ee70e0c0014f6f9ede13527b8c02700f11dbe3b787d69d9b0c747668f289edf007405747878f0e02827b6c04d02b204da7b5c77d01413cb6796825a9113229444486e09ed3013401580609e6f056405d82f10005002e20f831c8007013400188590f9e096400580051e6d000e02687730f32000a763cec704b9204e43f88129ecf1e543d147b7801e02843db875a8fb321643ec47a790b21e9a78dcf1b1eb51dfe3bf80a08f9b0f5c05087cd03353d9618486ca9ec71dbc3bc42a387ae0a8a7b0c06d0545201e45288069e930cc478e42dd81960b747a4484d914a21323c2c785014120e645288389ebf0cc41aa4f5d86620f727adc33106a53c960648f249e8b031c7a24f5186623d427acc0a10f6e1f523e9c8a10fa51f2e44987ca9eaf1eec3b7c8930edd3d360288f4c9eab013c0508f3f02793d4e06280a09ea30d4c78783dc900b229c4024f4f8faa1f9418d4183806e060a7a6c02900c11dde45187768fc71f8c18d4f4b8c3e3cc63708f3110bd3d2601f808e9e8f228c3ea4ec79d8e1f2a7a1c0511e851dd605080770efa22843ba4f45806a023a3c0c7810141207e449881e9e87085412d4f41885e158c23b400380c2000c09a47e591461f923f5c7eb01411e5644987949e7f1e54763c8930f011fae3c18ec702691d863b087ea9e4b073c792479191421e42799c0611e4f0284793876a8f4b21fc3d247c79e661f1a79ec1eb02693cee45087c68f43228c3d04f3981421f363d087b791461dfa3acc7590f6e07f23cbc79710fe1f3279bc13500c23cd63c88f3391421daa3c6c8a30f193cc645388869e5f1d843e74875914a21d2796c7cf01421d843c24f2b861a0ae2794c21504b11f8e05087e31e4f22843be4f25807a023a791c50f0bd51ffe35c874c8ecf1d9c3ff4f0f9e1e2012790c14107453c7e0cc81bc9e3b0d5478dc8970fdf22943f74f178dfe3c5a78cc70908e2159a78bc33b06d53c5610c80248ff3229c3fc4f13840a044c0ee4f118dfa14a42e381130aa13c3e45387ec9e1b1bf419e811906d53c2e28f8542871704cc1c54ef98df21c3c77c488b91161b82784c7af1077226441d484b9096229c3d54f0781de1e7607686f68e671be434187328ecb1d943ce47698ed2212c2ce4f058b3e0f74781c85310ba2032780c6830d953bfe41b8efd914e212a33cc6f90cf13bee37c8ef98d061cc277bc6e1109e22644454ef58ace20dc421c8a7108519e633c87309de73bb437b4ef18f5e1fc644c87f09ddf148c2cf4eed803e008430a4eeb8b92020c10481de9dd3088c18782b69dcf0c3415a4ee586160ada771c5831dc314742a04edf802600842314edd9a3e0b1c7194edb87e20fd410b8ed9861a0ada16bc21705ae0ad22b7c5730ade03c276bc36101c6048a2bfc43b0afd3b56284843b09a93b4e06f81229da33b44653848d19353b467648cab09223262767c31b1d9b1f1c45087e29d970fec1fa4ec98946122c64f418380aa03340c180669d8f21fc3cb464d88f61926324864d0ded3b161fc833d06d1086e05580248433086410d86f69d87016c28484789d83142c26a4ebf8d961b4c1848ebd8a2602ba75dc0e50a753ae62e084ec9d6f1bac378857a8a3313d428c4eb58b8213c239cc6f90e711cd637c870f0e6915fe28484cc8af315fc37685789d671bfc1248632847f093c11f80249d631724757c4030e813ab62e487409d570c3c15c4ea9843a0ad2753c4b10d193a9644b8861914a2182751c6e71d4317043a04e9f8dea1bb41e3826707453a7625885a29d3703bc0d44e998a5a14bc0124e97866e10241ed4e95843a0c2c1344e938a461672255c4710955) (ReplayFast.packedGroup 6 0x1dfe10b82b488e7036c0f5804f0efe1e047aa875b0f9611cc12f50938072019a844c057211140362e18529201942462fc8622a11f136c26c8cc4a11b20ec43b4adb8bee17f456d508b999a0584659508980b615e2843c5110e950e3e0648cca87130e2436c838ea10b196c13450838bbe15ea0cdc1eb01b6066a18dc0b9005e0c6a7b3c30d015d3cfe0278f3e9ec3035c0db81eb03363d9c09b476f8ede3d82840c2c320ff08547b0507d808e009283dc60d0e3e1bda83cc08505cd1f5617783190faa3d8283bc2ef04260b04152431b89b60b1c18d8078a0eb039c0a650738a1e11fa829c50920a541c619d840106d541be1f6906d861a105a835c3ed1dcd41a601a8092a0cf16fc2f950658bee187a831c86b10bd3d2e2fb8f4aa0c3170c2f6505f82220daa82ec5bf0e81416e2df854ea0b314c42d8412d81c2069a093c12d0026049a82bc5d9099d4156295854ea0a710ec23d50518c3a413e42e887688d70d6436e862288c3118400b846aa09b0104271904b886a118a824c7f706a5411e2dc852b0aa1411641c88610c3a1b6c2a050438a561552820c7210b0140fe2948552a07b14a42a8503b86760db281cc4590c6140de7878f5ea06b1c840a083a09d970abc76550338c0a1a6a817c5bb098e16ba815c5bd12e93dde39081410af525d60d285b09287182401248ef80d601bc805851f109e20ec2a148ab823a15521d2c60907491a3629585ae85971a3416545a586423dda165c9750bc2169442887df115601a403686cf062e250c815874d060e02bc19482cb11dd40ae387902e92eb1a343a5870f205625d2346c5a510a221e4346503187f61d024adc6bf0d7a40b42f745a58b4a256c2f5502f8eaa25d2816c209015d40ae3aa8942a0530344106496b83ee17ba4b2c11f06dd1696035806f0b96176c2ef896b12ca148c2d25027a00e17ba812c0ff0381408e3f082cca0430f943a0501f8b9617aa4adc06b00de16dc2df896b2016256a80ec6e50d35406e40287aaa0330abc34e5017855e0fba80ac33107bd404e10b82b6a02301bc03689728d1b01bc036868c92e717e4347468d8d461a343598972a01f07dc2f9500d823e1542805c51f0b45402638c8752a00f032405750058e7e13a2801c5bb0b6940061eb840e9fff134426a84351d693ff6305869a9ff7170c0f14ff9806a02427fbc5e10bb602bc00c81a89feb039c0d34f518b563a6a3bdc7190e991d5e36482988bff03b419e81a68a4307c41c18134820b1dec17b8215009a01b40148f4d01ae1dac3b687571e761f4c3c68f291e860a9c385837d07020e0c2ff8f5107ba0414404852110c53fce29885b70bae16ba7f8c19302893fbe07081c5034d3fb621985731f593fae0d381ab01de16ba7c6c6131f193fa632886570ded3f9e30a86f69fcb171c3a04fe38e361d2a7f0c43f087a1bda3e6c06d05f21f327efc40106d11e0e03682f907ae1e0a7eec5c109d13f6e0e987409fb3177c2f54fd78a52153a7eac863109e16727e9c5e11fa31af43a54f8b82f63e2a7e7c2111ed21f1c12c4fcd86760da27e5c50f09013f2618384169f8f1c642ef874e9f8b05ec0914fc382fe08327e0c6c30e953efe359869e8fb30bdc10a806d00a21f627dec057015d3eee059802700c13ee62cb819e9f6f049409680e306d11ad635a80ae9f6b037c0a64fb39146119a218c4310f113af618a8ebc9f63143c2b9847e9f5f0df4789879704b93d5e7ab81fc9f5b143c23c4fab86620f6a7d4c5c50aa13e9e35f80ae9f4b10cc2314fa3804611927d0c6f90e813b3e17886391d9e096a7cfc1370f221e2a764c80f0dc11f663c28f2f0fb23b227cec05b015d3e6e1b984169edb3db420b4f998d42181430982509d93096415383731d913e5e2e287409f2b14447c9c43308f51dee05e82ef05821dea7c8c6ff0df20f4a7b8c7630fd93db618a874a9ed71c643a54f59862a144405742e1807e03241708f4183a6023a79ec2890da53cde79487971e253cb618a80ae9da318ac2334ecd9092206a764c3d5082d3b1e21984648ecf1d9c37048a78866119a3bdc21300560a943b7806086371dec3b0831a914b3cd403041d583a607543a048a3887210dc37b48a180c23cd47894899882e0c54396c7190bbe1d2a1d2c60700490e761ce86ef07490f0639683c091270144796489180a23b1a326c05b0c99223e1788ecc854701b4151400b85e6002a446c4ff1e81222e3358ed0910f079c7ac488583ce3db2441c1e71e6d22060348f7090ff12947644061809a01820cdc06b03350966028825880f301a403c407b80d201ea152c06d05490676035819c833f01ac0cf407580d201d225bc06f096d11de029847684bf014412f425d80a2097209ec04f027904de02781368273013c09c413b809e04ea09ac04f026912e603784b880ef01a403b42a780da0a9a25dc06f09751f9637c87e490c7226444548479132211a3fec8990ff9217644c886281bb229406e47ad914a1eb23aec8930eb9200644988008f87224c3e1478f91261e3a40cc8a11ed51d5e4508756901f206440747f790321fda3f0c8190fc11ed640c87b48f3f20643cf485390ba214a424c85d109120fe42e883e90632174418482590ba20923d9c85d0f6510c6442843090f3221443c486f910a21ba417c885105d208e442882290cb22144324763914e)) (q (ReplayFast.packedGroup 6 0x69a3dcc1fd00b601545c2874083fb007400885bf231d036602a805b00ae30f40f380d700b2319c054804b231607f43dd87b90f2a1e84443852106e6321c20b83d507ca0364623518b80b601540dc8c1f0146016c02a8019002206c40d9918b011d471e3768550a38b18b4629c6f10aa9313e6278c53090631428e1c2c323830b1463b827f18bd46f617891bca37f120c61f517b891a45ea8dec2f718d946ee0ac8f579eae01828dcc2c700f146de1b98890a36b084412c51b385423a5a8d8c019035e46be1fe81a8a35b21043fb835aa35701545c58740a35346143a051a7a326463602d918d234b46942498e55891e39528d2ce4d233b1294725519180b60154618888b2322122c6555199a33239ac2548e6ea333127c2508e8aa32f2ff424d8bf09863124c6185193862e016c02a828d232621fc8cb91991931465e24884931955464e8c88c312331464602d8055111632ba618c48f092a3a3a0e8cc312326465c2478489092607448c88e7683a3464c8cb8493091e30c48ce8e5503a217ca8d1c21511254686116835b233f4364312519d8926123c6028740a32f30c48c9805b233a127c2528e691c962ff48cb519d80b639347428bff0936465c7354f4385ee3d0a852c7212149466e3608ffca333016c6a7828d232b38e42528e3aa32730c402d8055231a465464d8c99092e322c02a805b23222e148c95195a31a01548ca8b8b194e120c6489197a322464a8cad18d00aa122c2428c8f232201545c491938be61d040e8c185003200441b181d10245464600e80110a9a463e2e08462a31b016c02a8c7f1906122c640518b988e0fec0d35189971612445c251878e1e1cc28c2c01d00221bf437d84669947328c26e8c229ba31c6c8ac45678ace190a6e6cdcd091e37428c1c6b90cd146066488483194d45fe2478e76a2fb39ac24d8e84a2d3016c02c8e0b22d238226a9cdf7094a37d26a7cd4f094a129c7454d4f9d0a12a47434c319aa6016c02a8c311a9e12946a84d53a2fa124c2478d52a2fb015461a848b186545ee2438c8ea2f31bc4375857c9d5b1bfc75646678fde0d6a331c6670dd6198a8bbc5c520793b462448e469b3700740088ed099db33b46cd81b719ed33b60dc81b319d945d637d8740a2e7016c02b8d5d02a634f28b8c4c70d35458e02c805b00aa319c17f82fd19421d246435161811a13c28a7c211229d434638b9160996307ac8504c4580b20154635804b1962458c17f90d098570a343674c29988a30ac60881b5185131168b88c15036e31128b8c1b90366304a8b7c22d0c4943b67448c7e8e230f2438845458e1a14748768544a2db17dc30e4e89891e126c7214c2f9862120c6174cad80b60154656848f1d1145ae38a83cb0e6545a602d805900aa122c2528c66a2cf3dc41a95165a09241928b1c05b00aa32c43208c9a9d23016c02b8d951d0a0e0c3208e650e923a4212fc3d10e6904f612f879702791c4638a8710a2c3016c02c86b90ccd457e1fc87409d5b1004756515d81fa3d7c3fa883f2191456e85f8f5ea2b3016402b841106860e9a8abc05900ae0cec1d151558c0619928a9c68108cd3b363848ecd1e3145463908fe0a29f0bc4449514d8de21bd4112514b857a0adc8a4c343228f0fec1f851458422450e17f825aa28300d40638066a27f005c00e80231d32154a89ec51108f525f64c38981077225f289dc435099944e638d874c8b5716ac0d7513788320c7289ac08f012644ce1fe8eaca26316640cf512f83d6036c09e512d809e07cc3c2512b8192071c04751298a66449e22186f682ef05dc0a35125860a0b5410e82b6a247165c0d883d5033206ac62551218806077e0ef8ffb01c206ba88fc50d0d26110c267511d90f21a2288dc87910a144667ff8eb8a22f21cc3f649c5895e1a2230cc7ed0fee1d8c44f86190e5d261688b89c5130a03f450d49c581f203fc4e25117934227c407d8a9aa22b214c2cf51138bf217f45a45111909606fa87ac07321e9443e35c87170e95443629487210ded442e38a83c90e650d5e2278549107a210443287f70c461b741ab5109889e441e2fc861ca20b1c842bd51038dae1b648615101878a41c287fc44d0ce6187287ec44f208920c64188866a09718bc3168047209543ee3908576a0a317e48288688a1f317e487bc85f10e61a2287ac1c31e12151a879c041012d43c62fc861f2093412443450ef888e154a6eec37b1bb943b641b88430ad143ae07d90c88fff1c5c3ff50e981e6150a673c80907b933868748ce709b23382874c4db09ba360a873c6a30ea143962588e14a1c7114440dc81b21c320fc2a050df8b9213b286ec6b10d99436e30f90d990ca1fca86bc32f01f20d5286ac32f06a9434e2df903ca1a31ab442c8784a19f17e430f50cd8bf20a8434550cb896216721c5c70d0715432628e85870a85431e2fc82a1218b12c434750c38a8643061aa90bf8fee210285ec5231d3942ee2e5874ea173172c2cf50b790f2202a85ac8650c3942ce40387faa163203c1ee50af8bbe17b2856c5df0be142ae35986cea1531c4c39950a78082024a2b3c6d50db6159a852c1410a52153c2bd857d0a1e3e4a110c22104461bda851c6f704460fd2850c0db1e7d427e26784d50b764162118c211046142761f681a6a137034405750999c92126c72a50978a2211fa84ac30305a2) (ReplayFast.packedGroup 6 0x2e40f58c7305ee08543e684731f36322203dc1f30ac604da03bc07b00b6469403d805b0546465416a91850176074403d802900b6028c00e8011017a08c40a980d700ee07e48b482f11e9a1db43b9878d0f821d841438d53042201e4273810108ce185c11982bf1fb6023a080c0a3002214f408181b1020101e6051801d0022024423181b1039901de02d8d4f0462054c05e802900b645a47a6876b0eda1e443bb87c1050e354c03b8d25094a349a03bc211003a004403b82c709ae08cc30b846480ef016c00d807700f206dc8dc82bf05860e046ce906b1bbd08c602d80571b1612946c44075858e084417880750ef21f0c3e5823104b20d3c1b983d280eb0b1c03a438180b6015c6b58de901ae148216ac07b00b645f4252849f1cd10a8e14681f980b6353a06cc4a117e102ee03d805b0176371c06c8dc303f2016c2548dd483f30a346eb40d983a2016c02b80bb1aba035c02c8dbd01e601ec8b980191e9a0bc43b587d30f2214846e580d9036207e467b8ced213a069c6df83d5210107e60e8807b0176016c06c81b101e645cc02c8dbd1e9a1dcc3b082f1017a028c00881019e9e023a06cc05b00ae357406b80f322e601646de8f4d0ed61e442908dcb0eda1f043c687770052040c29e8dd300b2016c6de80bd0152028c00e80110036126c2538dcd1bae366c23184671b76135c30b821100ee08cc67b82bf0582139c0478dbf056a41ac1fe81dc8177074403d805b00b2015c05d816501b204040fc81e71ade35d47a687710f7a10a410141f980f607440b280bb00523d5a0e6c53d0205040606c807b01760744014805b00ae07340808d76839b073403d84a701b2074405d80290202016c02b828d1b19073602d91931c95041605d806081b301ec0e881650176028c02d805900ae006400881b1037206cc06c8e091b1234946d981e7011e069c15f83d5020a0b7416a8df51c423da410882f70edd041600c81a707aa015c02d8d8900b2382471c840f1e9a3dcc3b58e610fa6427483f8e2081b307440dc81b100f6059405d805b0146016402b804b0022126c25382a301b235dc6b78ce31afe3634048808f09c60afc1468d871aea103c03784f51e9a1dac3b988190ec207e418c40d9a2d2079c0e880d70362006403d849b094e0a8c0d981b902ca02ec014805b009607346878d29051a341c2078f4d11063dcc3b5876d070e0e0468b8791213a2214680806d020a036440c85250966180421841cd839a01ec29f80a30022024400c81a90b76016c27191970e8114fe0518011012200640d485bb235213a2207c05b00320bc417e82f71c52427470842a3836606c40b280bb00b6028c02c8057009600446768d9f1b4e355c6d78db70122079c2718db1051a01bc27a8da11e9a0bc479341cd8e7e17ca080c1e7237501ee02d805503a231fc151807b1935036603682150eb502d639083a680f7015402d8057187a00740088157039a14f429f8c8b08c602d406c85c100f5036602a805b00ae30f40ab80f30032062c3dc88c1188e15e42eb81a880f7015402d8b850e82015402d8057187a035c02c8c670032462c09b87990f9e01ec62381a7110e0f5464382fd0706103a03dc05500b6015c61e80d7026e1e4c3c68777003a004423184d700b2319c051806b00f6307c826808f192e326416d82df09ea31dc8de80c5214101ee06b802d1ec206dc03d810107aa0afc1a78404816b073429e801d0022016c02a853f1916118c26b8057187a055c06b80f30152006c0d885c90f16307c01680b50f1e311c0f081eb07fa100c09b82b50f2631bc3bb807700f602dc8e040b580aa016c60f80f318a2078c05a80d88f1f015402d8b8503921d023c5c01d0022118c02c805b00aa319c02b8c3d209a023464b8c9900de21fc27a828d18ee0bc40628f3f03ce07ac628912b188d073602a805b00ae30f40ab80f300320f2c3c58c1f0f1e311c0d481cd038e062c45e903d11811e3e02a805b00ae30f40ab80f307961e2c60f8b85014600443c78091011e22b4469892112c606648188924924345dc4aa819920622482469c05b00aa139c64c8497191522b646b917711a51ee602a805b00ae30f40ab80f318a2062c0d988ac8f1f015402d8057187a055c3c58c1f01e61e3c0c588bd1182171c81e478f80aa016c5c281d48f17015402d8057187a035c3c58c4703d63e7c8b1478b805a015402d8057187a035c02c8c67003206a40d781b102061e2c3c787910ef2148409b8c8701320fb403a91c318dd0f2e02d8057208e25442eb85788547074402a805b00ae30f406b805918ce31fc5c280f30146007400c80111932326c0ab855f0b12160c24b8c9d191607f42f987b90796321c29087930f1a32841518c472362069c82385ad07f644d475c84628547015402d8057187a035c02c8c670a421e4c3c68ca11e8e0bf4051801122c6307c170808f05b6317c15f8c6f04220a8a8b1c02d036e040a650c05500b6015c61e80d70362074c081802d183d0f2e8c5805500b6015c61e80d70152012c4438c4700d6463c20b83730bb6458c3a48ca1079613ec0e987eb0172307a1e5c0a3041a0f2c4b688e1033224aa8c7c05500b6015c61e80d7170a028c00883d507f644d460f802d036e066c081878f0f45221e00c8886a317015402d8057187a00640f881eb190e311c443c1c907ca))) (q (q (ReplayFast.packedGroup 6 0x328665084cf0a1a3f6e33f86ca9f3f16c43738740862f0c5c3694f419e02133c01182b706060c3c3674f018a1a3c02650c443086a19fc316488588c618c2272c32f1e810b9e1fd84e5194222147cf82e69ee7219c43487f7107e3dcc1ac4c5587723152173c5b71aa6133c00e85a5204e0b9a7cfc0a5015a0c8426782e7002e02427b9c6df0a8d3d863518f578cd61b2a7a7c83f0a913c0e2218614910b0fec2db8f03187e1b9c4424f4d8d46101c3a84f41844e0d4a793c38705d53c3e30186750c5d3c0e2db90309dff1044772c71b0e9d3aa619386d29b6f11447704d9f887614242674ca18b7a069465044e59b3e32946db84e507f63aa474644e587f60fbc374903109ca3b92774c8fb0eaa242a754c50d062a3aa23e0c7c10e9d3b9619382e69d53169483c80ae9097212c8054e918e321bda6cdc0a5014e366a746c3270d9d398616986ce9c53043401248ab8b8a116c4554e1d81c2048a708cfef0bd9375e48d83ab000131164a48c451221367e6528dd71b3d37a678183de9bbf17042f547138e263bea6ebc3fb1bae1b8c7504dd7855236dc7e8874f09aa0fa42208443086a1bdc057873b010a13c26eacab10eaa2a326e5c87912e5371e85f85409b870ee41d78ac29b7f03cc1aa4db7803a36da6dec533004936ee0a085789b6f02ac26a4db3888613526d7c5a50d9d369e7878faa9b4320fc4334d9f9b3e1d4418681fc9b3f14341878d9a9b3b446c2d14d9b857a008c26a4d95888e18b26c6c3a11b0f039c0d44d77912e1fbc41c83550dbe150a6bad08d0a8535be89484d49ad73aec37b4d5d804a0d2c680c5350ded10c62fc8d012211103e218840e9aaf147c8058eff0a81354e68b8fd09a9f14d40a190409a6b03fc07e89809a5342646414d258fe2213a425c84b2049345e37187409a1f143436746018c020642683d0151e1e3d6a680d04f0d1d33de2fe87090ec5338e43188770d1d32b62278ee299530ea43994ca58b7617aa650c5b10dce40c264bc3ab21a931ce02384f098e30ebc86a4c55875e2b1a628c67f0c65313605282bd003e069a625c70f0e9d311e33f862e988b0ebc0004c3f8e821b8c3a74c358b8644823e6c1ed0f991e0e0f6878298630bcc89b4c27818a0c722e9c4f90ba5223e17c90008eef02f444744e78de61dda030c70509cd00a60148060984700bc8dc4c1f892a45ea4cac1ef2261260e37e910c92eb0c1c84d400b8182002a446c053111921fe2de887e8f2f16e43cb49638802417a4aac5c922c124961899084910302cc4404011861a0042490c1112201234e34a8ee891830c2c75448bd9c4238742448c70915b1bb43a748a9856e0c3c18186d0911719ec23d488789a2133c011844112ea0aea442c3ed0b6121fe0d285b290fb06943f5c5b10dea0fd23e9c06b00da40523e7c5130f870c3c05747c18dde0fba3dcc22d05991e5e0d282d68f234044116902310f91e3e1a1839e8f1b03f4864478b880e44e23bbc3f107ee0fec774477181923d023b7c6050c5d1db637a83a28c03052c7da81928b571c6429885e30aed15862f190588a7f0ef41dc89948a43114484844e78b0a14742b544e39306163c4c344b38b7e15420b5c16b184d11ce247919888630f4444542d187ea0b4476d440f87a232ac43f8cae87a330c46a743cb81de16aa09dc79702750e5610882fd04b10e1e0638ff8870300dc06f817902490b5e29585b085ab183c01242a38c9644f2119c207205a17740a3421d843a3b92118c2fd06f22242030c16700c104160b6810483fb3f8c20b41f98c22131434d41f18b863aba0e8c2af05c50736020808e826f30d40af8d34820300ec03340778c82450a000c05700ee00040808493091e3652080c05700aa31042458c3e81771de43e18232817317142aa40a3890632a203dc5df221d01e628f85408097089c312402d8b5a06a2008c3e305ad00060e880d7231a01dc02c80010926123c0a991911c1a0a3471e80bd1e9a0bc43b587911e760a1c6fc8fcf0422096c03d8e911d19000603b8001090a122c02a8c8f232207440ab8561231a03cc016804b00220f444604011803a00448699152809707f402a8b8901e6016c02b88c712ce062c103857921a6175c470895f12da1d0489180ff12560fe4485402d80ee0004242848b00aa323c0fe81d102ae1584079805b00ae163c1e5802d0bbe15e2016c0f30146015c02a8019002223044a889630316081c2a888d70352448c62589251ec2308c047809107f63a8a000c00100aa01dc6538483192207f42f940018172463403b81d100aa4644653848309ee324405d802d020200040f881371911000606b8055009604d43f5879300d201bc000878d184a32942718078826f463409b839500aa329c00c81f303d632b462691590bb606ba09bc02d00aa01dc6538483192207f405c84f70152028c45988a9040e469c2f58ff718f61d2462681eb026d00b602a8077194e120c64881fd09ee016463580a901460e0c64485eb0e9200b47fb8c4d00d6469c0f58c7b026f0314622402d83a201546538077090632440fe802c82071bc42a840bb80b2015463582f10175040602a80c501770a3463d40b980aa01dc8c081fd00ee01540e8814f02a2315465380a3041a00b68d581b109ee016402a8c6b01ae02a4025801b03a6072420183fd184a313415a8069005a) (ReplayFast.packedGroup 6 0x147c74e5173802a008c231516988962c2a8b1c67f049618ca720c3b91579264e8958993132e0ecc4d24a6f953a2a0c1d98a6e800735ec6fe8c831c4e350c72082fd0706054c05e8002a25744a489b912a85cf0b9c2744f0d8b8e044c78690a703c145862948e908343068476c483387fa43ec0d083fd028e448a0bfc4110e36448c1f7817f106545661a4834b0049454e10281e3018e062a8a1c7070e0a2afa89bc3b907560edc4d4512ba2562b22898c1130b8e0ff40f08ed91e1a0054049512b875a26f2894c3af07760ee44d3512786060ada891c34308221c6c83f83a6a243144c3a64dbf8a361b7c6df8554a2271994330910d8a2211e2880c6fb226543ee1a1841107e143de1a1841107dd438621a84d2a193211c42750c1838a06a282ac5b920a9428622c854ea13341e4173508d8dde3f42842ca61166220b456c50818bfa2dc283fc21d07dd3b661fa8ed907e141e62df85eaa0bf128c24e84911cd13a96752872ea0b3011423250498c1208ec3175021a0421d3a822cf251d69410630186750c593fde223854e9f3f0eac5214f7f8e3a1bda7b2c6fd20613d3e2dc852b1e83011c02185549e031d5458e4ca186860fda549c32705d50b9e6ef82e709a2134c0568fd1004600843778a93056e32826cfc51d1aa7113c652d10921c2219a650c5eb0e7e170c0d483f498e3114450e4c4b8a3e2d7628e8b6296b31cfc2f54a93952613425a6c4511aad2d0607e854295a3011c2334acd88a24112565c0f306b52ab603981c295270c9c6874a5b8192023a520c6e30dca197a51fc75514962c6458d8abd045a19b419783af22c928e654e8755150528ae4f9875513d5289e14f8972943f43042a44a1d81fe3dcc8484a1b9e9e219a50ac5fd13f127ee13f86d285cf329417349f9865e3dc464b49f78bfa27b6197870b0ec5279619586d2928718cc317845d1285278e197835293c33d9436949dd8cfe1b4a388c71f074519f633e871093b314c487d4887865602ba42ec3fd034a3e7a419c21d0f1d20ae860878c8f131ca430f45ab826621043cf817087cb0cac7bf43178ce64422173c2e7095e443c77f882b19420f9418b89df143e28744fc8a07143627b411685fd10fa1fcc43288790c3e1a2433686a314420f86387874a862f0b9c65083e51dfe443c2d583e114b62d045ae8ad116b22c7411680730bee21f43f988650fbe187c167866b062d0f8677f84af07c22c645258abd045a0cbc42e87f306a60ea41d78735163d0f8677f84af0eaa1e24419822d10ba1fcc43e83e115a521f619783ab06a521762fc886510f2421430f483387c22972416c32f075608b41a9478987c22d6a2d5cca107ca2a0c3aa83e115390f96173882b1dfe443c1f2882d0b5628544f28a2b13f6289c5088451045a17dc19783ab2092188a2d5c82b1dfe12bc41985ab141a284c4ed8a050bf21c3c116874b0a421a8c87b45ab895e3bfc415910f1066367c43e85f910ba114452085ab045a148442f88730d121a8c3a587010e1e1c644fe8a23065e14743c445ab93c62764385832f0f1216ac28e89e090fb20ac1f08a2890bb17e44ee89f7142e08b419783ab0e1e2a4c1a948338eaa28344ed8a05208227d2416c82b13d61d541f089f2905716f41fe887d1aa6221a1f2d10f05ce12bc415882d07ca2c4452a8b351672114411680730bee20c627088310c450f96257885d01fe28e41f28451147e01cc2db8832947f0f8453443e59dfe443c5668b4d16a20cbc64b870b0bee312c2db87f70dc23e8428d83e494730f845b9485d90ba1d545888a550b6e1144039883290bb1d5459a482d85ce20ac07f8eff1b3e12bc42e882d147228fc2288a410fe620f42a386df0a3a16ac1ac822d149928fe2fc8b1315762924387832f045a1d2c1ac86a3223a1fca51cceff1b3e12bc51c845114821fcc41e85470dbe14742d5835506b20eac1168a3e948317e44328879211928e62fc8eff221e12bc51c822d14821be4780870f099e1d2c22084430d461bdc344832d10ee1fc41ac4a41959e2d3c19783ab0e160d4c3f987ed10f21d8c344851d0d461cb45a24a3987c229621f2c3e50b6120b6257910f1dfe0b9c41580ff10ba28e45208073036220b47a08f011896133c2098023003a008400b80af04a2025c0958cb9197a0b04554c32b197d20b607f8fe316e22b742fe870b065e43542db882c948329945318a410e1e17f45494a39a2262d2c51c870f1527417c3f94a419482325c5284a399596325c586485d81fe443c3aa85b710ba17e451c8451106601cc5298a3d0cda31c486c910694732c3c55d8a490cda31c411690da90bb03fc5618a51161a2ccc197870718e201cc2fe882d8fda1fd43b187b31fed20ae88784af10562a4c51c8aa9155a114403985f709c220b442e861d0cd619b48c38ab09057443c257905920f217e483f8451210201cc270882d10562174439908da20e42167b08688a1030f8451d507f87c22a5283ccaab07c31be4780870f1896133c2db844108863e841f086f6a0bf21e43a586a30d1141663aa8a81151228cc545807308a219b42708831220d413e35186cea09b00fc04b5041845a0cbc813c3af20921482811c32f075e0d4a43ec5bd07fa21f2800c51d0a853fe62209126906703fc270882d106620ec3da85471fef409428d81950b613f8e56e83ab166d)) (q (ReplayFast.packedGroup 6 0xff4426887512e60a7c1c483f5162a065485e490ba4320da2423c51f0a3a2c822b4c4111f8e2482088c11112b61ba48998343067a1bbc19686f50b861e7c4bb8d93108e3f642b4484794d22d445b78ae1167a114442345698bf235d428f856914be29644858a428ad3147c2fc822d0ad211445678b1323de2d126c9ca95156229e455284510bf2147c40d870d0e162a8c03d8aae92ef257c54e89770bbe48b26bacb630a3a42124bbcb5314ba2d845698b1f16aa148c91b495b8dde3bea485c4512409217607e8356908f20b485f80788f3f176c81545d98b86177c4ad872c82230e240884569a39601e22a2cedd1be10e262ef85c30bd50b9e6eb890a838b14743868133219215a40ca884503ba20e4874417f87fa06940bf801b1db105fe2e183fd034a21741f883f51dd617647b3411187fa05fc387871b05ce151491581111b8e2d4c52e8b61163e48dc56941118e1e0b9c2a2922b0e2e1c6c38085c307fa211c91d811116d22cf45a88ae116ea114490685f70a8220f441b884110ca210c3cf8623044e480c1b789d501e604cc0b8896b0ad1044638b871b0e1e1c041fe8a27168a2b3c5a781112406065438d870f159e25344df90c90b96170c1fe85ef038a0dac1b78287246104461fe8edb07e235d41b4836f080e0ea407981110a8626fc41b81330ff2210c1c448478e1e48ac38d81a1029a1c5c38083fd16a62d8458f8b43153a2b4c5af85f9096248044bb81951d3a213c42887fd108e21e44b98689053e480c1f789c7080e04cc1c4c3890ad525de38b870f16be1c6c5698b610e02489c1fe8edb07e23b641fa836f080e1d14011829f0222134c4b989c710ee04cc3fe88470ad6364c1c4c6410711151638d870f244e170c5988b6f16aa29844b68b63168e2b642fc851d08a246c48f785410cd62a94420879f240648c44e780f3076204cc2a2817112d7172c4b542e78dc644ca0bfc5c307fa0b9c91991f1245625dc85c817f1b8f46ec5348b3d16a22b842288dc7105946ee2fc8a27162629645a291ef159d42e61fe85c316a629745b08b1f0bf247bc0bf8ad292ef0b9c91991f12456489c1fe923924761bfc8dd81952416475c1fe8a2708a225dc2a0922d217220da8ebc5c3129a475a91dca95144e375291cd1f12456489c1fe8b5312be2a7437f892123762b4c0ca922d0b96432490189c6a3e3489c1fe8b6f16aa29844b68b63168e17e428e84510a8220f44328623044e08b4552892106de480c56c80f3139e04cc91685cb0a8942e677e90b8a3af48b441dc5e1245d0b9e913923323e248ac89986ff10760b9c8eb920b246a25dc478891b12ce48de2fc91eea46b48b42f080af01064462905c4130d7e1d328f7c70d23de20b2173d1f1245644cc37f883b0b862c7c59e8b290bf2475c564870d065e47a440d884f088e0b9a8ebc3fd0b8605fa41dca9d121648d40ca922d0b96167c427883b23ad47c626b92270b860ff45b78b5516c617e428e920b0dfe2a94842817f906605fc2f9508595b247c4842523587fa0fc41fa8eeb1ece1784916523387fa3e862e18fa0a4630ff42e1836b06de09fc368874312b548be81685f2a45b170c4ad874a9baf375c4a4522b8a3e148c5a94921924220ca914c1c50be5489e2e185db10b9476637a91d8a237446c74e51f7a3ee0d4a912c6892236168216ac60d05a9481e3839206a447172c3a8522188a6155290fc3bb137545f62e5917ca43b104438d907ea4372cc41d58ad8a43308e4123802485cf0b9c27485cb095e167290bc721078e3c82290c4510a42368403c52158d721b2a909c6d50c3d48468998b0e9aeb0cf476d83f506de0a7c0798d74a41f179c3a5520d87520ec44b189d4a41744cc5a3520987660ea41da8963136148061d489632401481e19783af0ec6206c30c889506a6186c3975167865e0ebc8b352058e1a206a901c3cd12c547864308839219e47842a150c98e1a4322900c3b30762271a8ffc4af12e547f685f8546a31b46343f650c9826643227fbc51b1fed47ee6d08520a3f320fc03c51f7a1b24242864d0c90b3d472e6d090909ee32aec5848a810e1a148c1978f7123951da63b4885ea0ff0d0c83f878e83430ff400f81a0a3eb08b419785230e1a3dc443e51f390be433a8f8c70d23df0cbc7b851ed889e206a8f5c0fd06a947a6197870d10c5479e0ca81dca3cb41d40a4801f06963b628f1c5f711114786079822706dd3f5e2e38fd69aeb35d48efc5f90d150b3611682cd1f0a0d6a8edc22d059a476c86750a3a1463b628eec22d22de0b348edc7e110d14766455845322b1475e2278078a3ab21f486c90cea1e308b487850c9a19215a28e9c50d1ff213528e8d11b0d11473e2a38da1220d47363379064a39726bc5248abb075a472611689e2801f216c00751c3879e1cd2513c4b108a201e46ab883d032a21e451383f4a383171c08f855706de011c4518464a3773b641fa801f237546f67f08480a377008c29d8220a373368431251b188a232928d5c9fb0e71430e197851f218546a6384851d1035469e38b874ca34b14cc74851958a1613428c9c5330ded4646257844709d1463e0ca9176a31b3bf42cf424f8236093c1b7482b81fa20aa8c5c3fd22e9461628584cea303112c771517d8d461d2a77bcef71d391d7e3d2875ea2f707740f080c9012502d60a080b4a2ef) (ReplayFast.packedGroup 6 0x448e15082c8a203175c2b081c90bd9256e2c7895aa1d3445c3454e1387fa36a26f1c7f7113e1cba6f0c44b1501342e22b852d0aa9340e358869c99ff33fc7098d0b058a378a67fccff05820b1c6814cff99fe0b0c6f0504b899e181c82545d98cc6176476150e386060ae286fc30306121a72864c303056942e615083da9883085c15d4155867a0daa09bc13702ce0554620414581ce0512290cb630a422da2853c4350049421621a8d0f9a1e133271cc4d30c0e10d43184885802a008c4424e0f8a221602558cab11475371e22084cc98f3051c1d148838a1e11ea3afcdd9195e38fc6cb88831c1d16f663c8e31091238e20d1c5bd0a72068c3af85bd1b8e16c426781a304352d769158b5d16a941a668784d09fe31c7c3cb86f69c573fc40c44e199c5637ac1608e18a0c30e8c82bc0eb0ded2ac653f82a1156134063908d00a0571a8435b82b4a04f18bc37986070c120dbc085c10b00493dc619f834100491e5e1a28347004908ce11987969edf1c8429a83470ded394e0d781e08af305047bb85790a6611ea720c7211e41375e04690de81c7038c07286f689df17242774dc78b7a16ba3c1c2150f0530d681680af010230d23f5c4030c0a0abc34e8dc7034a16f43f5874907e5371e8808605055e1a74350850d099a10d412286309b53170c3a04d938a46168a3cbc797163d08ce11985850466164c4d94d838a6e133a119cb150b1a26c20eec2330b22077225ec4bd1d711e5e5948587137905fe2e185f302fe17aa25ecfff097a3b020bfd1330dd205fc10486e307fa482c2f08f6f0f2e071c75c4c3b9c821c8c1d78a6e9383163c4b1c5951381256e2c48b148f2f0fc476c8da907e9176638e866084672d4c2c589c683bb160c4e541a1a33e0d4a088c1331485036e6c18c3b091e35fa00ec1110b86036c0d086f50dde15442a78113023a07741198465003a482c41d4233868644a400091d883bb17640d081110b861bd42a8811d01b60d0c089854f06961bbc1fe823308ca10d42198dc703ba05142be41dda3ca0772119c34311ea47620eec9930e460f4c3aa8dd5150e29ac4cb8a851bae3c340998d788343258c08886fd22661e5c0d083fd01b61c8c2ec85c31fb208cc6c9814d03ba0f4c6bd87551c2e3c344ad8dd71ca53c368ca90989c2f2b1c4dd8133164d375e2fc84b11ee1256e4ad8a4e92c7044406d85d90dfa44cc3cb87230b863f641198d9307a6264c2f585e109a2394c3aa8dd5150e12c44b14d93840e364a3cfc5f921fd07762e183a922523c4408982070f3e41d40ee49938e46264c1de83b514d50d2614f834891eb23d400083b311f5371e0d285b48f2f0ff429581a51db2008c3cb4da980363d9a6c9c5c307fa044c898855703c641d48a990a68f3f044c0c647978b861e5c3afd0570b690d26257868e8337299c1168aae81b7176408885c307fa036c0cd86f50dde0d242a8920b056e48a41f9419b8b860ff406d83f103361bb4914855083370ff41f785c324161d3c15b85e1003648ba06dc6fd2266170c1fe8fd908223be406d86f506960fa41f5854f0f3e17ac0a68f0d0bc21d24268875e81b7170c37e80db0aa248a42e183fd21461d1c2f540db81b6170c7ec84110342053491383fd0dfa3be4899852d0a9617ac269874903360fb43af82070316454c83481e28ebf0f4c30c8d7b1cb2394c70b868715c22da409989d48337170c1fe8ed9002a45ea06dc5c31fb210440d0814d244e1bf4899854f0aae1bb4296811309a63bec1e986191af6394c724806f085a48a402783fd03620f5476d8ed91b52379c107819b01b600cc3af4d758bee47ba41dc83b0bd52a3652c822d1529289e219847c8c3344ac30c49778bf21a2230cc993151e0ec453c45d982221bf489983fd067a047c25986ed238114862588b44838b225c39741118222071437a833d068614843aa8b1d0f3e1862290c1c506860cf4374832d022217e42ec87552266289c5468d750a3e25dc51e8abb045a14826baca4f15822c2c1169026951b2a1c5358a810a3e1c1c8714a278dea1e7a490c1331af517662fc81c5067a1bd408887550f3e1762419c2070b9641820e2c111244e0714119892110661d5430cca8d165e2954563822d18aa0cbc28f870706a61fd430c91f8906707143aa8233244e20cc5198a4f147a147c4bb48338466489c1fe895b0a3e289c4b18977122220cc55d49778bf2481a4b1ca8111f620ca4adca871582256c1d7892f865e43c2490c11112423c02119c1a107fa170c891871b1ba23bfc90582330be524860889227038a17e43aa85d8906744cc371920b246917662e18a83162e292c498822d0bb22c54382852322ce2af44198887840e17ca0e2c755038915a633d8886838b1bfc8998569244e0ff42e18921125e2cbc4a28b11158e11443838079107e22744b1872f0cda2ce488787ff0712480c2e585e108262c9c0e289ba92c70ea41da8963137524be1fe86ff226615a491389770a3e289c55d8707125e478444b872f07520ed44b189ae925f1bfc899892f0b860ff43369211221e1ffc1c492030b9617842098b09135e071681681c492ef44cc49b8b0b08a2256c65285d9108d256e49b866b0cda221c59649218dfe44cc58b8b1d12622c1c55e87072412248444b872f0cd619b458d8887a21e1ae43ff85e10da2104c44349218962)))) (q (q (q (ReplayFast.packedGroup 6 0x4b245db8307249202bc75f8fd0976f1b8c374839f04d62f022eec5dd179630341a883a90dc61ba437c828304ee2eac1d18bb725920df456b4c0d87521b8c37486f90dfe2a8c54283b304ee0e8c5384bcb8bba4b140a783a9031a1be437f817d180a2e2c05f92cd15462a141d9828304ee2f045e58fcf05fe1d5c60652cd831a0d441418bc0a597123c5ff52c9875e4b1e1dc8abea58b1be437f82831e76059c961835115464ab61de8a849e771be437f899d13960ee44d945dd831a0a3c1418277180a4ab45e58b8b1782059c05f8f690ed63cec1ca8bed0bba25d2961c28f16f54afe3aa8a84a5771d5459149638dba0d4a0c6c18d12c64aec07e858f0df23ec44e552bb8df21bfc2c78fb11545258e0c68fb10df21bf44b18b529f631cec7ec4f779e62187261dcbf9008e4ad2537c49f094a2fd246bc6f90dfe4afa0c6c18d1f8e235a4a8cc3b14de2b4c1d58b1e8bbb1cec2ee48d78e761be437f88d71546221c95d48d78dfa0b9e3aa895a831b254417383c71eee105496085e1031a081c46b80ae831b03cc7de818c9eef1b9c2ef8f7685cf1be437e86ff05ce3ec42c78c3a9f6300044a880f31f624b0475e86cb0d9e0a34147818ea5831cec2f54fb18e7617ac4a88ebd25861b2c33d8fb125814b0e75e850b1f7a0c8c36752c192a24b0439d86fb0dfa118427685f30d9e01041038327011d4b069608bf117c2124c1488b82a583121424f8be305222e12173c9510e761be437f82e70be61be437f8207257a4afe95d8aa2a57b3e9c39652bb8df21bf45a980ff14454ae62f38fd0a56f3e9c36751f9878e47e295ac6fb0dfa229a957d2ad0dc61b9c9578ebf0aee144436552afa55a4abc05745dd8bba17aa959c9a5045a2742958ca2101fa27ca957c3231f4e1b32956c6e30dce015c02d857ca40f481c36549518e76240e10585f291af1bf437f895111ae03fc48152ab8dfa1bfc58a9225950a03fc5044d9da44a12c475386db1b3948962589224a5530cc415083dea54f182c34e52a581020baa7f2c6fd08063f92220c4410b5213526fac6fd074641844c181468cbf1b0432f4c6198c2124c6fa4fa3802a3e8a951c03d012d485633d9214a543091431750a18b8a42828ebd1d700494a7e35c86750d95481e289920690ff131c43f529d8a62371a94dca5316720a84576529986660d5294bc5290e4205042be525b8dfa16e43a040c78b8e496a01ac035018d432e2948f768ed3147c2fc84510c3a12c43b44fcda1a616fc77ac0450a9d3666770851d1de90fce29190ca805b0abc1f983ef0de603b401686a09a07182c6814d398b8e15524c0c3c31f9925fe4c08987076625fa675c6ff0ded097617e825c98470c3c15e47e98cfe1dba0dcc44d0c3906d636f856a836706d40db81b319e906d667581b91b3102ee6638d3d036a34e2017c02f058e02ec61147bd8f7a1fa294ac3ed1fd544ee285913aa52710e4232529184423b9a7e2c0df1f894a3e075814ca51b01cc4c8528b834e4a16009928487bb0cdc1ee4ce980da01ac67447d584260b043ea5289968a04cc56752879322044452f5285804211920adc15102b63302941c2ef0639403e2df900e9ac3359c1bc8d60a503039c0a34ed3806e3b4a93fc5090876120293ec00d112549ee21a9184a4f3141c35752778cda191a93ad141052549ce2639002a4e316dc2ed85b082f705ec937c0df029129b69378abb077229b2937c3b3075e2a02936c0ff21a949ae0a08190a4d30cbc1d7882aa4bf0f3492f46bb8d76105a933c3f906dd49962e59078a4c703cc259526181f6152292fc24920923acc317836d087201140838024a0e3047c83844438de216c42da84432309497628584cca4b73a642a75259853e3eaa92bc73f0aa1495629a857ca46f17e44328879246e187a929cadf16760eac55741c7838e069c00c9006a4a33a5432e874aa49f0ae415a82230d354936302869ca4971acc34e42d78b720b5a924c967077224d285dc40721751916305901884af095c322524787760ef447d5245891239ea921c37d1b15315e0a9815118ad490602c8057247f1bcc37583a2a47b0cc43b1523b817e030c0b95239865a1d8a91bd1df044e0a7c171501787f6405a91ac44f239d309e17a8c26911f07b444746bb8cf61aea277c08d09dd48ce2e085f2849f100412741d187f60742611c0b7184548c62db856082ab0fe40aa417781be05da059c5bf1fb101d60598074872b0de41ca4c3185e61e143b08c30996301ac65852058b6e4812917c0451dbe0492784c1fb1e1148a64308624a44f0ffc12083688d8f1c5c363874ca42303fc7af520987fe1d02778cf1f1de23d7a77dd20924023bec570520d84163e9a904c70f24022b827d3c6bd1f4d3c2628f80fb0a863c2478f52078612426a902c5db0bdd48063aa8ac6a3f305040c74d7b826e350c64181531af547c60a1857d110615ea8f2c3a104da0e9a8ebc7971a0129ce53991d7150d476609f83a28d770c8c35d86d0a3af0ebc5604a7387720ecc53951cb8d6e1b42063c0c70125470630384570c5944ae319862f0c0e118a30cc6192256264a47ac2e711ea0ee46224c3b987629ba8b1c45f22c546ee37986eb0741467e13082248cb3196437b51938a3e151a8b3c4030b9245d2442c6091109454e3909192a2630ba417583210579437e35b90df0d9d) (ReplayFast.packedGroup 6 0xbc41e5d2cd197d04ee44186350a1e11e42ac85731966079c09d8cc30186468c6588cbd079632d212ecccb03b632dc28784790ae632cc0f38559110618d427d8cd3259604ee1c1813b04b91e660ed8799196d20d62528ccc8f33057466640c3817e030c3cc480384420af23f3c2bd09aa0f547dc47c3a11630423ccccb703b6304218ec2f5063902f605e8f688783076c65b84251e261e6440183c11999157e2af8ccc8d53129c66546778a22120228cc0d11f790e5613c8cc084a7094c66841db83b6334466682538946332a0edcd9b0d520a2465c81db19860bf4148828f198232fc1ca84190f961f9c28c8cd304a632f416092d1063114661448cb903b6330c1488cc1072a1f2c3f3828f197e106412ccc271995076e28c81da84a7144406680550f85076e6cd8055019a3d9c65e828919720a3c65f82f704220a4412981db04b21f247a390770d0a3d6466986871992414c21d8ed50cee45fc01d904708cd146635485090a1e13cc02a80cd1eb2334c95a82ff051232e41088253199201bc6678ccb018a3f3c847829103b609643e888350a313f3e65c821104a60334080829102fa076c65982591e5e44b20edc373019a32ec660837d1966076c0be801300cd04f60628cca80130f5c0cf4007800e002409e4d9ba492331a6a7c749199d1e761cb814d0eb303a482b471d86222e4400f80ed0eb21bdc680871d04d11d66010801f0622194c134913d0e92353a2d6c49519a115c627d8cca87970fb402d850f1ece02c418683cb197e033c84a8c11197205642b88cbb1f363f3a2b8c32511810f2e1f683cb0a1e3d9c5c8875919923b0c2d68d9b0ae206bc34c879c8eb34b4c1f683cb0a1e3d9c5c887591999427634282bc8eb3013c1f6815d0eb206c484e8c4d20de004c010860b1fe14b4e0279053110633240108ccd213a05740d88758a5a3332c06292b4a59f0a1466052cd80aa033c057507d914641f2965c74919854b1617886a8a56b0a3c65f46a984fa32ea168c2f3198500461f4801105a21a1436186a919a5468e03691a2a55b41bc65a4491851233442488ccc9d9f13dc66546398b5a3b5215cc63905e24aac036806b001232f465a8ecf04b60fb418682bf0fa20ae440b86850d554aae178805111261e148a787e3041e085442c8cb9057e32f4355801120d63b9c34283e91db149de2458ccca49333342458cca83030604923cc1123a3124c6664829842a20a48ccc077198d20a610a82ff051232e4160825b0c6a414c66486871052332a8bfcccd198a125c6655145a06e3d726b2c3e308063b9a66ec4030102078a66cc71b08220fe43a686b320fd2ede5db917f19212ede2418489194d28d61b48f17008604924ccc999146a0eec1db8b12946b2a041de8a9493bf0c9c5db4829818a20a24ebc5f724ed0b0e16182c505823372161ccd9058635924c6cb1f142603fc54749898aea1bda4bdc97b1312277c07e89d6931303e407d8a3492f726344bd80ff1311424e2fb859c98072c5c58383f3162926664df8999077226ba5e7d2cb18091f1e7b487c722892f1e022812a8c6f18dc31c863b180518de5e78637178d400e02092b491af235c24684a717093fd621a8466836706cc69d4fdb81da069a7d8c1991e093e4e90c836c9ed700ac4504f63891e120c64a4f3b89323a12790c6a31fb539862e188868537099c14d4ced80e603fc0e14c6d8a3a16142a14c5b8a3e03ec2a1459d896247442ce4c598a4627b260dc66b092a466260ccf85224502ee67680ba982f306462c8c170582306a62cc2c3058a316a446c8051eb92076446881d1329306660c8c59058e31b232fc7170c16197a707c6b31cc2492a1a6c02300420d3243bc523096247a443b868898a7171422c8c53207130360108537034e400a5e5c2af07f607445dfc2e9019602425dbc3ff04820b8a5d8c5e31ed503de19a80f706a900a6014873b0be52eae228910691af2e345db8c068837106c20c8bb08bbb3d8c44040299f6200a2102c4af12ed00a601486f90dfa1bfc5a988d7154502ae0669092805300a437f8755150a383c37f88fb04164af2014c5dd181a0ee41d783511c1e053c2ee83a90dc61ba437e8205162a2af47908141206a1b4c188827104fa02ac5bd8bab016200a2102c3b91c1e177437c80ff17962efc924820525552f2e1dc83af0df21bfc47a89f5040b081495b4bbf9e760d4470783a90dc61ba47909035062202ac05380cd1796113c33d827117762dec5df8f93091e2ef279dc3b9075e383c1d486fb0dc61ba437e8b2315862c64790903501fe0c4405582051419383e2ee818d1c1e1bfc79d83bb2559383e37f86e30dfa383c1dd83bd248e2a0c07d89eb0d9e4ae435f902c9c1f1bfc7078f358eaa265a707cc0d1c1e1bfc37c86e30dfa0d441dc88b9136203fc227897d0da619ec4dc85f70c42219c41f8079136a178c9164e0f8df61bfc70789b707722682707c6fb0dfe0eec61dc3bd1511303633586d28273130434d40ab8dc61ba41d48f2100b205042ee80af01561b3a06bcff50af502ae05586e30dce3af470740298052035c79a81389797301c5e18b8d091e126c61d8c00976f123c60045dd976e177406892ae976f2edc2ee86ff0df22a8c37d8a9f031a19cc6054bb78df21bf45db8b5311af235c07e820713952ede1a885dd01a20ea40c686e30df2)) (q (ReplayFast.packedGroup 6 0x2466180e7196a4924663850f0a1214446678cc919a607bc34387d8826b039c65a813503de0bd209ac1350a12366a09ac0e7196a01ac04f84f300a632ec02880a10f4a1e1c3be813501aa007c66482f3057a0f544ca82f5999e143c6cd42f39992334c279806b013e01443c3877d0f0a2164342903305e61664667850f198e190435542f389e6008400984bb097210b426b8465198904d627980d5003e1444289850d198e333c6648599132a10bc09a400980a632ec02880e7196a01ac074809f01aa007c20381ed05ea062417d87a5001213cc28885130a1a1e1c6638ccf19921df42cc8995085e0f5c17b84ba80130bec3d282f50312039c65a840700a632ec07580e9003e2e4400486351fd2331c1bf82f319790dfe0f6809f01aa008410a83d723463d0c0cf84fd0f92165c6648f4709aa1a1415342f38d820bca004c2fb0f4a0bd40c480e7196a07b42038053197603ac07480d50042007c1c983cb06fe33241cd82f31d8232f42cb800886ff008417a83cb0312039c65a809f03da014c65d805101d203ac1c982fb10261e9420380d5003e2e441cc82f3197a1d0c1eb87cd111e1bdc0cf840b070a0dfc2fa859b10c61ebc21181c2873301445c886850e861bdc34a839887970bd40c480e7196a01ac04f81ed00a632ec028802101d203ac1c987870efa0bec3d2840701aa007c5c88ccf079633242cc899507ae32f417986950d0a1bdc25d842f198e15d433b43cb996a0e6c1e0c4d5099e16ec2d8439b80a21a1434b83998f0632f21c9cb910726333c28184ff198e33241cbc677196226221c9c31d1d9e331a18ec5730ced0bee17a818901ce32d40f680531976014403580eb01d2027c5c880a105f6333c66584f709ea331c66485731fd249fa17dc4f919950bd60c482f485ef1a141798cbc85eb334c0738cb503da014c65d805100d6027c17b82fb01421e0442b881f05ea156418e8cc70c8249f423b431d8ab2039c65a81ed0ae6333c2e98cca85eb039c65a806b013e07b40298cbb00a20bec3c2885900420c7466782f50c8211f466342f5813e49e434282f4863b014c65d80e7196a01ac0f682fb00423f2c6638641063a08c4660431d863a06040a5431d80a632ec32080e7196a01ac04f81ed236d0bee07480e70a0e14142808ccf198e33242b7927e85ef1c5c17b42f581ce32d40f6840700a632ec074809f003e0bd217bc63519a6039c65a81ed080e014c65d80eb01d2027c00f8b910dee182c17ac2f3197a15c48d142f3857a451c15b40539b36014c1cb80e901d62e441cd86f70286008432a86770902143c3a9405381d603a400f8b9104d2014c66382d18caa197437b4053972203ac074801f04d2173c0738cb5013e014c92341898186332a09ac4bb07aa4272029ccd30a0a014c236806b03b60f2c13c8cb7197e33040f2842501821e143b0831c813f0bb4168818919a6007c04f81350d6209a209ac34706e606246698135198e0b4404f809b1722194c65f82ef05e632f46618695072e0e641c986f7196633040778cb505ea30440ed827d196e33440ad83c085eb057c450802b197209c42d64189826a331c04f82f5197e09d413b85ad182104d6168809f172204d4664825d19a60c040c48cc284bb008400f89250cb61a4c1a3879283130bb400c81351992142405782d1013e0084009801f17220bec17a825d197a32fc34c897505ee09a4327865d04e60c9466082b51aba055439c879d0312186217bc1351992142416882fb197a1a6404f8b91068e0e646808267237904d604f809d0136035417b8373068e1ea46618397072619646598cc10e3a334c17d82f5197a32fc84a8cb904ea30440af802b114a04d238ec0210cb619dc29a871d01e11ea61a382d1013e00845c8830105f2334c65e865b0d2a1e4e68086768cb30f5417b8373013e027406a8397072632cc32c8c1103b632dc0ad81350f261e843d485110a1e334c66782fb132a32f41f68cb48f53027c010825d19a6196c23d46599996027c010865919a6196c89e4659813e0bd43f18cbe85ef027c176801f04d224943278cd319a20bd465f827505ed0b4604f82d119a60bd465f865384ee09d466882f78d523042168c2d10a22366a168c2ed0032007c05782d1057a32f41778aa885a30bb400c80af013e0084009801f1722456417b85cf04d20cac20882d1197d173e329865885ef008400c801322b20f5404f82ed01aa007c075853901de32cc26a8cb519920bdc31a865b198e0bf440e8d4e85fb451c10e83f685ef09a4208914b1941027e1768019003e32ec17882f7197e32f47ac809f0b4a0ada04fccbb05fa330c17f8cd31a9e32ec17b8cbd05fe334c34b8cc90d0a0bf46618c2707da32d41ea809f013a03540108599132a1ea43be885b0976173c2178559221a331a613ccbb05e232fc1768f59259a304417e8cc319960bdc65e82ff19a6008400f8b91057a1a5420b83471a021b0433b8c269eb332ec17f8cd30a1a33242898ccf05ee32f417e8cc3013e027417680d5003e1b0c15e83d507da32d42cc89950f52216c2e84f138e963b56375869a99631434349909e984f123c66347e3894e09dc66843cb851e09d433142c180da0b043f142538f963e2209dc13b086645fa09dc883199a04ec65d864f04a5097617682f5079504ee12e8ccb0a1e076c65b813b05da) (ReplayFast.packedGroup 6 0x13c4276843509a9060610585f082df46bc1f7416b8e0605a63aa8b2c82c7008400b812282bb057450c80f91531057607d80fd13dd055e28580ae80a735ec02981571a5e05a461c415782c2055c616415b976e126c64d413da0664a4c34d413b9fa6240c0574137866208b495482a10f7206dc1ac41358cfe497a078c0ff22b61522077c6ff241103b6200896481d716146db40e9832a405206ac2af0d41030e26386a081430384860409f848a3c3a029c13702c605bc0b5401989f207d440c4011867a499a006c43308f100166658005106a3042005c7c50ee50016665800519a2128c666400583b632dc0028cb31996030c147827d05120a4465f8cbb19723304962842506fa094c8da40059996076c93b8cc7000a053c09d85f0800b00140a385730be100263028630800f10cc15140059b360014659804f00162e4400480071976003465a81eb013e01ac32d8cd304ca197431a80190e961ab42878817015e02c43c3400d81da03bc1684007801a30440028cb300422e4400381f303d6333c65a850f01da03bc02940078042006400980051966001c1c18cc3013e002431a800b01420dcc06a8cbf082e456466580c3009e468c65e906f196a03c4035853511261e1410888591972004423c40d58012035432886570a22027c0058635000a32cc0038383198602841b980210026006400f8b91082e357423c40d5813e04f400580090c6a468c65e80051966001c1c18cc306e6334c955806b25590286183830d197e32f409e91a2801b001c0028cb3001a001465981db196e079c0058009000e0dcc027809f1996030c0508cbb0cb609e4137827502b632e465f813b0582494465e40a18012002c0028cb303b632dc0f38ccb018618d40038b9106fa33041458285052232fc65c8cd1229e0ae40358cd3196a195c3288f06801b330c1c1837b072a32ea005c4f3000e00146598ccb09ea13ec27c8cc919a6333c0058cbb07064b2a004c02108f60014659809f01aa13cc2878509199e332466581f300de030c0068f3f001232ca006c0051966143c2af8cce800f0014659809f01aa001c279850f0a12333c6648ccb03e601bc061855f1ea9001e66580051966001c6678ccd001a1294608400d83b604ec0ae8cb6800f030c010847b0c6a11e429a8559000a32cc04f80d5172207cc27c8f5500d6001c65a8cbb01da0b42005c005003e2e4427d84f919a6333c492825d068e18e422080f080131e643e14005813e03540108b9101ce03a40758cb500d600240c4800519a60c2418a830f062632fc6618cbd197604f41eb8051001a002c663831d199e0e5c664899509fe3ce2005c009000a334c1898cbb062a330c1878cbd00163ca41bc8cc1030200240028cd3062632ec005830f197a0c5479483731f8e052a005c009000a334c1898cbb00a2039c65a831519860c3c65e83d7042a0c2465f813d031202b4035809f01aa00843e487cb1e8e1e843c082a7033e13f4342800a801b00240028cd3062632ec1878cbd042a0c2465f813d062a330c05680e7196a03ac074809f172218d47f48cc706fe1e9c12d40058012001465f8303060a32f465d800d0f92028431a8f42814300343e48009000a32fc1828cbb060632f410a91990012001465f80e7060e03a435180ad004212042b79008801b039c65a8009000a32fc1838cc3060632f41eb8305197608540c480ad013e03540108f470f420a9c0cf86850d0e002e2cb84d5199100160058cc7000a32ec00480ad0042099423d400b800a32ec0058c11009a039c65a80090622330c1858cbd027a0624052806b013e035428287850f9a1d840d88259083e106465b8fc31981002e0738cb50012001465d831119860c2c65e83d71986076c65b841f027a1f541378cb8800b04f40c48009015a039c65a806b013e00840058ccf0a0e0014608800d198e0bd409e914f234632e465e830d198608c4967400d827a19048a78491197100160c4805101ce32d4035809f0f02207c3c28f2f0142331c320807711220034002837308ee3ccc2ac814f0295028600480ad01d603a40108b9100a719343548cd0801715c4028813d031200240738cb500d603ac074809f00421e143b08f2f0142330c0298c1103b6002c65b4053801202b401080530269028609e80ad061a0ae465e8cd1042a20a403b8c110142331a0c4c009015a039c65a80eb01d200840f781e5199e32dc0ed8c11014204d68e88cc681432e44354857319a21924240400981ce32d401081352492331c00481ef199e014e2b984788013006409a80af014232dc1c7818919a6146465f84fb0162002466180531976039c65a806b05ee4aaa050c18919a615c40738cb503ca0bdc1798cc90312334c00c8135015e02c40298cbb00a201ac04f80d50042007c05087850f4a21648d186af197a1a143f342f7a492331c09a802105eb18d423d42f39b3604d401084790312334c2808019026a02bc0588053197601440738cb500d603a404f85590ade333c0f785990142215c2ea4189803204d405780b10012330c0298cbb00a2039c65a806b01d603a404f80d50042007c5c887450e921bdc66781ef0312332427f859901421e143c387a510ae3cbc3be89950baa0f542ac82f3057a32f47cd8f2885e71a1430584bb0cee10bc66341898d260f0209ac0531976062409a8cbd09e6))) (q (q (ReplayFast.packedGroup 6 0x28b410fc66f0bee06e20bbc403144a14ac04f88e107f6280c50983ff13e61cfc079804502ee27f4221821f0fda3d7c23b87c3044e04243be8435214e1e5c28cc2ad0c26467a221c407054b1c6c2ed874e843f2014295822a82ef28941d584090549027e201809d142e0ffc4f983fb14060cc450987e7144628bc04f817713fa0eac204821f144a14ac25980f3054b3d7c3f6880504573d740ca9270843f1c34291821e82ef100c517809f013a285c1ff89f307f6280c19887e714461cfc0bb80210a5a10e421a84330efa2894291871b043e1c245168267230505de2018a2f013e02741ff83fb14061f9c51181770f8628bc50b89f306621cfc39e871b045612cc079804502463d7c07080e301be1fb42218efd144a43841f985230962087c2ae85651b2108ae5178a170e7e146c2958a25043e1c2451683cb11c217ac2f985cb071e167484d904e813f17e42fe8a29013e28b210fc73f10c6087a0bbc403013a285c1ff89f307f6280c19888e10fce288c39f873d078e0a941158a2d0e1217f40bb851b0a56218c512821f909e407c1f941778e360a9425986f70ee6087c1d181770be508ae1e5822a854b1bd41a2878084571c7c13383c71efa0e8c20a813f015e0804192819d80ca0a4a04ec40307fe02743e1840311c21cfc19386cf241a17ca04ec403112628a41ff89f307f6280c19888df11c6284c3f38a230e7e1cf415f83270da61b3c335867b0d4628b438485f708e2146443688610fde201c44483530a36148c29285271b7e08ac1178a250eba111c44887a30fae441c7ae8fab033a027415248998dda1d2a363c4150d8d224e12290a10de240e2448ca2d1452280c203840913fa1c6c89c82530d4628bc28c87c510da16d443a8204911f11c4384885f10d6413c28c485b83323d7c3f687f5100a1ecc7ae84231e3d216612f89b090af42fc785483583320f72414ca8713d6066453d41898e7e062240fc67b21b920766f18f5e903314a481e92970ee610cc2a74817864e2772409c73f1e451f660108017025514fe29f87d9076e26b2401c88322f11f9e2ef8b588f7b27a41dc89fc863322647e34201846e090c01240c181820c643de820082bb05744e180ff133d1f8e294905a8fb314fc53f47d58eaa28923e8d15b1e151f363e692b101f603e454e47cd938e261c07f89a487bb10241ee47cb9a82315c6af47c59fb63bcc0d347c392fa1f0c4f983bd13d51f0e4be83bb076e284a340c73f01ad158634092a081af14c42f185610e32035a3d4c2bd05c91e9e94285548f4b29b454a8b1307562b3a3d0cc4d05c91e761228c508f33447c2d747938d662ec23c3c3b9077626da3c2c6ef0dd21bd440147838bce421a3c0c77309651df60d385b48ee7042408b80248edb12347b144c389863032016c3fb00591d4e38189d68347007c0d147398b86440200ec61700391956372865486130154184471d8b8a4882370c1791da51a362dc868c8d8b1c6495c46b580d233a2357c5291f991ab62df85568d57100481346a9868e41820d1c013034512ee6e18fe283bb12ec0ee4699a252264a34ac433087a155233bcec309d91976539921b154914160218f1485ff048c093804520a9026e0af837d1142026c7d7421187fa100c8644077842201dc3e888170c820bfc28286ac8cb31bb43b6415b82b62edc249848b090a323a0adc15b0cb2127c24b8c988cb339a42528c8a82b7056c7354657a1da392a32ac6eb0de609e2329c11d021a0b522afc5f70cda16142af439387261ffa31cc3b1081218e2327c459238218b437886091a7222ac714464d8bca3f422afc55f1dc1192607d8d4a8c730cdc1c54631a51e3ed42a845d5868610442e9c39f0742361c17e45cf8e3643ec1a184111b1916b628f8f0b0b3e03cc8f3459b8b1a24822bacfc71e5a1cb22b9c56f04163e9c3a587510d9e1b8c38d8307082e15bc2e0903121323f742768041019244d22b8c6fd20b915be2e085ee8acf3be46ea455fa16a20f228cc5f70cde190a284c0850979141e228851d01f643d2281c66f08e239ba0adc15b1d0913fe07f854889fb03fc0de44fb88c2119c0208eb889f3187c86c847689ef02bc2f286c31e2513d638d8c7889e719fc95044bb8b12270225cd2070da50e5e2e2854e85870e5c1618cda8923180c7bf447786620d62188c31104d111060cc81fb08123c7c80d83dc885f12c488d8688885b1acc34d441f866e22220b9c22d10c21fbc4b1861e809f013c02681728707376c6f283831acd102e07c80fd140d0f5e2fb87090dc1068619881a087971c5c2f086c50e950f16336916487831c24421886b0acd0e6e64784db19190e666708d80872f01c41618d63058e35c21cac015003e04921c9c311082d0e3e052820c870b007c01191731286119a1bfc0451f650c760648094862b01047d9430b89e216ec26a84ea861303347b343039eda1d3a17dc043007e078217bc451239d0bd60728dbc85e70f342df81190aa21bd4296852f1f250b0634590b707b50ae607081a8854f00f404842799fc211f2132c023056a0aec18781f884bb131c7df425b855e0fec174425984862a4a129c6b30e9908c635b86b4842b114430e41f388b602e20f7c33b078a04541b641e786760f1481a416b82d61c1439687551641079619d83c51c8105ae35c816a83b70ffc12089808313) (ReplayFast.packedGroup 6 0x3116000909a987700047b34975800225d22d2c0010b4930e60009006985b00048164c2780023af260ec0011d7d08fe000823e815f0004057402580020092608c0011d312ede35982af176d2d3637f8b4c981b0a0c3674bb78fae1d2a5d8c4111f8d2e4600087190d8a177c9058181015d2d663c683b723592a6630891a493834a041d04989867a0f34913497d8bb640ba41dc001107513de2ed92711b0616ca263c83f18d9097600086b309ee36bc35984c704ba45c492786eb061b0c34129496d80e6347a4b3c09501961b3a334cec30cd113de00080ad014e13da2d8c6b3102a1d2c37686eb0e3616c4837924a92bf000438d922c929b1acc2ed88b90d262054376871b249641bc93849499fd616ca4a2cacd0389142600085a50d9e1acc2848fa692831fdc1eb47d181fe0ebc3e8493d8dde1bcc19f893784a63b9c9254789845a03fc785883d108221943fb835906b61b743c44935857a308c186874c8ee33a840bbc5c11bbe17cc25e80c90ee205dc00b8ec092631acc746492b80821dc2174c08d05d124760008fd31b5d246e186924f0b524a423ebcfbf0fae492a1ecc5f90962147c22889c11b6e206c41e83d91b95244625890508cbf19ec32f490b8d661b2a32fc65f0afe466a2d4c6ed1b8e16a47e048fb8e1217dc76443ed91f60fb493948fb898e1d2434f487fa05e21fc37880c38b76131c06192950b651a4e2db85db0de21bac2d78693117123d62db859691e31bdc474c0011f1923862dc8596918f041c45946458d82191245cc5db0e9522ce000890a911b000411c92190c2226223ebc61124b91d6608c90468e67114c1cb410b8002046c085473181be051a32cc759028d0e6e1cd8c1c8bff1224701438387061f5c6b08d688137026c1b740ed823e03b437a855084070ec41b741ff8b2603ec2174099840602640ff45818912374a167c073059d0ec637a84b2873b16e48214379982e33fc0b082c284571cc4054c6ed0965026e37a855480032e44000405b823e2a6202cc40305c5015e201808d05d5015607e8c968037047c2008d390dea0daa000c00106f208ac39a801b00ae015402d80590321016e02d83b3077a22ca02dc91b0762231a02cc1f706f2015c02a818f040e04645ac801b0eaa016407983790dfe1cd44b388e112be14742c18543244e20dc42088f1100a1ed40e18073129a016c1b38ea080b71cd448d801b01523b1420b892b08123a5c1628dea80b30de439a801b0152016c02c805700aa0cf42ff8361082e1d5448d896712be24ac2c184091b5a37ac4be8c891bfe35f4015809a86f30de439a8ee886f3015c02c873511ea0e742038659003601541db83b9118e063c0c880f303ee37444958fef040e49c4470896d1e3e066444687aa858311442af422b8e36455a00dc22b12221ccc5d889410e46311447d8001076a22e42c0891d066e02a420b894900b2015c00d874d04a61a8c4a282bd0bfa277c47482a105820dec1bc8d6c8b0319c45c88ec502aa3b5c113824901e624c449e858f089e17dc50d862084572ec44a089490e662e4402c805707460e7432c9241065a1ba41a1822b0e9616044a2924b1d1a4a422c0c5fd0bbe172c49a85891d9a176c29189368457016402b8b9112920e8c1a1891d073a455c47d8407065a19643998bb112821c0c338805b0d461acc3a489450b0217f449a84710c863dec4368523100e08ac49b4bb18cf643424a4c9490e2e25024a4c9490e3224d24a4c71b08e21ccc2c4805b00b2244470580010e6611c42c4805b00ae490a399c9490e1e2e44399894897230ea40004b598bbe42225a6c3f91d412d262958e9a967f148c7d84b218a4613ca239c47319564914743476d861a1e12239c4730eda327a554c4590b8a471254cc5c70aad2a4e07d8c6c9433104412949ef890e3cea4f4ce7f1d16120c74749d792b62ca42c18b1e938701a40378cee8b5316a42858dc6938312c45a649a19d3215524cfd15323ad26563b985529327148c58b49898dee14e429b8024873333841cc8ce509be363a4bec4710b06398a4b2c54b1d75258e06a850d2031250e032820b01a507f60fe8750924b098414949218f022cdc4e883b71555237e30982ad0d3905be0b783f691572304795839e87d70fac7ed48a5967e113c5a448a18c22184c3b948939e361cba448c6fd1f2d200e84c868c8faf0df46ee479d90063ada3c3c5310af513de26484f68f031e1c61d89a08b2f176c2f5456587fe09041b840779cb2379c72680771bf915762e086d309da032c0bb44438dea14b4297921901d910be2288a1b042905de27681cd09d1027e2918199085d0276201809d242a28b204ec403102e28a43f38a23013a288428e83ff13e60fec50183310e1217dc3b188371959027639f809f0aae027c39f854f01e6100c04f809d142e0ffc4f983fb14060cc450987e71446146c295852d0f3a0c9c514844d02ee110c516870909e7087c2fb8f3082ef285c5128331145e41a40bb84b10fda38bc2138f5e8887340c8cd82d31a1d05de2918efd07e6172c8878cf71459027e201809d142e1cfc04f81770b2e11dc2ae885f233628b4221821f09e628a22aec4030fce288c0bb8523013e0ffc4f983fb14060cc42ae85f50c161d8c3848a2c8abb383c04f4477a27617aa0bbc4030e7e289429581770aa1110e302860b1452)) (q (ReplayFast.packedGroup 6 0x1bcc0228cb319161d5458d8a0f14a626e4272c0731e0d0b761d983b51371068e1c981a30ce21f420d1c4e50dfa0b742e38eaf09ca0b742e386fd1d0a1c8c3358cc11bc64704686864f1c261a641e98671072619ac82482bb004a068c269875516722c3c94d90e51659322e3aa8b0e85bb0b7440b8de285bb0e4c6f18f230ce20b743aa8b3885bb0e4c16e8755141d0b76272866b05ba0e4c3aa8b0f191601cc5294c8b89ca16fc37e87411a1a19ac8248c11238237fc1d782dd012e0e4c7428723080a0f4c6688e031bca344216ec4590da63ad416e8632914b16dc3cc44e589ca1c9e3358ea889cb1c9c33883930fa219c433984e5072622942e183fd22ea3572452c8a50ce2322a452c67107263a143358c99075e0cbc3aa88a5141e2ce407f926d143e1fcc223844b10f218b458785f5138922963398ddc9037112c45247998dd61e62272c72709ca19c41c987d18eaa2a2a272c7d11a1619c4645832f075e1c1c2e186710726378c3aa8d6d161e112c50f80fd1372081c8578b250a3a3b8440d88410bea1fdc2728c469bc719cc1c98de29a1719c41c98d0a8fa30e4c79186710ce6322c1d78755166610145078aed0df63a848ba80f10fa216dc8b44f238ce2342e7428c998eaa2b12645c3930eaa2c6a11fc9e104d103b62e3811f1a1603b42a8852f047d0fae2ed83eb0e9d307e8a082969837306c60f8c8b0932326278fc3d322820a7278dca51166a0a845754f1587660ed44db4f138eaa2a22783c0fb00091ef63de89f48efb16dc3be46d1a42203fc263c4c70fe90e4e36887171d0a19ac35c910f0c1a15a41c946d18cd61b1435c83e50da13c161d78f0494eb370c53a8f0587662a2277ace590e3616fc09d4ee999623d5a773d28123c91e6637885db0f3222e2769cf27052d3b3e38287031d7f1d545924ddb8cd6376a742cf570d7a39643358e849d7b49347c18ebb8d86133275bc0e30249078e01f804303c5240e48185e10bd5180e30191550866444a74cc6c51cb23a164f280ae9cd314d47074e59882a1afc89c4e519822153a6cac5f51b29392e125823b004939166088dfe9c5f181c3048d669c53137c2f7499b93360eec1dc89b09c2310046d44dff8ee612ca289c5bf0a2617aa686c01308be35a46ff40e181be03846864d698cd6470437d862d0de21bac6b4499b93360ef45414e0f8e4247c2701d185213137fe33586330c5e117c1d24dfd96662c645918b35161a2cac28e8deb8bfa16726f4ceed01c5268e1de83b9134537962588b2c938b1b2c4e2855c9bc71d546eec6711665271635189c49bb70f943694dd5867628d46e9ceed1edd074619381d09ba316dc3a04dcb8cd6169436942d785ae142c2da4dc7a49e1a7a6dec39d25160b5a2dac52b0b721df407085b49b6f1ac43654daf8dfa14ac37b4d9b882a02ba29cc03d05d514de29b8539099e069c2d949c1868627026c8c66b015e3dd43684d678242359a6c7c5c51b1e15442a784530ee5363e2e2852d18221dcc22d85569b1b171c37886530aa1360e1a1878f1383270417e431589d20c542764d818da6032c25e4d7b8216078a6b8cef50aa135b63358ddf097248ca6b4c5050aa9198e331899b0b1a2a5a331c5850b262672306c6610cc618347d64cbb81c206b24ecc20b1975175e2eb89d8998b33147af4d67821e00926b1c34308220e9c940814707ee007c8a54d61868e47626aec7551665353e1a183fd21f6104494083a6954f04340004a91961a0ee45484a9f953e0ee4591488d8e36104444685ce93e327c41dc8a0c8d531aa463c4955954e0ee459941ef848e07ba02bc0571bae25540238ff49a830384092444388861542697c51f23fa3d7a689c5d70f0d132e265869a8cd319a47fe4d0f866e0a846774d0d85fa0e9a680cd87074d246e359891b04a51e9e74d81a905721e9a67fc8950e5d338e1508ce299ef0664666c523199933be2588523033237a42d14ce98b7e12cc3768ce1a41604ea66dc4071e09334e28d92628a1317842844cd1929a176c4014ccfa222168a666d11b218d332e335890a9993482c41d491b92361f5a663c2c302c2305a662c1992319330e42f887323bd240e48180ae9947148c0cc85cb1e093086608855092e716fc295904724e2176c708488d911a41fa2f3c52b24e108f6150897281370ffc2aa809b0a5e14b4126823d0049137e053820c89b71f3c3a644d98bce02ba1ccc3990736057c66184df09b6136468644df9c8a137c688439b8736328c26c84df1841330e6898e5109ba391a0c7c22d034105360a6818e85d3100c17440cf85320a5406780669983171c4434cbf872a0dba41dc5c310752686065809487c70f8c3eb4001800226823e7c0010f9d267e000899e932b00044ca48a18002228240cc001103114160008504888700042214201800208023b9c0010ee515d600085748ca700043294573800215ca25cc0010971193e000864e87cb00041f242f380020bca09ac0010269055e0008156870b00041c242f580020bd216ac00105a904ee000813a846300041184cbd800241f265dc0011e5932e600092b6996f00047f843a580020e92063c001018d32d600092bc9967000492f4cb180023e9a355c0010d55328600090a68ad300042b44c9f800248b264dc0011ee11e5e0008796986b000461a4c8d80024862626c0011ef1) (q (ReplayFast.packedGroup 6 0x26c40288b1a8097450c39788950e460f4c6b4804a81bb225c41c8ee115261e3422389f514d63acc06e8ac281eb0cbc8f5404b8e460f4c02589b11372265c28e89f681db20e4430914303460ea434c921501da2af44d38abf158a147454985fd11120ef41968fdf044e09248328ac281db0ea443082dd076a17f44d889b30a3a107c4d58ec5044e09248328f1481bb1004221404b8296166a019c6ff1c21003e0d1921514ee1d540078ac71c2e2ce44dd8b27076a1cbc44d889510de1fe44218471036a15ac2b684070db6172c87386428037052c6cb400f8eaa48540d1800f07521a6402588c7003608fc561401b958a2afc23889a714ee068c00d8447220e217c4338843104a12b40af80ec80372afc23886990752068c00d83bd006621b44308875220e1e7c06e8abb0d4608147ee4033947a03d455f84710bfa269c1d486470c861a8c35380dd0066441c4108867095a1ecc0b3816d038503d603880731d6a2aea06eca3d089a2aec75a8fdd169a1b3c8a08ec31566438c1508e21093631ba019c913121e218486791070892089c0198229236a3b143e48ab30eb6149c07a812f032e0ce406e404b8d320ea453b82dd118e012c11fc249047d012e2fe8755076a26cc78a84710096111c883885f108621ac323837d01db49942b6404b876a26cc23885fd0d320ea4076886d10e2012c42486df06ee15aa076c6990752006c1da89b308e216fc2fe864706ea0df402588450ad615b428d85230b9615544da926f021e49c43468ec3034e35fc5a685b480972184444879f0a36148c4d7804b136a270c75a400f8eaa485453b81a30e5e226c437800f01da2b1455f823d8bfa1492076c00f0346485453b872f113621bc3aa867f209208f422c825701da092414a90f3188e17d42b883f9057611d42928b0f14a6283c94d80731a0911d65268b09141211d4573452588e23c84321447580e60a8468242578346003c391867f04ab0f4c72b423d94ee1d54397867f1d66225c3f7872307a619fc319862d044e19548118e4f151611c4542400f8346485453b872f113621bc44b88610eaa003c5628abf15862b6c883844708e21e7c3218abb0d463ad47ee86cf1bba1b2a007c1a3242a29dc397889710c2095c02d9107088e003a02dc72f112a210c3fc889b10de1d544db8b231666014609984710bfa15b432181b50b963d32007c1a3242a29dc397889510861fe444d886f112e21d44308755219e441c3cf84490066003c4638964801f40442fc805b118e003c5268b091fba2d34257823d15cd003e23a84710c8e190c02882550d46003c6f189ae801f04cc0da856b0ada149c29181f5001e174212bc1a314ee1cbc44e8765112a210c3fc889b10de208c44b88610eaa18242239107136e2c8c599893f12762a2423884ab026617f412b847513da06d432384ad0ada48ec293852504aa017c0fa87b68c13068c53b872f0b7e225c3f787551c0617e451b86a50c122a2c50783ad1371182644d886f112a37fc3044e039666380c5444a37834629dc39785bf112e1fbc3aa85f91fca007451b8a8b2392294a51bc89b10de225c40388951bfe28dc304c4710c12190a701c5fd1bfd1a964d98a85075a282223ac5fd0d4a11d432142578bfa1a9c12b46098d46210c3fc8997026606d42b68407244508fe62391630cfe182411f80ce92ff0b8c1758e9524e90ef639183bd12fd37fe44b87ef112a36fc4f64de5a07238bc6294de39d6a3f744e286cf1bbb4504761828d0cad270e792920492cb2c3c5a68fdd253647fa463c3ff0ae11e0e19e88c68a13176c28443eb8dde0faa1d6c3ad21ad10de21b8964820b00ac082476d8e321e0a38ec06b13850fa61f4876c80eb14b438e4027804e01d251ac33b14690e1600a838489df1aec929434985d20d242774449889217ec30e4d698cf6395a6aec755150134360d185671df61c1c1978f1d0e5d110e44b84431129342e2c785951361110e2fc84428b6b11344d744438a3a48e48f042d78b2a110a096c5b5099e04b416b43eb8dea0fac9384469914601142344c9b8dea14bc2968c8d06d9012e2e285550e3a326c223804b06d933be28e91b0888716244d9411f823e110a1bfc33d0dfe3ecc1bf82470021326e19f8d6703e6326a0dac133036a0e2a671c413015d264e4c98b14997f2c8c6368b189967111c930459b876a166a64cc14924de14bc2594c8b8042133a463c3cd07f2231c0aa4c5581fe31b2263c0ff098e49b2601c755046501f603e825895db0c9c1ff89df1d2a090476942a9855202ba2d9d0990b6529f615c90a2946f159c5428a7d146e46cc5384ad598062c72554c5e3060529de3818ad48f3331542b346bb8d760ebc1d98a8a8d772b141dc8a7682171aec123823902151aee2008fdf06e2046c64d410b8802042c64d836a877b0ed41de89f48d570cfc65f464f8ffe15a435d462f947a08b45614393866e338a0d1c39303461e64335864f1bc6093e12486ab0c5e1bcc12747999d0a19ac14ac3ff13be09041938e9505d60a5c14a83cd2281193e554864f0ce2068c1c98e850cd616fc6f191c1049241243178d670022434c6458755158a283c59c8aed25362c943cc833719de2cb256ac7050e0e2b52554c1a30c9e378c2e2866b08b22aa4319810f1ad1193e6b6867103460e4c3358de304923acc317912b21e6) (ReplayFast.packedGroup 6 0x1eb44038839109a31b4079833914a203b41fc833d169a00445868edb00e606540df917703ee481459543398dfe0ffc75083568453003c11f82dd06721c1c0d1861d0452166a30ec00f03460d242cd45d18bb61dc21a4c5f910c221d430e90cf088e089c1e68ec5036a0d248ff8fdc86731c1c0d183390b37225c4ad872e867301f419483ff0bf2068c4308889219e0cb4113833906dd06d641c886106ae06d219cc0f307fe213441c85f9034601f41948889065a0da40c292330be2172c56a82f706710ca6423899285bb08fc179800e847f068c39182dd047e0ebc782895108862a1211fc2dd06ea08fc5448a0d16320ca407f87f5107e32fa11fc1a305ba1c1c007895b0e5e225c43087ef21fa06d411f85258a1215ca194ca89141a49b458c42dd86ea003c0d185bf05ba0ebc78289eb150a1cac31883291466193c35d84710b36155c08b85248b37111c51391071b16217c1be886b0ea5149637e90550ee229b404b844d12d90ca61d785bf0dfa17448188973035629ec414921514e6356435d852306f642c41eb42dd8b7e003c1ba8707034618b419485890e5e225c43087ef100e149407984b305ba166c3768ce101d9149637e81a30a4a43542fc861d0f3e2a0422390550ee118b62df862d01e612cc376813b06421afc367462d8ba216fc37e87070caa18b43528b2315121624818881d15d51a962fc861d1fee1d8a316c70710d221943fb889b0c59195638387ed112a18b686a872f0b122a1216ecce905b918262fc8f768ba316fc37e903105b904d609a82490de6311a18bcb23062e2c522dad26d1411166e2fc88611112441c28d90ee8a4f0ae41fa4525a1aa2a2223ac67f0ade176c6c08c1c888716246cf43dfa30220f4437929f047a1aea1edc8390a3a3b846ca8888877b21bc29243578a7a44241ab43759cc2003a0dac1b516310d5e58c8b2323022c3219ccc6d16110ca65428a4d125e2c8a007c00f060a1d542df8fd905ad0c163aa8d0a823f171c08f42dd865e0ce212bc3530db21cba127cd35081626c2086c11d021a0e92076ca0d15d63c6c19b83db07be101c0ca8199165649c42ed88ac80fb16dc0774061814a0ca43c282e2801f03b49008061060a03b4007807d0cfe08143aa89a713ea2aec362807b01661cb48258ac5157a1a8c7f985fd089603ec56085490962447441e42058cfe157436986cb13c20cac28680ae80fb0c14076800f0eaa269c56189f501662af418b844f01f6286a030c061242a003c1828817118e01f2030c00f0fce1c8c102824500c1081634c800f0fce0c1407687230eaa29ac4d38ac313ea02cc07c8061157a089c1ab41978eaa2b0a030c06105b903d67768e9081db1d5407a81a30e0e065c076872f112e20e44dd824f1422081458e80fb0a92111c2278167166908160cb80f5242a068c38380ed0e5e225c00782050cfe092462884572092359c8694205967221840d18b35040a45b2127c0f5032e003c8068b1d04ae19fc127425783461c1c0768b35128a3ab458840f583461c1c0cb80ed0e5e225c3f7800f0eaa159c07690d501e626ec07a90d3163901f612087e70d56277c37f87190d8a1cb435f8c23015e004403e82559bd204920cbc75506ea09540cb824918a2311c40b870704ae19fc00781a3088e1cb435183bd112e1cbc1d48ec506310ef62fa883910ea271434488a5076a152403c8a0b01f626d21dacb0709622c5a1bac1970cfe093c12ac723032e19fc0d1869904a90d2657282a114950ce619b8a7a832f065c182833903461c1c78a872f112e20e43aa89b7141a316c47a8b2a8673065c00781a30eaa1c1c15d83b50e5a1a8c2278d5320a2147c2578ff313690c161c4800e85bb0f4c02542bb8e5e225c114c861062d065e007819704ae08a43aa870703462c6452589b1076a1cbc44b886110ea433c113872d0d46477c4bb829f054212bc5728ff307f20cf400e801107ea3a6c15d42298eaa095c0cb870703462c644d883b504510aee38c86ff067a29f212bc0b3001d08a6397889b07fe0c9c8279236832f1c1c0d186990e5e225c3f7819704521d5411fcb191496472454142298d32003c3aa81a30e0e1cbc44b87ef04522a2486a80f321a508a60d187070e5e225c4309107040b111c3f141978346065c3aa87070d321cbc44b88750fde218458c8a83136217e488390cf075a111c1138a07069206d63cf8b06832f1d540d187070d321cbc44b87ef10c2003c7f28197132e26dc197879f0bf2441c44489af088e17146df41978fce1c1c34c872f112e1fbc4308723036a433c1138061032d06d654483ad1419065e3f3889710c21c8c1e990cf044e012a030c3270cf63c7c175404b864e25fa007c04b2402012c0b681a3242a29dc02580ed0e5e2254421800f1e021d5490a8e17167211c4030416d8eaa2c9a076c3b3076a26ea025c75500950376182826880b70204057404b801e068c8a1804b157a269c55f851d1aa62b0c94f867f158a0374238872f1d161a645138eb28097450c00781a3009603b41da9215108a21b44d889b9136617f423880518c8e0df4030404ba286003c0d1872f112e1fbc41c804b162a26cc87e80f516462a14124803318a232cc504404b8346450c397889510861fe444d886f112e20e4007804b242a014428e8ee1088e016c0b3c24918a1016e6a9805a80a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386c3bb8e2c917b22f43bb85bc918f231c69547cb874a1bda0b2ce650936397a0acc7cb02ca056469b4889881e3e940a8c93b111212a424e84a3191d036e0a880da89c7138c2c88595144105464a48c4f02a225aa4a4c153129225924b9c49b12db123c716496b985e30ca4b2cd3b091234f24a4c16502b234c42448d329277222449d849f092e32aa49dcc95094a39ea1b8c02108cd02ae05583708eb31d64534492f98f638f42478e3a911322244978499093632ba497cca709423a3a435c86b08fd243e62b8c42858704cc16148b98f6e22e2463c4a5091e349a3dec6b10cd1036e06d87bd237e30f245cce4d1caa320a051cc9301463272447c8e90d390dc60c18370911339fc73b84a7192121c60228eb690db318c6fc848f1bed21ae2878fd090930114233465b8cb6425a423c84718d2122c63348478926129470447e398d6382c2478e0c8bff17fc3f148458042005c09242359f6e0dc2005c00b04691d6652e875914c91f8e3f18c68904343e486747e398ca120c63345ff8bfe126c2478e008bff17fc70447e188fe056a3e4cc75090631da239cc1b08e5057e0af80db0f7b126c2448d888d7726442c58a5e8caf195c35d8ed119011ede3db8c81091631fa3dbc49323391e6637984448f1b04cc56e478596a604cc569475b81f61d662278a1b22111d4e1508a5c8db317e48f646bb9d12120c63e46a7889e46e465646a58e420504689465587ca2772317d0290be518762ef895e8c1b0e943cb89828ba314242f7459ba4663e04102447588ea2c62286c5950b122722267cb090b1a26ba09dc5c10e36396409d44758b0a2c8a1efc71b0b6e0d5c2ed88b91292143426784f70042069a1abc41105490c4e38d88b885ab218443a9107232225da102c4bd1bbd080e83d82d5196d04de3818705164903b619382670cf6307c17540518e36099c88786b90cf61832007c0512402003c19c80ec80c30184048913081db003c09b8135026e03b410188170409080e0078137040603b6076813700a2003c0d187231cc20c4c1ab89510f4a1c141ef43138eaa29ac55e8475228627d439780ff112e20e455e8c6d157d03b600780ed026d0aee79285f2838b0c4c3a6413780a2003c0d18137038a1bfc15d87550e562b0c55e8339157e14748d88e61157617046ef8ea101de176c0bb4475957a161455f42bb826e014400781a30eaa2b0c55e833922862afc2c282ba838b04dc028800f03461c8c0e28a7512a20ce42218356838b04dc028800f034611d43aa8ac314d62af419c852522862afc51e858502e6071223ac75515762b0c55e8339228616d455f4137801e0bcc00786fd00a211d466081370ba229b209bc72314ea33043de85f90eaa29ac19c8357089a1e7c42f8869100a1f843fb859b147a18bc039813710622acc2588cd114e5166e1939215111e1aea23ac00f0dfa01440d184750b3617462b985250ba1166e660800e88eb1d545618a6b08ea28f431790f1219e0cc44348ab30fee2b2c67444758b7e1bf43aa903115762b0c5358ab3067225cc90a833122862afc5608b2115890dd662990390212045c1d24357a58e29c204dca3d077228c2028c051013604d400740518eaa0dd4028800f14220d5c19c8b2686af01442b387990136003c0768b1d01fe16146864203840e11d204dc755013601440078b350b361bfc10183571d5a3a84593861d163a485459c862d889e157a30ec75902ed080e2cd8051001e2c441ab8b2705e6080a2cdc0510136295438381a30f32159c197822d02e60f1444b8b390e5e01ec2c48b268137166c1ff86ff1d42026a2cdc09b0a4a003a126c5c51ec9026e3aa881706ae01445888b35001e2c9c2cd809b04072c74228855f242a2ce204dc3ff0b7e046404d84b3040614b412684648b370144593837514221c1c00781a30f32159c197859b163a16d62c289448b372c9c37e85bf20622bbc4b98b2f0a4606642cd80f309661bb42f5813b0b961afc66d874c8b373bc44b58cc48adb0cfc16e43e98b823f621edc529072d0ef638c8aa886fb1f9c44843578672003a028c00f067201421a4c6fb1b510ce638c85df17220c0a196c5a5254a02ba028c75500a10c5e822923285bb1bbc61183e90e9908fe2c78589152d08f61039232845314246ef41b587ca1b3a03ec3eb0ded0146028800f026a01441ba8707001e068c391807d075e2a1440b929f040a1aec53685fd01da25448c083bd107901f602883750346205c0da870712b61cbc44b889b0fde21bc94f807d10ea20e433f822907b6460436e832f138a2a02114c23d163506d6028800f01db19fc8b190492382391203ecb150b6a2a12028c07d047e08a490a8b330bfa0b7458c8b2307520dd4383800f034611c418b80ed108a21b402840ed8346201c0da8b4d01d90c5e37f83ff0aca26241208327244e3a8408a82eb00c2024203ec2290e560ea416e823f0e0e068c03e832d0672293418b844f1aa6219c28d8329107e16dc2ed85490b5e03cc257815508620a8457343398346110a196c707047e0b74114807d0e56003c0d18b1506924854422886d163611c43a9837d0ad615b428d83290b9649c42db85af20ea3b0c6c5407d8e560ea40d1807d0652354c1ff86ff1d4248549138b0716360cb4279422985ba08fc1ba8707034608a45918a0d16321614397889710c2) (ReplayFast.packedGroup 6 0xb0c20b86bb125e10845c840db9fa61b3c06d86bf21e629f2231ceab1e561d321d2c28d21550d3e52b8a471322290c4f3844114c10bd634e869f0c22133214cc07303f6335a109c02505ea037c2bd402b8056076c498800e824b2f2c01e825a820b286c350869d002e3aea067c4170e9900ae90a82990056059a047c4f1007a023c27480a71b6500ae14c8249124a0f0c81d87231d0a00ac0828ec506761c6c455800b020e115402283a5233e0092005c45504920f0c81d804506761c6c6f28fdf0dfe21c40928627019e118c1248de509ae185c0ee8dfb1c46084c0058275228238fc0178d2c8017395c1248dfb0c2e0d3c14e8caf2052002c6ec4105853204140b344638de2383a082c92506760a6437f871b114609241e1903b008a118c37f8045021e152c3e5402b92ee0a62005c1050056002a4bbc2490fd1249614c82490bcb1fa400744538e86497434d4299a42a0a6203fc5c520e21c8419d86ff1cb21b1406b8dd3112235bc05783e509da40147a2807f08a6009464689248b731bfc39f8dd488e71bfc81d8dd3191910fe390833b0dfe1b146e98a350e7e1a046b7831485771bfc090810f13dd0a6614c85e50dfe3ab447a877085330a6405982bb0dfe16e419d85e518861204130871b053225dc123827104de304437b8615087210fc239497785761bfc2dc833b0bca310c24082610e360a6481d89810e7e25da621c2bb0b720a642f2833b023240ec38d82391e2e1cfc0f7800088d324444da42998066313c37f85e5057611a46e982990b72314c6214c578bbe15e2629c4f503c9313e01982bb08d216e419d829904e2390437f85e51ba6310e3f38a3489eb09ac36944698dfe0aec19d82990e3609e423444818e3613d477686a888d3118452a42998576260439f8fd90dfe0aec19d85b920761c6c2348fdf0bca310c14c839504aa211400980370c2a1bdc29d864d090211ca14cc6ff0b720aec19d85e520763f7c621871b189e0e8c0bc8298989f0aec2dc903b020e07bc19d8fdf0bca1bfc621871b08d2098410d86d304ea056a621c71b08c209e46218255006e056a621c71b04f2118462183a302f2056a621c71b04f2118413e815a987b18546b54c3784621a72596c26b04e21b324bfc6cf04ee1b2a132c8e904ca0092265c8e9099600922f2c6b3139216e415d8cd906761bfc81d8fdf09921794090810f1659179638d86b30e9639641ca82b51f7e142c0da44c9a0761c6c12986b31cb2336419d86ff03de0464083888f12fe2304948924f004639040ce853a8577003c35989c90576003c35985b90dfe3b1449e836d1fbe0da439f85e50242043c44788e90d3613246178c33898206d2617c6b30d9e0c8c8648023184913263598121021e23a434d84c9036917961ca800f06d616c456583168b631acc50786cf0dd64324925436b8d6616c42f281b48577003c2dc82bb1dae046464d893d24ae0daa615c97d001d0aee15d8a97801e22ce35989c88577003c35985b90dfe3b1449b8015003e008c19f8613111e22cc1b6869b11820ac439f819d184a2a5c15d8eb4984b49740fe419d89920f940ce80ae926f3b14359893706da0454083888f21921b3a49bc6ef0de624da4bbc10f02421bfc01288a312ed098e38d841504c60e7a1c0c3a307020a4a4bfc8e9004a3fe44bf49ef984a0092000cc9b000233ac77689ee984b114c7fc9004965b1c6c47486f71bea09846084a998e36487487d841115323b9a446cec507f20cec37f888c8b730f0c60e800e81af16e406b491b8d661c643c9891a941f1acc48dc91b0e9525f6359872c915b2cb458d89b918b6283a349cc2b0d95030e2ed869312fa030c4564c239632164c4db4c1f8d6630744e48ec493f70a1c4fd4c1d8d6630ac4854c1b83f606f260bc5bf0419088e2938223181b0ae476c4581989e373424d8580977f16fc82d8d711d8d2e4670c92871af92d5e8298f950d35243e4e88b5b16d62bfc5148f09166d1aee66386ba82b305644878c36918f231c6124b4da12e1b2a590c67f22552b6e1408f3c95ab092462386f306d927be37f8cbd06d9206e4fb89ef0ce2206a565c84510912b1e01d89e500cd083610685f292ef04847284813902611fa242cac7090a25da54bcfb3152e1182563ce5b190a124c72f4ab38e7e060c2f94485893e12146434aa995fe0a845324a9788ce1bac1324a93a1c249ec6de4a6d94da2bd210dcfe1043646f253ec0d3015d0b0e56489bd14ae0b0c5944a6d96262b3c52c91b316a11e662fb864320c6187a3a9cb610ea62bda262c6f50f31099613284c494ab056c14489e883230194105819093df19c43398b5693d327a482f8a551cf6122c73749e993d227bc73b848d1cd5295624b84851d0d286e5df82e293ef27dc50d8b5a947b19ec6db40dd853a037414c4a3793ee28c68e6909116e9286e225844f169527de226844f1685272660686ca9387264c50b49a7801e25aa0afc15f182d264e57a8acf168e1104589416582ca32224bfd02b0d3525de64484891cc51d5e3ab829292d727544c389cb139e26b44e889bf19ee26423c2ca2115ee29745a18b550f0a01cc0cc8cd492cb1c64361920e8a0f29a45178b7316d22d842838b508d1325dc8408688898b1314350494993aa272c4e889bf19de271a49dcfe10af922f60108e688eef17fc45e848f0936)) (q (ReplayFast.packedGroup 6 0x14c02581a680c309041ff9227067e0182029c053004e1cd2029c0530612012c01386ff014e0cec38d848104c202a44228c3c81531bfc053833b004e012c1848481207609c427a40a78056014c184804b004e029c07980a904820ffc11a803d04b102a60d9896b02b20d3c4e183d90175029e015830900a606cc02580270aca25ac0ac80bb03ba118422786490221014e184804b004e00ac37f85bf0e6a03bc4b58053014e0cec38d848104c63f4c13c8731015209c4137840e8153098419d88ab024202a4033827d13c902a626892a3015e00ac37f832b1ace228c1cc865702be2962053c05301e60c2401580270e6a012c2df80ef12d605641a780a91386113405582271462217c43387f90f66029c0fd8aac815700ac2df80ef004e1cd402980f3069e012c0ac92a3061225ac0b086f506be052405585f282c300ac02980f30612009c39a804b0b7e03bc4b5834f02b24a8c09086ff06d2058413c8ab30e6a052421b815a82c31cd42df86ed0292060c03385ef06561d0c367414981e6270c054926f0b7e05841c7854f0b7e3e8c134862f0525014e1848027009616fc18882990612009c39a804b0b7e03bc2ab802715b600ac4b592850292014a188c33b20761c6c11c8001848e0002184c02704920c2456a922f18a10c26124802715aa38bc6234299804e0ec41b6411b9d7a10d47c1404b82360cec013829906c20d7c025893d02350a6608d80270aca24f208dc8b30236009c1b4873f06d5046e01392270dfe046c14c83950b610a6608d810f024223a401392270d66492c617869a852f3aec35042238e36283a0e2c42718ea25b471841b396ca2744487858716b5046e013809591660db2013c095004e3aa204ac3c3012a1c641e686ff02360fe419e81b30bc614c40e290a3028a1e1a0e2c0950f2606ce08d833d07f202541e686ff036607141c4822322c2075e1ca8c0c838b009c48541b381b6046a0bdc533127503d629a80f4823f075c4de411b87860c6404a411193fa28b45018a21144a28bc51484e30e160cdc28f86d882072ae456e8a4315b2431c57040bb95a62d545a98b5f16b62bdc05d922b066e23ea05dcad316c229748d98af6812b00cc04a802707862bb2050c2690622071204ac027079a02ec1b2836306ba06cc04a86ab12163b646a080370a95025647083cd004e02ec1b2836306ba06cc1e185271d2a02840bd802b079e040c04a890b181a008c269847d1f4604444c889bf13a627444c380730cde11346914111823e04445a58a17169e4a240fd866f1abd044608d844d022228b42818a22822307ec6e78cf51ab614840398110823728a4532811b0531028629384df01420fc44ba8309052d06ce1e681b3078602ec0bd80f30206009c04a83cd079e00ac65d890b134e0564054834f13860e943c283d9989611442a388370ff2029c0fd90f4874b0f3401385bf074a17ca0b0c44d02c227f45178a2d1446280c512870b0bf219bc19b85231eed05860fd807319ae30540b08cf8874b0e940668c16874b137c23f840e817702ec06dc9fb002102ee01583cf02060f0c0138095079a02ec0d9890b01b6269a0d9c94d034f48142ed85b709be14dc27b85af1916069a06dc90b01b628bc0d98a2081b7075c0fd80db0a0e2d5452e8b4315ee48ac258819900e6333a1bcc6eb249506ce06d89fd145a285c5148a2314062894385858707b1036e07d8005069e01cc4c940bb879e040c1e183cd0176307406d89a681770f341e1814b0786040c60e80db00560f3c05d815994ae284c5648b1316522bc45988d0f167902ee08183c3004e0f341e7802b012a2d341bc8159017628b43378a28817707ec1d281ab0176121c0d943a5958e4a140d680bb092a30a20acc15905161b4a1bcc5bf238e0de2081c3cd04923144081836322ea15349174103878609246238027079a052c37985f50ede0f3c015801106de1cfc08183a5132226a44de89d31396271c4ea89ad0e16147419b8ec923650e966238c510dd63f4c1bc8ac71bb605621bcc4b90605040e0818c4683af295c5098b1309ca2c7a08dc78d16c902a65148b3715ba2dac2208afe814f27f451186391405025682689a11e8a025404b8297014a00541344027850e0a340548363004e029c07781d705d5029e01380a906c60e941468287079a1bfc0538719023619fc29c825482370f0c38c835d0dfe14a47488f8b12761e72053c0a905220f342a5802701520d8c148828d050e0484077854d05d6029c048402780660f0c01387190cfe02a47c5802b074a0f3c1ae836301e60a4414682870cd60f3437f92a3016627dc35588450c2a3a4428d8531181a118c1a78379138e27548e789d0804f19fc05483a5052209ec14682870cd60f341e7802b0ada11844fb81dd1c0a32446f88e330a8a06c408d80271a3e024c053c0a70fc115164fb80f3254615143ac456d81520d8c37f905c8a97211491782c388fa056a08fca5714262b2459e8b1316522cc4039813309623392054c3a5050e004405483ff13be15b41b740a9874a02a41e1802b079e0f3433582910cfe27dc08f828700220c6208fc46103ba352c648894902a6052c6c240a9a1a6047c33f828700220e9405480db8bb60e74549868c81530ec41438011074a00ac1e7867f079a25ac1e18291051a1bfc054814b04f2118c06d831d071e) (ReplayFast.packedGroup 6 0x57c00087e903fe091c2f28755026e1c6c1ef8fd30e5e38e444b8839115a0ca4093824108fe26c458a8b1d15060ed420584711a99091e2f2867f1d3107fe44287e90bca396415b871b029e0f7c7e98e3918ae11fc12383a90cfe0f940ff42498e0a1c0c09b83b91541091e17387e9000217941b9815f0eaa04dc194872f112e226c44a8839109a21bc4218241162a2c5c58e8b07163611c41da8e9d0bfa15ac3238f371c3d09062a085431bc203fc2258a04847316a434d410d8de2043469c42358b8e004c08e8e528447049c7118dfb1a5a3554162897a843704b41ce4213a1a61abc29481631c1e048a0ffc29d225600ec31941ef81fe079e8818d770e5d07964f68cfe83b703fc8fe926c83af1acc926412d82c604b20e2c5cb1e3106d62ee8fba83672f2c020825a834f082c118402f805e389a0ceca1b054e029415e41679a02451a0b0c1ff0b261b544a2415f8cd61dbc0d14159968601cc52e415596ca2dac5b983f3169504d645180a0823f2bd42588afc82331bdc1128c10822b18443598c251f7d044618e85f2821f273c25889be82173a6c6c3857a820f1acc38b81058c1619a2081cb4b16d612c45b940f59986433a073c7470e92247206dc2af06f22eda05dcb13167a12c459840a184323f9a047c2fb22f501fe110893480c3018456b870915bd0186385870d16cd014e3598fbf0d361bac0194001a42a0002025c6c1254e469c155841680571d9c31c4027808244c2008c00b0b02109432b400b8b7a25cc3e44001a38600041fc800b13020f0c0ed833d0dfe00449018a9902150046000800b07f2260412383c303b60cf438d841121f6223407383a08017000419e83f9004e1bfc89988910e8216ec00887190d8a482c1f280ad1ade02bc4ee80f506fe06a427583f5010a404c76283cd0015004600083f9004e224437f9133067a00ac1208989102e0a549138011108a2b2c14882c28057009c00083f90dfe1d042dd889122660cf4015804b181a075c01187828097036c0aa402b983e0002005c33d07f21bfc00886ab108a01840eb4001804e3ab40158001244e277c19386ef067e42ac49a4001804e00ac37f805306761c6c00080a10d8a012c05688ab00fe002c21f8dd3022a07940f3808f165a1d242bc400b8056014c050871b06761b14056800a80ff009c36280ad11220d9c6f2807e815b1acc0da40a1800200ac029833b0e36009c37f80a1015a040c2dd84c30c9a1d041b380bb020a041c08a83e5004a09841c041058e360954022803d0615040e01580530e36000401380a1015a0cec45586ff0176040c0838115011e08e410d8fb314a9023e38d833b0dfe260439f8fb3011e00947fc8314811f09840478224820721141ca8c3c817700ac029871b0002028419d800b915604d4013867f13ca059c774800a815b0cec01381191122043c63c82610575028619d871b0d6622cc264897f0e620e8a000c02b00a60cec01386ff1e2e40ec56a8239048e00044598dd301410006029802b2076091c56a871b06761bfc45980011f6609e452a40018e360002029c0bb004e00ac2e08597026a0bcc37f8ea10b82014c2f5835f0bc20f9436786b30e86474c18a405380a6040c7ee8eb51e8a02b4010801714b638aa056cec109aa02b435e81fc820704d417986ff1d42040c01084351d723d144958e2a8207119c27d82471d821354846836c8177009c2e085970dfe009c2e08771041a1acc054c32b0d9d028639f899f004a0994781843909d1025e77e8e9280c314c430a8e90809716ec34087408067118c186812080570f3401385c10d261acc2cb859a804f00cc47a802b004e3b1411c833d244e05541fc88b3181901262388798806f2a4c942877c80030cec78b903b0e7e08e412480008057012401581db077a009c0159227067e00dc16e89de806f009c01592270de60ffc12081db00921c640a481048057018402486ff1236012c013872d0d7e00ac9518037015616e47ec40378e5a1c6437f833904aa0e54123803701421d5a015c04900561bfc48d91c3009601844fb84610e5a1afc3628719004e025c19d903b08e60f948268fe10156047c56d81c50cad025e18c804880c302cc024404b8e32009c1248ad502ce19fc6238045087227944f0904909b2084a024c0270e6a025c0258049022a009c03080492546025c0258119022a009c015815f01520cec08140a981e623d44fb8159015202ec6258547107a20dc432880514da087c088415f84922c8204bc04b00920454013809703b609041ff92270dde286c0a4c2ab0243105c12940978096009c04b88b30991025e04b804b0092041c08a80270d6622cc44784cb11d23a54158819d0d35025e37f8223012d04465818a2d16da20d456f40978096012408a8107004e1bfc50786b311661bac447906d0ea2114c01189368093012c024833b03de009c2b280970207098c055c71b1fa60f944a180ae814f2aa45b94049804e012c02483eb06da48144e48095841632c2024c02b004e159404a91c315aa029c05481590176012c2308049044e28dc42f8867100a21cc41f8a6d020646045b48a5f23662bea054cb4b16e62bfc5148add16d629946878b648093009c2b2836d0dea1bbc379833f06823f4c05084d108fe111401280630092268414940a785e6012a04ac02700a7159449e80948097))) (q (q (ReplayFast.packedGroup 6 0x1f45958ef5136e163419e872f15d6225c2088eff109a094c2e583f31669001614a8079141a2a240ce8b23001e29d40028a510e4e0c6c09286d1163216fc4a686b311be0cf44db81e7096635c482d8109194204f20f3c6f1047100160078ccb052a01e40ce8b23141a2a2453a82bf03ce01cc0078723063616fc50686b312ce00146748ce1022e042445086ed111e1a6c82d82b3194100165618a89164626dc1e980f9026600149378cde86372c6423a81ee83cf29d45068a8915d610143688571163106763aa80b3033904960928aea833b000414a8079141a2a244be800f034606741d4834b0f01067658c80ff03ce308c7e3872d0d8a27648564161833a44c203cc0010e460c6c0b0899906ba0d04391831b02c2266403c8e850eaa2c1c58480a508862c421a0c31b02c201e439189990282177c6dd91050eda3a7c62b431b86360d041aecef500f10d0618d816100f2000438d80b300fa1d543928fd307ca42ac13783410bf20d3c42f90fe869f3bf41a783bb136a26cc0ff89aa869f2a14543882921790c6e3aa831b02c20ea403c872b0696014403c82950e363f4c230844d08fe0d3c58d8b15014a11c41ef84d1163a0ed4733434f80023a141a78b2508862ce4052c34d014a0a74359896701550d3e22885f70abe4894217434d8e3608c43a591390bc2366a1a5c141067f064465a431b8eaa058400080790e36266c2288e850e563f4c1f28315215609bc1ef832919490c5622887230f863a14396807b0d461acc18a826f0eb611a210dc4510a8d05860008160820b1c6c36082670209058610d86fd02c201e474285bf0eaa28145408ef5016626bc2678b09063603e43828a49103a40c4571421b82c201e47428755140a2c1c72c80010e362a047e981ef015e16142c98b09135e177c0c041618002058410d833f068301e438d841122721bf41a1807d068212cc37b82b909cd0d062df84110e360d0c2978b4902de0bf4187890305e50cfe03c822388221c6c129421b82c201e4208871b04361d5477f91390b961a8c3ff82531d0a2ec41ab8329026e088c19f8b1b163a424c58b433f81fe16d417b8b268447281c2da8a088437058403c84111d0a1d545418bb10ffe2a1409b85b482c31d5410d822302c201e419f85f91d0a16fc05983df06820cc41a5844d220e217c43487f71ebe03cc07c834d0e0a3bd44d9434da47a146c2a8434b941628243828523089a18221a0c0b31d0a2b9c3828ef513561634397889710c21e7a19fce8514222bbc77a80b313762c9c19ec0f90b1a1c1440e421b8eaa088c0b080791d0a0a5410d833d07be06ac19f844d220e21a43fb92111ebe2c5c1278199078e11846d2433f940e282c28f858f23610cf658e8a1107be114407f8d2f165d086e4ff821b15c9088e3aa81610ace17e403c89eb14f61c6c1118a83067a28cc059807d1fa616945428a87209e027a19eca7b016601f45428a8710523332111c5671d0a2eac42f8efd07be088a0b0c75502c101f637e852b114a01f20b0c93102c10a7638d818f8d6624720b0c079080a058438d86fd24b6283a0b0c16115ca2a0c5258331045a0f1451e8b1a82c301e47428451053a063c0b0833f067a1acc4b3433f9d0a03fc36891a11a5e29344c586a5149d0cf672c80ab132d063e4f5818f13b50a7653d8a45053a27fa025c6450095045608a924a8673000490a8a8a83cb4b2454283b314e101e60f287290e4600040f287a50c32053c00782950d66253490a872d14e613bc124844d043e217c43387550e56210c412883f00f225442df857110261e9c19c83af157e11c429184ab095a15ac6fb8db50a2e3daa19cc21f10be210c5428a6b08e2148c2b5837709e507963398339067a485400780011aba1acc4a6872d03c90cf690a800f03a2000400786b30e5a29dc19e8755089a0cfc397889710c205cc10f8a52867f0b5c2c4895b19d2293407991a0867b1d545428a8b0b123a9410f4339801e000419c86b3129a1cb432f8d5d03cb1d5453b8abb161e2c2419e85f70b12079219ecb0b0a462c2219cc00f1262003c00082950e4628f420285710d661cb453b875513ae251451f8a82863708b41dd80f902e60d6c44b87f30e5e219490943159fe6414c2eb43118b6e3f62186c2f106350c2e07e8b58861317042e842fb8a5a1cca179cbb11ac50b9e2008d7a85bb1bf416840e186960382161c71b1a9d0aee1f6887e82bb06c40ae42a784e60e9a10dc58f03dd00b6157802d0f8106ce2588566820f041c4608d02824b2f2c0d981250026005c1ce812d0de606a4765412d81aa258c26640378a5604b401b821a853b03fc8d04299869a3fe214acf0f001109e61fe90f684df159c1dc921f0acd09a672c80ae84cb0f1c72b40098bca002412dce5910750956767872e848f176c64f415f93462a2c1dd89b8823716242ca82d707722672004c0010bca057c00482470df6417477a811b102e101208dce590e3610446b189c104e62772004c5e50e36057c37d80090c0a117c22b87970dee36bc608811b05660ab4507419d807a0672123c0b302bd035e06b85e3100509062948994846716fc852821284472a044149177150d07fe291923c82bf205c12381ff00021c8c120815f0cc60ee4119415f800207fc62890f30cfe22143f485e502be396415b82228483091c0ff87231806) (ReplayFast.packedGroup 6 0x28c01b83670f01028e05183678e363f4c32a4361a0e649fc23e843d0b5d028e01b83a9014642a455583a9215200dc1a5836086cb16fc40c40a3806e0d940518aab006e39841b04365806e442c5558b6514520d945ad836700a22dc21b3c58301fe14742a18837108620148858f190b961c6c7e98ee51dfe02b42038aff014e3eaa1b2c03722162aac77a836086c71c7c820867504ce180a1b0cb37076e27421afc37505290d7658c83b915350436313810c869f115422e879686833284276415f8e3e057a19ec3fb21f50ce67b98624863f201418dc6a30f163eaa18ad25924950c4e51780ff16c10c465af80ff14590b6652e80ff13cd0b560b18694856f2ec40ce424f93ce03e44c8423383322a9209fc16300e903ae1a28232809308b402440df8d46190a061c6f10dea1aa201bc03701471c5465440378146000401b80c301be0adc4be80eb062204fc28f807b0c3a093c3e6866f24690aee8fd821a856f00dc00080a30186037c15b8051049e1c6c7e983e5215603ac123c66f0525030e05986fd01460ea406183430e3610440ce901722720e84940865911a60fda024c66f0091030e2df86fd0146000401b86170576485438d8e591fa60f9405790ab0186091c3a08189010a020c2024247856e04fc29180eb1332134425882b7049e1c2423f847109e638dc1988427151d030e38d86fd0a56091c06183de857714fc57842b79546272c1db8b28849f274c59d83b7155d04fe55289cf076e2cc2075c56713aa0edc59e40df938e2c7c1db8a9c81630d1c06f80b081470ea405183430e3610440758263074204fc1ab8343082205bc77f85e1015e098438d825301560adc17e80810351028e8b58ef5000200dc30b83a9049e028c193871b053a39647e980ab1972055c62b8c3900ca1b3c0408461212e372c902801116ba2c7c589898d05ee2cf214dc5832351028e0518050849f45ac77a8001006e0ea438d8e591fa602ac1f280af00e230e403290ab215a093c369866b05362a742b3829315450a6e14d82bb14be0a4c53442bb889e08b48ee86a715f60a845b4429b96be29743a98b610cde476a149c51d0b06354a137c6b90cc1093e33d829a84930d0c80b41c58a3a071211ac6110f3903ae38d80ea813302641494233846e1462109c71b1432283a058c2670e2102661308d8e80b713046e340378002026402d8e850e461d5439580b10e363f4c1f290ab04de17e401b80b30c3a2ec44cd821304661f0a01bc0990e461c6c7e983e5215609bc2fc805b0eaa02c439587251d0a0ea412d87c3033a101401b899b042608ce3ad899684270eec127822d09f226aa01bc26f0bf21c8c30b86fd1d4201e44cc8037044e0d3c8f9419d8e3610446c14191810612f2061c71b06ae030c18992710d721f120afc71101be31e2058ca330776262a04cc3a9069604ec3aa805b1dea3a1430b84610566014438d8e591fa602bc23f820b015602640d8904d00f1026672c871b1fa602bc058814f06e602ac1f2806500e2002c2c080990f761efc4008761077e0c7c94191dc81931bf43a0409181920242095c085064a250a08dc139015d021e043823480b70c9c36983a900b619ec08d8001033a00043918999000204ac4cd858f0eaa187418a412b80023f94109411b864e19ec3f38001028222f40c8812b0466046c03c82e31d1a1f3c6ef412b840e0924935827d1c81046e3f38001048609c41448e4123f2092409540a38e42050474f908280b7016c051861702be0aea02dc05b0146000439186171332046c226815f08c22fdc0f842bb864e015a159c44f089a2c1a02dc05b014509263748da880b7100c2e18d171cb23f4c02d80aa82bf3f94051c67b0002028c0af819d9d1a1a8c742871b1cb23f4c184829d187209bc75c8eb5095e111c828415f8002028c0af85f704921c8c03c899904e2087c42f87550e36396414e826f07be0bcc1a740a38cf6028a0abc0af0b4a02144a140a380020c9c05190ab0a49028e77a807904e20a2430b846100f20ea438d8fd308fe0c9c14e83df20d21c6c7e98d611cb2053c15f83730156080416c8c39098a00442c0800b0bfe0e7c3bb82f101ce028c0f480c081d710443c7409b8066003c8558323107502262e4808918e501de12882171f3100ce03b800101d600cc04d80b30b12079204dc5c10e4600044a885851fb20792019c72300ee0004075800f0b821a641d480331fb2026c0ab8950813701dc00080eb0b82026c1d983af1fb207943168338813700cc03b800101d6003c2e086990752026c05981578c6206441188ce91bbe228434d90df02ad026e03b80eb001e030c391800114e6254449880770002026c3aa8a6b0f1227d2019c0eb001e0674075800f0002101475086e30dca00cc9254139846204e212ec4c1015d08e6223862083f31304056419d8a1220547e490aa827b1acc12e91710de21bac15d825280ef03ac00792150d661b3c365827712fa07e423e89c90d260a3c3db8076824b1a8c16a4109845a224a075ca9700f1029633d881f23361ac4305826b0bb101f641f80ea80f30a5403c80050eaa2c32002c0010eaa067403c8295141a2c8c544800500fa0ea43c080a5166a1c6c1ef8b2b0a4604242ea8aea8213066474e8e591dea21540558b190f6a01c4812407d9d0a067414a807916461c14506831b0e36)) (q (ReplayFast.packedGroup 6 0x30d45a784d1145a06ac25881990842368a02bce8d00ae02463a4804680af3a3402b809116be1bf42df903102b203bc5574159960628b404a81590fda3d7c07990d316ce425c82384b316da146c2978199035a3d746d58dad101a156c88a4159900a3d740ca81990bce2db2048c057145a3a3404a853d00022abc07f80911606056437d8bdf174a1f640938187109244f4242415987f603fc04a8dd11d422db45a7851f0896076c8c98adf106e09248a48efd231e2dd2048c0ff0a7a025490887ed0fea201441f8f5d032a06645b6923116ce0cfc80040578806170c8ba809103e21bf41938bef00ae118440d8bea81232dc42018e8d02b22d3c22680911b51056636484031122015a04ac00b000213ba048cfe508c22faa044ca6705422abc0cd91df222e3d6a023c001003317ac2e18ddf003201e456d907901121184023862b111102266ef90790be217ac2e1801900f22b6c39181510122082c1b48305011102466ef85eb0b86006403c8adb02a2056c0ab85110ae902261438d288033006404486832355022600c82270bd616dc2e190791bbe17c4044861713ee024404a8a17168e2d0c28f80ff0a8e28744208b510fee069c4cc835a812b024483c8ddf0112185c4fb8019044e17ac2e185f102ca0252062c9fd01fe2b4a04ac095018a086c36d8f730c45031606288690fee0d6c1ac800b065e2b4a062d091043e2d843588b5e812b20f442088650fee11aa048c0890032089c2f585b720f2377c5528a95153a024428f821b057620f42b388650d62087c5574089803217ac2db85c320f2377c2f881f701122aac4f98aa5152a2a7428f844b012243d41228a3a812341e42f585c302ca17c2044d0790032089c2f585b70b86377c2f8809102ca006411385eb0b8641e46ef85f103ee03146ef90790bd616dc0ac82670032170c2f8844b011221047858591012a26fa133cb5508962d1a0acc0190bd616dc2e190791bbe17c40ac8b55144a03fc04488410a92164404a89ce82b341e400c85eb1bbe17c40ac85c302cb02543e64159844e170c0fb80891082464c062ca21017a0d6c3fa87b3038609140ac40bd80162542044c22703ee1ed43fb835b06b2002c1978245011102464fb8a2916d62d6c28f80ff0a8e21043fb835b06b2002c1978adc809b03fc19c4019a0f2377c00c867f0c662c847878f9505dd00666ef80190d9241e423089e90a220f9200ccddf20f2118413e85eb0b861cfc2f886d30d0627dc17382f11be200640ad838703060bac76e82671a95006683c8ddf13ee118471980c51be217ac2e185b70da617c415185110afe02443ec8e7300ba01346a5806f0f9a053c10589d9017a3e740b2876b05da0062173c6d30d0627dc2308e3105ce056c15185110fb235243e689d9131a108472e42e79c6237bc1c3818305220bac68e8d4905ce391a178cddf20f217ac2e186d30d0627dc230873f0be2129424580911c5a056c6f6838703060a441758d1b1a8e390c173c2c706a228ea048c5eb0da6170c6ef85f10546005c04885eb0da616dc6ef857f0a22055c83c89f708c21cfc17582e7073631745468b4a85cf17c4066857484fb17ac2db85c320f2377c17389dd0da6118434189f71cfa37cc73c8e35094a122c6498e6d04fa0e1c2bf8e071a420c3473a42e7a0f2377c364918705ce27a42308b2105df00ec20742e785ce31444fb8e811cf2128c73e42e788c23c3c7ca42d9801629d2153c00b03ca2a8c56b83ab165109be42387e284cf0b6451d42179b4e3d7a108c7ef10720d5436f8b40835f0a848748f5e832721b463084a50916317a0a3c3cb0d8e02ba047c6eb0de60a9c8dd408993fa290c5568ace807328f4007871f0071009e0238026807328f40078d8d0cf6099c137400386ba000c04482f080070d7433f85c306ba3be410b82ef0026005c01c8043007e023c18781d905ce3fec10883e704e20a1c0d78f4f03261ce40ee81930e720da40a38002861f08244e4830f0462404a047c21720d635940474369801618621aec2170b860d741fe917505de078c10488a90e820da4118901c86d7002c27743698d2e1b2a1aec217056a42548e58c4085e319fc177c2170002094206acecb0de603520f4cec3144e13a2092c5c10da61b3c3358124838b264415089ac82af192c84b412b80260dc2061cc110aa503061788f5281470d1c7794009801211643194083a5662642028c6ed018500de00f801304a1002e000800a8023058c89f400b80a2442c00580370752205c1a589208017014440b805102ae0c9c88582bf006e0ea43c08083029e1c142c4812b15221c6c72c8fd31dea02ac90a829d197207142308c39014611fc03286cf2302112c008800b0b02481423886a3107a366459a8b2b03d2030443c82ef1d4d04ae0ab803700a21e040958cb11d19055e02888172216014401b83270752248459b871b1cb23f4c77a80ab242a32e423f8157187201942308010867f160c5af41c586ba2d6a051c95516e1020e54f8b6480a30da4028814107520cfa028c36706d2028c01b8a9f0b12020c548836b19820d748c088370eaa01444af8843038a2cca1b5c0a306d201e482680ab9cb202aa041c03701462a7c1b4921512aa11c42c48e850e3639647e98ef5015602b41f280af06ba15cc36780830b961a8c4f883c10eaa20dc62a8a8886d3) (ReplayFast.packedGroup 6 0x10412c411d846a260a047c7210002260c3098611011e0c9c3f385290dfa1dcc478811d0365023e0a189830a52441439092550a1e00840478307064a02ba0d9c1630a0a14e4091402182860d1c39092551306008445e86510d9900862948143220a1c8492a850f0042222a009c013117a00040938535068e08741be92848027007c01087731dbe04ac0098f0f1179004e009801f0df60d3c314899e8303093c51d416d9ea235c470e855082a706b410b8304823f0b5423c40ef9262038e06880e3096614b4297820081c71cfc0778fe501a2010c07284df11ea0b8439f80ef1fca058c26a8eb9048a4162068cfe5071e137c1fd873f01de03446228c3905ca411c15e801f05fd034607181811fca0e3c1fd873f01de083407280d1002a1ea2071cfe5038e06041fd84df071e05b47ff81530e7e03bc3f386fd03ee003417b811f041a461c38780d101c60b9425989350de215847d1411f87523f9403c844707f61cfc07787e7013a047c0d98b6f154a273c07c8f5f0fe621943939107063f09445b5411f95f62c1408f89ad0b163a0c18dc4710623485402b41b383320c4418d810f01f206cc54a431b989236e42478db0862306640de8ef10f562a5455185671dfa42f217bc735036a22e20e3c73f062106067f28f8082db02bc0e380d10f4104ee1059066812f025c18d8ef5001d025e0b685851e020bdc007816d0b0a0c6c0d1813b0eaa396447a871b1cc22c5c1da8fd300f202bc1138181219e172c04b885e8277003c09d831a85ef094418f416d8002094418d81a3001e05b417b831f8eaa11d217bd2bf11ea1d5458a8329027639845848a0901fe0bda18dc75505ad0c5e65880af0e9a0c1c3674311819a0832187c5670346433a186c00107a509a63628268860b3be44d6875513550396072855686031a0c75440e3808a058c09190590c4e038a043c403010d08d6305823483cb002c0f242f380161e92178c00b14e50bbe00584ba85db002c6e142e7801644da167c00b0cb9006e0a7801a85871c6c17942bb800215ca15ac403065906de07f851f0332331485d9144806308b42fc833105423d6c68391f70fe61fb401887df10f220143dc91230d161a3c7d580b7036e1374180850103da1dd20d7c2a100163d7c0d7831f0fd90a965c68c0109122fe2151c7cd0066261214ad0390529001626b8004853f32b46d0821e835b3be40d6429b8b8240c2129c70d00c1094612882530be109f65178a250962285a087c10f13a909e64e7859116a902ee00780bb0cba1e94258856704cf0eac5704265865e0a6a129c9dd0bc20f920b3c34302cd03160628a7884a319fc25c80470d9509264df928d130d00662f48018843b1bec248421b827a176c2dd821b213216cc2d786e70dda408210dc6ff22bd078639e86f683af053c0da41c38e4606d6000836881eb1a8c07a416f88220d0c0b741ad9e6a26920d5c6f10c521552074c5c90806023407482e882cb4a740b241a78046005c128419b8c7242cc8d941898b82170c03c41878002048a0b2c57f0aed0396093812301ca153a0accc191eb503a60f0829f01d1054e39f84bd1c5206220a2c00b04c9033e61d84da812b054c0da4089801e2cf457084091609018628f80ff13f1015e02b80cf145a02245818001155e0184079831101f233a44e94061967600045578089160605145af80b319a22d9c5b68523012a089c0cd8b71188e0d9c2fa8adf00c227e204acb3b000205145af8aaf14ce033c516809506b61fcc3fa88650fbe1ecc0b28b4f0b7e00045578a6702b20c5c2ab416580e60b3c21481c282b3111c22c8d6d22de2dc20a2cb3b00022abc53380cf145a02540a2835b0fe61f7c0ac81f708520b3c9198b4e82b3033c516809506b61fd441f87b319da070c5a780711d6a111c8c98ddf0bb62db20a2c001155e033c5168095044e066c5b8836718a22b7c22381db0a3e23d45b640cf81122c0c06786ef1991033e0008aaf01122c0c1fe85c3167645d45b8805714ce08b40a2866b019e000c141827915be47548558b74819f02245818001155e0ff42e1917516e2015c533822d012a398406783d317721d020a2c001155e022458183fd0b8645d45b8805714ce08b40ac83f107de000c730890b019e0f4c0a2821d07062b7a0acc4131075033e208871b176209e416182530439022602b8001155e02540678b7103363d6c3f6880514ce05640b28b7505420c6c044416582b2396438d83d50d66371c3a5850b015905660008aaf012a033c5b8819b1eb61fb440287f310ca299c1ea8b3b15be3a5c8d9829f16ea492c2fa86eb0c3e048433589e0819f299c0008aaf07aa025459d83670cfe2b7c4f09049056a075c5ba82a12366202440587f110f23d6c1138c470bea1bac34586a3019d015e0ac83fb00ae101c0b285c10a1230fa0b2c16515be3a343598b7500022abc0ac83fb0ae22d7c02b8407012a2d3c0c3874f0dde1b8c1f881f11ba206545168b6d22ee3494936418780ae101c7e38b6700022abc0b28adf065e05641fd857116be02545a7882b13a63a343598b750d7a2cec2ed8b6d09a2169465884b1041610842118dc482cb3a343598b7502b20fec3518057080e0d5c8a48ee521ee2db40ca85cb0a120a7c6ce8b4e82b33a3402b840716762c0c2048adf054a1acc35f86bd1dca2db45ba85090b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x30c05a806f00da094449f822d11d60c9c369867b05961c0c076894708620494499889701661cbc77a82d681db000447e8251127e08b4475829d019306c400d8033018f094449f40c38036002c1d78912816b00b400d81b104a224fc0198e85001601e4113806b00da341c48f841104461c6c3a680f5128d00b600088fc8037006c08588bb0002010401688eb11fa01b403480b501f20b3449f80c3018e1ebc3f883ad0cfa244a063c01b021622ec00088fd00d202d407c806b0381006e016801b018e000447240c7803600b406180c704be22c2063c01b005a02d4061806b00d207ec07c81bb0f5e1fc41d6910b11cd006e061801b018e0324076825f022d03b6034806d0f723e1441640c9a216097c45a40c7803602d4061806b00d201b40fd804101f20b340dd87af0fe20eb488582511231006e061910b0002030c47b825f035a1a0c12887e512122414099858b0d0619e4165866f003502d606380b5119a442c06140b5818e000446588d1005a2324034806d016a3e1c43e40b5845a094446e405580d601bc034884a805b030c00088f50df2031c035806f00d200b42df90310bd6172c05a88550b42236c48389290fa620343d98054816b000401680c30df216fc81880c700d601a43da880f020202d43e983dd119623dc0df916b03f606b205ac06b00d2233c02ad00f037d00b606188f5018e01ac037806d00aa1ebc3d887ab0fe221e477e8805016a402c2d085a30192172c36d85230fa60f844a989230d460fa4016869112b902d6061800111ea031c46d8939120e255c3e980ff1252325c1fd89170792173a02ac00111ea031c0358069016a015446d8907204a255a05ac0c700d601a446888fd204a24ca02ac001018e01ac034810b00aa06fc07681fb117d015600088cb11aa22bc020805501fa233447780b50b0e233c5d888d88217097c061410191fa1f4c48f40d7a1f6169c77f40c980022402061c0d7018e238c0358069021621543da81bf03ee419c4b090250185031e035806f0202170c08e87db1dfa201447a80c712de24b480583fd0192258208ec101023a23cc034806d04a225c43dc80c2823b23d40808135129e04b4037806912de0474428882f10f205044bc87eb12e211342704141820206c404e9011069225c209ac12d020206c404e806900da02348b38971026a25bc08e885110f240444bc82af172607c209ac08d034a3bac38e86b5097e0aa2096c101125a0404063880d10a6035c08ec101021701ac037900b12c202cc6c9896880ab01ac037900b1a4a0152080c10108063e82080c0010df2042c47e8fa107fa23e408e88ff0b8601ac034923303920754103820919e213c46798101094a304a08ec06b04a2242433c82cb043e217c402910b07ba23da085cfa104be0ff408e810b0b2204b2085c71307fa0474020810b026a05042c58926828304d433c83fd124e01ac03482cb102611c469381cb1b6904d605a80f30d0608aa096c06b00de04b41288909089e355c47a8906825b047402080fd11de02d447a8928823b01a403688b1116e1f4c40587df0f72045e12888c2821701ac0368933117e254c4768923076e1f4c6838809045a1ff44ac86390cfa2452076c06b00d240940e080fb0359035e47a896e81ab01a40368790818f1f4c061c001121902d681b87d2816308b468340a191ea24e2043c6f10a5e14ac2968021025a021c012408f806206ba03fce8500161cbc12b86d521b5006612885710d9e049c151801917461d02020c3a90e6a075a01ec2d905de2aaa016c2af0e321f9c4b2802d05ea1d24085816501a9009e1198a7e8043008c30982ad0365004e0088013023a14a42e38f410dfa1c840138219011e008409a80c68023008401e8013023a009c04787210a521bf4050813500020042010c01304861f9c44880210dfa1f9c3a04021807a004c2e38041030e02c413f8020808314a401386fd20f60474232903e807b009c01e92970a521bf41689216807b432c94b850f0dfa454423d40138082004c01e8f110282009c39087e70a521bf481f8117143605ec11087728083004c01e90cb252e143c0a0811d004e1f9c2948fa3250a10cc3b9802511060b74020803b016a0bac4ba818a802700f40a0852907b63ea422d8012807b00f43f380ec807b1f9c013803d06de047404787210a521bf419382e31ba63f9406b807f03520cf201ec0c3004e260c3f3811d011e00f40768614807b00f401389830186183c3ce40c3804e00f439086fd02f5004e01387210a5215f48828433110614a437e89830406194c009403d823a009c39085290dfa050c01e804511461194012822105d20004061403d9fae1f9c04790550572058400a803d067a44c20b0c143030d04768b180271306181c294821d117a1832061c0130245009e1a28343011e030c01387e70a52022c0f980432261009e00b87e70a5235c42e38027048240fc39b816081870d1c1a2833b0dfa0094869836503e2058a047c001011e0d141a380c3023a0804012843b252e071a100c08f0de610b20e3cfe502450476061803d0fce0962061c7e724b6047404780c30de614a40f9857f207e466c5ab41b3852e1a7208ec0c3011e40fc390800b0a5200ec2be83911171030e04783450186023c1a283470de63284216408f811e260c30886130fce40fc08e8143004a) (ReplayFast.packedGroup 6 0x492c02986cf0982045a03ec12d021a163c128812d021a1c6c38b87190dc604d40f88079044e01f209ac251025a043438d87170e321d5403e813505da2c345998b23230219c441f889d04a904d611682b3149a157c529407d8eaa028403e8abb157e0b04562407d8eaa0ebc1979023078a1fd4587807d01d9028647a8b2b15862c8c1979269014226dc7308a0c825b0944096411b8416046a096c11d0dd61acc34d81f90e1e23d438c8717023a1bac359869b24fe1c6c9258e95026a2d7402b810d13ee11842388e011dc639c431e883713da04b414f8ace8283210c3fc832f18b204cc1c6863f0ad504d6387871911ea2d7438b8057023a043438d870115ae2d9419785f70ec6217c6658215168a170400086b30d261b3c15386cb03d20a3c45c412d95ba09945b2411d8e1e1c6438b871b021a23d40078b5d04a2047402b810f00021c04096844f0cde3ddc1978efb05262b5a096cadd16ca2dac01e8b37065e094c2c1882b14523b344198002823b003c02b800115462aac1238566821b094447a80010e1e1c6c38b87190dc6021402b8b55153a2d4c5698b5b0bee316442f87ed023a043402c8c9703e21f3410f8b430a120aea08ec70f0e2e021402b88f516aa1c6c569871916a6000454e8b5b0bee31643f68a5d017a4722086c0010e1e1c6447a808516ba1c0454e871b15a60cbc5aa8b5b0e2e015c2fb886310121b8c0868af703e228840cc83dd00b1045e1958c4c821b1bac377810c821f17dc2fe8b72821b405c3a2901882170ac444741078b7e11dc82d410180020a6426940fda2421d3a07ac9e31eb62ad2076cef91d7e015a074c0ff21850026004810d052902163aa8059a42a2c6c1288b190bee03a407680f5163e19b40008a8300b20f141978331157a2b9403f83fb112e218410f8621219e2c1c2238b1d1d423ad415786e5010a30da02cc0e9064e03d458f82511632089c0c480fd001e00cc0e8840300b2345c0a440fd84a22c640748327242a2c6c07a8b1f00fe225c430821f160e04948558b1c81eb0c0407440ed800203d405e40e984a203a458f80ed01eb010442c40ed84a22c645258001150603a458f9215163617dc8858683157a1f948e48b150fda316447a8b1681d3000458c9215163619b43918a4b150602f40b98a3f01ab225c03f401b803606ba064caf303de280203fc7551d0a002c12880c90002033c39782550e0a1ffc8878b23150a039c03f8a4c819f025c35980a90699032639082510eaa3a140058fd300f625f40598c571a161cbc36b870316722ccc6a98b1a80ff08b403f40318e0a1634397401b803600c2063c01b1861030e00d875c816b2d4452c82a115e902c630587bc814b178406740a181fe215c1ac40498e120122047c22d21b621f2046c04110b9020e3aa8251165501de3aa8b2a80df1d54543406181fa084201fc03d089e02f200cc0010cf61a0c1b54003937a00fc498803f000623d400c830909be0e3c03480ae8033006447a810f000206b403789a9065e09444e889d50bf2000c4c389cf0e021c6403089cb138e148c9328fd480333f4c47a84d1021e26fc037830d135209444e889d50bf200fc00189cf000206b417385a50d9e3894351842910ee37244e587e7003101be4ea803f04a2274447a89cf0e3639647e980af0b4a1b3c39386a300d226fc4888451138e15c4071906680d3021488c403f8036000c12889d1000206b417388c51322020c01f806913aa17e403789a900d6023c182406f8bf247544f1866b0fe621e44e2406b91ea1c6c77f8e59056e0b0c7e980af04f63602034c00104a2020c4e888f5139e06b44be80771216272c111866b0a4626a4197870d1e960c4201fc00104a2020c4c8800313a223d44e781ad05ce092401f86b312fa01dc4b389cb0446148c4d4830d23de33ec2fb80a500ad00fe0018249137e00041288083130e274447a81ad13aa043c2fc8c711062271c22385bf20f2419c3569195063a03940218cfc8007000c000825100d6020c2e181ad05ce01bc855807707fa00fc034407791ea273c4be89cb0a460004128808313a206b41738305020e0cc47ad894100ad01be00d800104a201ac041899113a206b417388c513aa05fc18281c500620564210815280070004128806b010626442e189d111ea273c0d682e7137e000c4ea806d060a0ff468b8cc880db3d6c88b90c6800701ac4c8825113a223d44e78001035a25f44e585230006084c32f89a91aea015a001c6b3137e0004128806b0106274447a86fd0dc61b944e3874b24961a6c228913b00062eea035cfe503e20c9c03590ab04a227444e389bf08a20c9c47a810f20d211845f9406b83e21b8c7e988f5011a24c47ff8dd680d3088c3a0830d177100fe2e4832b064601a401f8c7280d3097403b405581e603a2016ca9513e601cc51d401b80361d54016801b04a224fc00088fd00aa003c4898069126223aa034c06900da1ee47c291c880ab015400088fd005a094449f806b00da088c14e891f016223aa02ac00111fa094449f805511a201ac037894701aa4044475887b1fca214c499900b014100b6061802c80ab01ac036800111fa030c06480ed1a0e247c02a8223128d015602a88eb000223f406a80c680ab02d400088fd00da030c03580ed1a0e247c10d893900aa093449940ed80360324742800111fa)) (q (ReplayFast.packedGroup 6 0xa3c05d86f90dfe30046078bcd17d219041b54093819e02ec01180850e761be402b809303d202aa05dc67b0dca1b8c33080291481024e01186fb0df21bf404940298dca0214761869b00461cec37d86f90dfa09d41358b8f171a2dec0d180290cee024e23089f7170500a60d18023010a3b0c5c386fb0df2400c8928b8316fe186c3438b728047008c39d80850052050c33b4029810a008c761873b0df61b9437c86fd0dfe11840148283051a09dc0ab869b01962fcc5f0800b0082024c31a83610175032e37d86fd08c229bc05fc49b1809024e5fa8bbb178a2fec05f87c680531bec37e84610051008e0968134802f021437d86e50dc61bf437f82bf002e069c1408ad1050609ac889847d004500d624e8b8a805300a4254849f17f100a65fb84a11815008e1528019803203645c24019890e12545c1401780320afc042873b0046024c00b828f04ea0a2c01a8be502862f2460386e50dc61be437f8bfd0cca18ec1b540178126006401182bf002e2e240148bfc8127006401182bf022e005c46b82bf0032008c08b801701260a3406580850df61bf40ad88b902560734005814d039e1802049c0850df21bf407081dd17ce0a3420740178196021439d8ec3200613a4049801708fa19ec0a84117810a1cec01a811702873b0c80184e8822f0a2c13a828f0df61b9437186f90dfe199408b8c0117c60dac337803c822f0a3c246848b181500ee238836a8047021439d86fb0dfa2e640118b9508c219dc2768b97086a123c233803b16ed008e24c849b173a0a3c5bb40198df61bf439d808500e20afc08b8019004604a433b84610286127424c8c0482872fd42518bf6825319ac39d86fb0dfa2ff424c84a717e204a45c24023803201c4042873b0df61bf40118c07180219dc2308bf9092e302a011c019051e050c0118b891706125c5c54023810a1b9437191971d86055c34d912700463eb43a5414380e2021439d86fb0dfa118433b8b85026b2ff42528bfe80330064096c48f0053124c602401980e204b439d86fb0dfa04d4146828f17022e242418b8308c213b421a884916f200a42388018826b1cec37d86fd180e2e34241812917f104b6038873b0df61bf43358487091a2fd45c4812988c204ac1c28142822f01c4042873b0df61bf408b8461025619dc094812d0cd612541c28135028700ec1a0413596fe0b145bd412d8e76021403886fb0dfa045c2308677025204d406786f9010a1bfc18d82a6822f01c4042873b022e050c33b8129090e04b20a1c6fb0df21bf408e4135826a0b145eb828d17a104d65e1828d177104b608b8489025a0b145eb828f16fd04b69618bc282532ef41628bd4823b00744fb411797760b145e9411586f62b22070c0410df2070c00140c98df21bfc51d8f9f14ad02863ec8848810b021414786f901420cac0da80c904d23e42067c6fd003903265c08be5094a2f9a050c08501421b2419586c50ef6338c7e440ab96fa2e143208b8e814302843749216814309dc042c32b255d02062e4903908b2092c11d8aa71c95016e0058266806f1b0c02d401d80a600dc050807f112e02043aa8059113a20fc44a8efd113621e472c8e851fa609442e188f50c3a327c61680af019e0ca42e585410a8601a404280f3003a45a42cf819503b2032c36786a30d7237f45668ae314924334588401d803a0ff42d68b2a810339640298fd30b8623d40008403056a0a7464f8c2d015e30d407381e319ba020407080ab025102867e9810d001d021611190ab0426032c39e81de80d323d40568190806f021412880c900fe225c74280a100d2000401b8755141a276c0b989ea806f032401b80531fa6396408a85c111ea25f48578c39223104563aa80370192396403f889710723a1405085c111ea0004067832903de150c07d89030359043635986cf06560c5a064c2510066003c050800111ea1d5402c8ac315122834595897d01fe11d486140a18002028201bc001006e0286005803304a20b6201bc0a1006e094401980011e2500de050807900d2014c128803711ea000403c822700fe225c1288861021a10543bf811501910436000807904a201fc44b8861044e1d3435980c98eaa043201bc8f500a62ec420880370e99028603c806911ea014c06480a1176210443a68251006f0d0c0298001006e069c0b781a90a76234c0f090fa814330ac0428251006601e4113875508ea0282074c033032d0326064872d01223f1a064c079044e01a482688f500a600041288fd3034e1334064800f012e01fc3aa889700b20ca43f78839168202ac7ad83048193283c359901c80d303a472c80531fa60a74128807f112e1fbc4308e85001623d400085a5015e1b3c03486a30d7201e4369822704e202443a78fc702ce172c067875500b204346fe8f5b159a0322086c30f151103a6029818f001d014e128811700a61c5c00087d1023a014c08b8ccb000203a408687190e0208fc7898d5d053e07944a2411780021c3c029811704a22aaa08bc05300021c3c0748a950e322a8c38b8057053e0432074c11d0dd61acc03ecc330d35014e12886e300fa04b408688f50e361c640298eb100660bb408b85850eaa2cac56180e91419045e01992ba80a704b438d871901364aec096810d0dc61bac38d811d00fa026c3aa858505da23d45958ac3218603fc50691330d66) (ReplayFast.packedGroup 6 0x3b409b8a4d15ce19b4084408f829e1c8c0da8a09000209445428017003203e455f8ae71e9201fa003c007020101460038050811b001c0514085800e084a041c007023101de0038a0e80df001c3b84065800e07c2031c0071d410186003903080bf001c7c7404f824e1f340da830d1a8900f600387408077094404d87551586000454480170e4600f400e800f11ea02cc6608005164626dc16b803b147a2cca01dc5230e0e19c40a08cfe806b1acc3a540059df200d41288077006a0184338805f000a00747f28001009e00ec5278a87158205cc06a4061800a00d400e803902d1017e01a83730136020c01a403b8eaa00d6003803503e2001201ac001154a00ec57e833104a22dac530822d006a2d1c226804f23ee06846658b6e809f0004167403f800e384a01dc0071c26001201ac03515fa00ec0028cc10006001c0008041000a3ac4530803b01662d8c552825116d608b45988f5b0fe61fb443287f9239a18e402b8ad90796443c03481468077001c0008aa5000a2d5401d800304f23ac4530825116d608b4046403b80a600141038fd30ade01a418b4035800e44cc0024031878e170409d8d8f0bd60d142f08263015d001600280310002097c552800500760f1c1a5800500763bd4002803104be2d8c01d83c704a22dac512803500022d5407f844f0b06350c0508e4880770014018825f15b2193c1288031000a097c5b5803b00ae17dc337808f14c200fc1148b46807f19bc38585f7065e00c45128035037213cc434851b0fee49b486a926316a900ee002803104be2cc201ac00107521cd41674005800a00c477c80028063007400082f1010600cc03f8e85112e00c403c822700de1fbc430866706a603cc36e82390d5900c60188d8f000e020c0198e8500020bc403f8897007e05cc2df8005131e1d04184829d01c500c604180331d0a0004178807f112e00fc0b980050062263c19380eb024a2732018c0831dea00ca002c00700823be401a80310b7e00ec07c800504a22dac027805f168e40c457e8f5f0fe6219410f831080bf013c018814f0ae203bc184404f9df200141288b6b006a2cc40fd803b01f200c40008041029e2984116835b0fe61fd443287b3239a015c027813f0cf61b2c2ae8db70a261352027caad168d0016041859502d600d401d80f9008200cc339807f103a225c44e88610f5a1fbc0b986670eca03dc94c8227045e001403c804f03f62ba400f8a4e809f013c0ba817100be1124061405f8ef21e8c44081bb03d6067a01dcef9000200ea01fc00100dd00c677c8001006200ee5438755154900c600e803b088e053c01a800102ba049c77c8041166209e45aa81fb143e018407884ff065e0cd43cd884102e21ed460d81eb033e1e8c3ca912f0ab234fc26f803080773be400e831f006a3be400e8001029e057413c8b55024e113c6a540359df21f5450540318b2201843cd80f902ea017c0b8804f21d64574415812f0262210419987b509fa067c3d180c3085611bc23c8d5080470d0c2e9401f800e0a6a00cc01d0032007c03c8e5904463bd45d882c304da067200fc2231dea01aa00cc0e9002f0dcc0078017116601e200bc001002d00566c78613003e005409d81390462042c057401786e61d540198017141a00645918a89098e0164007802321aa0eb407989b7096604ec37686f11bbe08c434d850b062d008e1b987550066005c00c8b23065e003c38387ed0fee227c09e890b165619ac29180310ec626dc2fa923321be046a00cc3731855005e391800d800200f2003c007001a1b3a003c017000e003414886d2800f1bf400e800701c21cec44386f90dfe001c37e80e1017a005c032806300161bec37186e7003204ac4538bc7004605f42be82a70b062ea45ff8baf018a158c1bd8c09184e2fb2011c6fd002e001c07086ff0df20034032873b0046263420d85ed184e00ec5ec40238dfa1bfc37d801902562f1c0068ba1000e2e7c21280e1002e1be4032873b0dfa17b45d48c271f8e275a00cc6f90dfe001c37e800d01c202f400b806500321cec5ed8023176a10944c68ba702f217b461380348047005c0c18022807710642128bb2806b002c00686f917b62ed45d68beb084a0452003cbe5001a1b4c5f3800709162f8a003c007092e2f8200bc017006a00ec00b8035092612945fe403b801a1b4c367800714dd00d600b800d0da61b3c5c4848b092e2e140038b82802f2e2c960800d0df61bf45e780bf17ba2fdc230900308663fb426b8b9b10922b445d78ba9002e2f02014c01d16a5008e5fb8ba70b06063200cc6fb0df21bf437f803e802f0b1c04a400d810a008c00b802900760064288800d006a2e0a00bc28b0076021400c9097012602ac00b8be48157021400c803b0a22003401484a309322fda01dc093005219ac01186e50dc61994193803b170a2ff41408117025100ee0148023091a00ec5c4828b17c9024e01480190046021432d8275231100a601482770052008c13a8b8c8053006401180850052425c0498b8d18020a2c5f4803b810a1be437f803b054d024e3648018805319ec0118b8d05162fa400bc00b002e021437183270162003c06440198176008c37e809304ee09ac13a827300522e345c0801900160e1406e409381760214371886b0176005c37d86f9012618dc19380570ce6298a049c0930516))) (q (q (ReplayFast.packedGroup 6 0x74010803b00223a140128245005e003c28685c5002600c472b828904e201447d4873702be07a445c4031804a091400e802100760044007802f0a1a090c11b8e8506e61714000826d04fe0a1c14280310ebe3f146104031803a00ec7428025048a0084008800f005e14341428287195e171400084df023e0f42017c01d004a08dc6c74025803a008401d8011001e205c01280310a19009600e85c500763a14010801109ae004c007803300e219dc01b8025078e363c0a28de7041e0a3c017403780760dcc00988b9081e064c13d828d04de03044974025803a17140128067019a17ca019c025003a00ec03f889b10463a142e280210002004c01b803901ca111c256846d0066231c69682911a2900e601b801d0076009417d87970042000400983c71b1e3454641826111220b6c8a682251f521b8491f4037803a1714010803b00220174448803705be00cc1e38098806f19dc4634033804200742e280548063009400e82fb004200ec008809701d63912012c01d0b8a116c04584f08043096c01d401785561adc17a40158eaa0a7400a4013801600ea007c017001e002c012400f802e004c00e8031001e3a1403f889710c200cc03c82270c4a111c01b80211822010c3564037801e3a1403f889710c2004c0198079044e187c36e87ef00020d4c1874033802e3f9400e400f803a00c40098017001e021c0194021a0aa0082018c01d002600c403c8fe5002d00c600b801d1fca089c00e80331d0a01fc44b88610c4a111c82d402580ca00ca009c01d002e093447a80390062026c03f8897109a201c3f7889506e6135c00b8005004a010400980370a4617e42fd87551422066477790151eba168c2e681f505f2103425b88271021004e00e809b002e004c3aa8008804b009404d801d1d0a01fc44b8861220e111c0278396804b00c404d807f112e3a1401280f3002e226c01c801d002621bc3f78af906aa1c1436e8327242a2c0401e86ce804b005c04d8e8500fe225c44d8039003a004c4378861004a111c8838af90e0a0c9c90a8b010d9e17dc01ec47101bd009600e807500d2005c04d85c5017213c437686f10dea14bc045802504c2020c16d803c809f026c03f8897002e013c7514069802e026c742807f112e00742e282272452111c02f84f0809f3ad416f81248063026c01c807f112e2184000830f044e005c00e85c5007a00c40688308807324c400b40378e0a07fa00bc037013601a4000809b1d0a002c01c8755002e29240b98a808073225c03f809a802f005c39188750002007466088f5016600e40da8005001204dc291804f14f628cc54590c70bee159c20f808514d5013e00b804f148a294c19891e2809f1fbc0b9822d23923a143368f5b156d00de00b8001080a15c400e4017807e185c00c40158066005c561400d9cc206d2003c00d000e28a401b801516ca23d40598bb1000a02ac57f4015806e1c6c00a800300022aac0038a2901f22cdc0fd800d11ea0014778852315fe088c208806b16e6024c5a54037802a000c0008aab000e28a459b81fb001a2b74186832f075a1fb43fc803716ca04cc050838b16b616fc0a584210c5e35ca01bc0011556001c514801500062b741d687f50f661fcc43c80f9166e07ec47a872d0166177c00281bd0d461acc35c804f0b321a245b94007800e00fc57f400780ca0f5400380690632001c0348add14ca0f5400a8003166e2d940cd803716e501a638d895f1cb23f4c03480ae800f29940008aab06620f5447a8b37000e1c6c4af861d010a39642318fd30b9646545b980a7020630b40aa8dc110aa108c40790b8800f0f5400a800d15ba0c3404a8b650e3225f423180a70206001c70a4095966e102453283d5002a000c0008aab033618e45b987fb00ee201c3758314806f1acc3678323006e02b200ac0151696003447a80051cc228a40588b5b00a602ac28f8aff012a02ec56e80850822024c5b940bb9cc228a40008aab11ea001400680b1002a2d6c28f89f703b502c605d8b7301622bfc47a800501662d9429185bf166e00045558ef519c233a456e87010e2e03cc50a8056817702ec2df8e6111ea0054000803d0d6610140f38ce1017b041c76a40bb802a398451488f5000a025457f80b116e6003459b80011556216c07986b303ce12ca058ce61145223d4002819901662d94291801516962cdc74e8855101e3bd41ee8adc802b08f451488f5000a003400a80ab15fe014c2e08ce0802b23d400a822900dd02ae0008aab16b6028e02981b6814303ec87585870b5502561fd88f5003e15c406d800516962d6c0298b730a3e024c0738047808e1d2a049c7ff0e9e1d3402b85cb0d4637aa047c22d06b50206169803c80ab3e042f940099df22ca40008a85054e020401d807f112e21843f78009161201e411383530dba43fc04a40099652015401d8009006226ca040c093011e225c00082a7150a2ca400489b3003a00ec7428081164605cc7f28a4c8103007408980750b920d7c0d580808127023c44b8b29161200ec049809584a22c8a049cb2910c2087c3cf80ed020a2c9a047cb2900fe00ea02ac01d165101067ad8f5f044e0152004c01d0012024c5914009807601fc44b87ef011e01040008363150a00742e38009044e3d6c8c58ae681271c8c2ca809300022a12049cb29011e010401c8065007e) (ReplayFast.packedGroup 6 0xc47a800500020194114806705e6017402a800d0bbe017c007805300de06dc1298039002601aa007c8f5000a3be4114800304a2001c004853d013100360078ef911ea08a4001805d04a2001c00480110bf200143a78fc71dca014c02f806b0b7e0242004c6b300120034367801f0a120c840fe400d9df209440038009053a012c02b85f700ca00044be800311ea0014033805f01b6017402a806b0a4600e419791e90332102467340098d6623d400a85710012005c47a800c80131acc00486eb00f9005602980099fa60432001c0091df20044128800711ea000c010400989ae002435984d711ea005402980350fae02a405240158d66135c47a8571002a005e01a874d07c601da00ac4d711ea1acc006c1e70179002647a86b303ce0024375805324961a6c2df905b01024212004c8f501b60a740908fd3002d000e1288007009a23d4002800d0006014c043800f0125000e006800304a2001c02688f50d0a001403d80250bf216fc0308008801b000c0d88251000e013447a8685000a01ec01284b10bf200040068009002a008c018803b0a461c344fc80f319d2025200ac22d00e61134418400d84a2001c043802900b201048f7803c80070944003804d11ea1a14002807b004a17e4001808700520164020801523de019401e400384a2001c02688f50d0a001403d80250bf20004013801919820034001803f0bf2013403f8523003a00dc018803b06621c34015401d8a4617e4116806d00e247bc0194019805e007400c91f500a1009e0418570801300040168009054e01e442d8cd3004d00b62588523004e01c4019832f0e1a21dc4fc8fd50d4603cc2e588990965009e19881991d3a213c42a8863101e1c047ae840701250086026808b000a018c04c8025002212c400085f91472010c03a870d0a460084515802d0092009c19b8ef6805b013400880050116018c04c84b1004a000451c80210b7e013c30b8f0d00c2044401680451a2206d4213841d19c2342468c86ed07ca1d143a38bbf0a2901162df830d19d206142f94021800201d4021804f00c600446608065000606d464c830d0042066c09980491e1a35e2012c001000a39640228025107628aa022c61703620114208871b0016000400885f9008e172c073807f07e6214443c90c50112023c042407f80ea01e4011822d00d9011638d800100221ffc049851b00fe023482d84b3008a3bd409140259cb21c6c0088005004a024c291883b00390096008825b002a16fc208871b1fa6396400580250bd60cc43a480e71b2243c4028408f8e36148c04984070bf2023c198809f22fa2cfa047c5bf0822002c77a85eb0006172c07380f907e600dc42787f1011d026600080110bf2013403782f300ba019c02f85bf012201ac72c8ef50bd620ec001816d00aa03e442d803908220d0c17e82c28123148c000806723d247bc40480691fca018402a88350071022e0268063000a004403d805f0002019c02e82f30a7a014c28f85f901161d34048805500ca20ec0348e5923de01aa048c00100ce03fc42d825300721044035408b809a018c002801100f6017c35c824700ad01ee29e805300f6172c023407b8a3e17e43b48f610b39018e6ef80632466081428481d302ed01360488617000223d44be872d00f602cc1f4800500221a8c02b811d0cde2444410806f00ce01341c4808a812325f40088617000223d4396807b0166001435180570cde02441f4811d1222019c116806881233f1c007c32701221b3a003c00f000d024e0078092812f003c05a402d801e00b204ac00f0301000e0078002804f003c013408b801e09f202bc00f00ad02260078ab0810f003c5ae4085801e1d4a041c00f013901fe007922a80f3003c57d4075801e2a8a038c00f15e101be0078b4280d7003c5674069801e2962033c00f1529017e0078b4480bb003c589405b801e252a02ac00f142d014600789e6809f003c5474049801e29fa021c00f14f101060078ad2807b003c52e403b801e295a01cc00f15e900de0078a468067003c55c4031801e290a017c00f142500960078a028047003c52f4021801e28ea00ec00f1445006600789fc802b003c5104011801e004459e40138e36104477287ff06860fec8a3881700c23d4406b808d035100460008567002a004c00c84110e36004447a802301fa00740b385a504f61b4a00ec00f0002159c00a8013003210443ff805704a2001c89c86a317622da40248a688033003c0008567002a004c0088a2f15c200645b0831324da1fd441f88f5000a464c00788f500220944003845116a2007c0374019801e00042b38ae1002a004c47a80b30b7e00145b4852304a201840038a6923de043c2b48056802b003c02d4013801e00042b38b050662004451788f5000a004c0598b6910b603cc07c80031dea12cc04486ed19460c0a009c00f11ea00140008567002228bc0518b60802309440078011007e2c140008567001a01945348007045a3d6c3f687f90fee39840018013001e398400180110002159c0328a69000e08b42e18209215e2da4185906716c1004e00788f5000a00042b38b05066232d45b485230c720f5c570814700ad004659e800f84a200040078021003a15c400c8404801f00840078079048a005400e803b0042003c03c83270b7e15c477a805f1972038c79e80d2801f)) (q (ReplayFast.packedGroup 2 0x16c2fc806b0e1a47a491e83930fba20243f684b505921ee485c92a901ea02dc0f680c6802723d40028ef90006003c059805f0a460034034800100ce09440038009002217e402e91ef00d6396477a82c3033a09ec13986d2801f3be412880070006002477c88f5011601ba006cef904a2001c00480110bf2) (q (ReplayFast.packedGroup 1 0x23d400480628003003477c8251000e002400885f9000623d4002800100b6019c034800f0166017c0098039012e0054005801a802b00e41988523045a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30239 : (runProg 6 (evenMask 217) (s30239,get4 s30239 0) p30239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h36 h64 h69 h79 h84 h96 h104 h108 h112 h118 h120 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u48 48),Z4968,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 Z1545 126),Z6646,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),Z7605,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u84 Z1008 84),(R Z5341 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1817,(R Z6843 u104 104),Z1817,Z1817⟩,⟨(R u84 Z2707 84),Z7815,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z461,Z4275,Z461,Z461⟩,⟨(R u7 Z1149 7),Z5577,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨Z580,(R Z4738 u96 96),Z580,Z580⟩,⟨Z1355,Z5990,Z1355,Z1355⟩,⟨Z2241,Z7266,Z2241,Z2241⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1615 64),Z6725,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2584 u58 58),(R Z7668 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5385,Z1032,Z1032⟩,⟨(R u36 Z1834 36),Z6868,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z486,Z4382,Z486,Z486⟩,⟨(R u120 Z1212 120),(R Z5617 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2091 57),Z7013,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z631,Z4793,Z631,Z631⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),Z7346,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z5216,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),(R Z6760 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7737 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4014,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z5435 u96 96),Z1077,Z1077⟩,⟨Z1900,Z6891,Z1900,Z1900⟩,(R u127 Z2862 127)⟩,⟨⟨Z529,(R Z4450 u96 96),Z529,Z529⟩,⟨(R u121 Z1271 121),Z5713,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7080,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4859,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1419 u20 20),(R Z6386 u108 108),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7428,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3776,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z5290,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1759 u100 100),(R Z6801 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2661,(R Z7777 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1119,Z5504,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z6909,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z555,Z4583,Z555,Z555⟩,⟨Z1322,Z5784,Z1322,Z1322⟩,⟨Z2198,Z7202,Z2198,Z2198⟩,Z3326⟩,⟨⟨Z703,Z4928,Z703,Z703⟩,⟨Z1474,Z6538,Z1474,Z1474⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7508 u108 108),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z799 112),(R Z4982 u96 96),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1554,(R Z6690 u108 108),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z7613 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,⟨(R u84 Z1012 84),(R Z5346 u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1822 36),(R Z6852 u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7827 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z470,Z4291,Z470,Z470⟩,⟨(R u71 Z1165 71),(R Z5599 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6986,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z593,Z4768,Z593,Z593⟩,⟨Z1362,(R Z6010 u104 104),Z1362,Z1362⟩,⟨(R u36 Z2250 36),(R Z7273 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z871,Z5045,Z871,Z871⟩,⟨(R u64 Z1626 64),Z6732,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2596,Z7698,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z3915,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,Z5404,Z1051,Z1051⟩,⟨(R u36 Z1838 36),(R Z6875 u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z490,Z4391,Z490,Z490⟩,⟨(R u120 Z1224 120),(R Z5623 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2112 121),Z7020,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3089 64)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4811,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1394,(R Z6154 u108 108),Z1394,Z1394⟩,⟨Z2332,(R Z7358 u108 108),Z2332,Z2332⟩,Z3449⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R u84 Z905 84),(R Z5236 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1715 36),Z6773,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2642,(R Z7744 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5441 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1911,Z6895,Z1911,Z1911⟩,(R u120 Z2911 120)⟩,⟨⟨Z543,(R Z4462 u96 96),Z543,Z543⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7147 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u127 Z3257 127)⟩,⟨⟨Z681,Z4870,Z681,Z681⟩,⟨(R u84 Z1429 84),(R Z6430 u104 104),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),Z7447,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5308,Z969,Z969⟩,⟨Z1763,(R Z6813 u104 104),Z1763,Z1763⟩,⟨Z2665,(R Z7798 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),(R Z4202 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u118 118),(R Z5513 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6920,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z2953 121)⟩,⟨⟨Z561,Z4615,Z561,Z561⟩,⟨Z1336,Z5812,Z1336,Z1336⟩,⟨Z2212,Z7206,Z2212,Z2212⟩,Z3341⟩,⟨⟨(R u7 Z714 7),Z4937,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,Z6562,Z1484,Z1484⟩,⟨(R u112 Z2484 112),Z7532,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4987 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),Z6713,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2550 121),Z7636,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3841,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1016 84),Z5367,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1826 36),(R Z6859 u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2745 u61 61),(R (R Z7845 u104 104) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z478,(R Z4318 u96 96),Z478,Z478⟩,⟨(R u71 Z1172 71),(R Z5604 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6995,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z597 u108 108),Z4782,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1370,Z6030,Z1370,Z1370⟩,⟨(R u36 Z2257 36),(R Z7279 u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5193,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1680,Z6741,Z1680,Z1680⟩,⟨(R Z2611 u118 118),(R Z7707 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,⟨Z1062,Z5413,Z1062,Z1062⟩,⟨Z1879,(R Z6880 u108 108),Z1879,Z1879⟩,(R u120 Z2852 120)⟩,⟨⟨Z500,(R Z4430 u96 96),Z500,Z500⟩,⟨(R u57 Z1242 57),(R Z5630 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z7045,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨Z652,(R Z4828 u96 96),Z652,Z652⟩,⟨Z1400,Z6306,Z1400,Z1400⟩,⟨(R Z2344 u125 125),Z7377,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z5241 u96 96),Z915,Z915⟩,⟨Z1729,Z6786,Z1729,Z1729⟩,⟨Z2651,(R Z7754 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),(R Z4071 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,Z5469,Z1103,Z1103⟩,⟨(R Z1921 u69 69),Z6899,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨Z547,Z4554,Z547,Z547⟩,⟨Z1302,Z5748,Z1302,Z1302⟩,⟨(R Z2185 u108 108),(R Z7154 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z690,Z4892,Z690,Z690⟩,⟨(R u84 Z1440 84),Z6454,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7463 u104 104),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3506⟩⟩,⟨⟨⟨Z247,Z3791,Z247,Z247⟩,⟨(R u84 Z1000 84),Z5318,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1773 36),(R Z6824 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2674 36),Z7802,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R u7 Z1135 7),(R Z5519 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6927 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨Z569,Z4687,Z569,Z569⟩,⟨Z1340,Z5855,Z1340,Z1340⟩,⟨Z2232,Z7227,Z2232,Z2232⟩,Z3355⟩,⟨⟨(R u7 Z722 7),Z4946,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1496 u125 125),Z6602,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u108 108) 112) u128 128),(R Z7542 u108 108),(R (R u112 (R (R Z2505 u104 104) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u108 108) 112) u128 128)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1611,Z6719,Z1611,Z1611⟩,⟨Z2563,(R Z7656 u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1020 84),Z5374,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z1830 36),(R Z6864 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2764⟩,⟨⟨Z482,Z4347,Z482,Z482⟩,⟨(R Z1203 u20 20),(R Z5611 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7003,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z609,Z4788,Z609,Z609⟩,⟨Z1385,(R Z6082 u104 104),Z1385,Z1385⟩,⟨Z2310,Z7299,Z2310,Z2310⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5204,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z6754,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z7713 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),(R Z3998 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u69 69),Z5429,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1895,Z6887,Z1895,Z1895⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z517,(R Z4439 u96 96),Z517,Z517⟩,⟨(R u57 Z1254 57),(R Z5643 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z663,(R Z4833 u96 96),Z663,Z663⟩,⟨Z1407,Z6362,Z1407,Z1407⟩,⟨(R u126 Z2380 126),(R Z7383 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z5266,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,Z6794,Z1755,Z1755⟩,⟨Z2657,(R Z7765 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z392 1),Z4087,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,Z5486,Z1108,Z1108⟩,⟨Z1925,Z6903,Z1925,Z1925⟩,(R u57 Z2941 57)⟩,⟨⟨Z551,Z4567,Z551,Z551⟩,⟨(R (R Z1313 u30 30) u58 58),Z5775,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,(R Z7184 u108 108),Z2189,Z2189⟩,Z3318⟩,⟨⟨Z699,Z4922,Z699,Z699⟩,⟨Z1464,Z6498,Z1464,Z1464⟩,⟨(R u112 Z2429 112),(R Z7484 u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3524⟩⟩,⟨⟨⟨Z270,Z3806,Z270,Z270⟩,⟨(R u84 Z1004 84),Z5325,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1813 u100 100),(R Z6834 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2697 120),(R Z7809 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z452,Z4259,Z452,Z452⟩,⟨(R u7 Z1143 7),Z5555,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z6942 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z574,Z4715,Z574,Z574⟩,⟨Z1346,Z5958,Z1346,Z1346⟩,⟨(R Z2237 u108 108),Z7251,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3375⟩,⟨⟨Z761,Z4956,Z761,Z761⟩,⟨(R u126 Z1533 126),Z6622,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),(R (R Z7557 u104 104) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u48 48),Z4977,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u126 Z1546 126),Z6650,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z7607 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u84 Z1009 84),(R Z5342 u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1819 36),(R Z6844 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7819 u108 108),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z462,Z4278,Z462,Z462⟩,⟨(R u71 Z1158 71),Z5579,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z6978 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z583,Z4741,Z583,Z583⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨(R u36 Z2244 36),(R Z7267 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1616 64),(R Z6726 u104 104),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7683 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z5388,Z1044,Z1044⟩,⟨(R u36 Z1835 36),(R Z6869 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2825⟩,⟨⟨Z487,Z4383,Z487,Z487⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5619 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),Z7014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3071⟩,⟨⟨Z632,Z4794,Z632,Z632⟩,⟨Z1391,Z6130,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z7347,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z5220,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z6762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z7741,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z4027,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5437 u96 96),Z1079,Z1079⟩,⟨Z1902,Z6892,Z1902,Z1902⟩,(R u127 Z2865 127)⟩,⟨⟨Z535,(R Z4451 u96 96),Z535,Z535⟩,⟨(R u121 Z1274 121),Z5715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7133 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4860,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z6394,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7437,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3778,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),Z5298,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u100 100),(R Z6802 u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2662,(R Z7778 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u118 118),(R Z5510 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z6910,Z1957,Z1957⟩,(R u121 Z2949 121)⟩,⟨⟨Z556,Z4590,Z556,Z556⟩,⟨Z1326,Z5794,Z1326,Z1326⟩,⟨Z2207,Z7203,Z2207,Z2207⟩,Z3327⟩,⟨⟨Z704,Z4932,Z704,Z704⟩,⟨Z1475,Z6542,Z1475,Z1475⟩,⟨(R u127 Z2439 127),(R Z7518 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z802 112),(R Z4983 u96 96),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R Z1577 u63 63),(R Z6694 u108 108),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2544 121),(R Z7614 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z3837,Z292,Z292⟩,⟨(R u84 Z1013 84),(R Z5347 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1823 36),Z6856,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7828 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨(R u71 Z1167 71),(R Z5600 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6988 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z594 u108 108),(R Z4771 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1364,(R Z6014 u108 108),Z1364,Z1364⟩,⟨(R u36 Z2251 36),(R Z7274 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,Z5047,Z873,Z873⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨Z2602,(R Z7701 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z329 71),Z3955,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1053,Z5406,Z1053,Z1053⟩,⟨(R u36 Z1839 36),(R Z6876 u104 104),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R Z2848 u56 56)⟩,⟨⟨Z491,Z4414,Z491,Z491⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5626 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2115 121),(R (R Z7027 u104 104) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3090 64)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4813 u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1395,Z6178,Z1395,Z1395⟩,⟨Z2334,Z7363,Z2334,Z2334⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u84 Z906 84),(R Z5237 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1723 36),(R Z6774 u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2645,(R Z7749 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),Z4059,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5458,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,(R Z6896 u104 104),Z1914,Z1914⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R Z544 u79 79),Z4545,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z7148 u108 108),Z2171,Z2171⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z686,Z4874,Z686,Z686⟩,⟨Z1430,(R Z6434 u108 108),Z1430,Z1430⟩,⟨Z2401,Z7454,Z2401,Z2401⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R Z5314 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1764 u100 100),(R Z6814 u108 108),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2666,(R Z7799 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),(R Z4203 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u118 118),(R Z5515 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6924,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨Z562,Z4631,Z562,Z562⟩,⟨Z1337,Z5826,Z1337,Z1337⟩,⟨Z2213,Z7208,Z2213,Z2213⟩,Z3351⟩,⟨⟨(R u7 Z716 7),(R Z4939 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,Z6570,Z1485,Z1485⟩,⟨(R (R u112 (R (R Z2501 u104 104) u108 108) 112) u128 128),(R Z7535 u108 108),(R (R u112 (R (R Z2501 u104 104) u108 108) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u108 108) 112) u128 128)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4989 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),Z6715,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2551 121),(R Z7639 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1017 84),Z5369,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1827 36),Z6860,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2757⟩,⟨⟨Z479,(R Z4319 u96 96),Z479,Z479⟩,⟨(R u71 Z1174 71),(R Z5606 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6996 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z598 u108 108),Z4784,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1372,Z6054,Z1372,Z1372⟩,⟨Z2258,Z7282,Z2258,Z2258⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5195 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),(R Z6743 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u118 118),(R Z7708 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z3990,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z5418 u96 96),Z1067,Z1067⟩,⟨Z1883,Z6884,Z1883,Z1883⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z503,(R Z4431 u96 96),Z503,Z503⟩,⟨(R u57 Z1244 57),(R Z5638 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z7046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3119 u128 128)⟩,⟨⟨Z653,(R Z4829 u96 96),Z653,Z653⟩,⟨Z1401,Z6314,Z1401,Z1401⟩,⟨(R Z2345 u125 125),(R Z7378 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5242 u96 96),Z917,Z917⟩,⟨Z1743,(R Z6788 u104 104),Z1743,Z1743⟩,⟨Z2652,(R Z7755 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R Z386 u104 104),Z4082,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1104,Z5471,Z1104,Z1104⟩,⟨(R Z1922 u69 69),Z6900,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z548,Z4555,Z548,Z548⟩,⟨(R (R Z1310 u30 30) u58 58),Z5759,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R (R Z7163 u104 104) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z692,Z4896,Z692,Z692⟩,⟨(R Z1443 u96 96),Z6462,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7469 u104 104),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3517⟩⟩,⟨⟨⟨Z267,Z3801,Z267,Z267⟩,⟨(R u84 Z1001 84),Z5319,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,(R Z6825 u108 108),Z1779,Z1779⟩,⟨(R u36 Z2680 36),(R Z7804 u108 108),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z440,Z4247,Z440,Z440⟩,⟨(R u7 Z1137 7),Z5532,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z6928 u108 108),Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨Z571,Z4695,Z571,Z571⟩,⟨Z1341,Z5858,Z1341,Z1341⟩,⟨Z2233,Z7238,Z2233,Z2233⟩,Z3357⟩,⟨⟨(R u7 Z723 7),Z4950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u125 125),Z6606,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u112 (R (R Z2506 u104 104) u108 108) 112) u128 128),Z7543,(R (R u112 (R (R Z2506 u104 104) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u108 108) 112) u128 128)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3627,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1612,Z6720,Z1612,Z1612⟩,⟨Z2576,Z7660,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1021 84),Z5376,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u36 Z1831 36),(R Z6865 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5612 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2083,Z7009,Z2083,Z2083⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z620,Z4789,Z620,Z620⟩,⟨Z1387,(R Z6086 u108 108),Z1387,Z1387⟩,⟨Z2313,Z7300,Z2313,Z2313⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7714 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),(R Z3999 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),(R Z5432 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,(R u120 Z2858 120)⟩,⟨⟨Z518,(R Z4445 u96 96),Z518,Z518⟩,⟨(R u121 Z1265 121),(R Z5645 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z7074,Z2131,Z2131⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z673 u30 30),(R Z4834 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1410,Z6370,Z1410,Z1410⟩,⟨(R u126 Z2382 126),Z7404,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z5273,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,Z6795,Z1756,Z1756⟩,⟨Z2658,Z7769,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),Z4091,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1110,Z5495,Z1110,Z1110⟩,⟨Z1928,Z6905,Z1928,Z1928⟩,(R u57 Z2945 57)⟩,⟨⟨Z552,Z4571,Z552,Z552⟩,⟨(R (R Z1314 u30 30) u58 58),Z5777,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z7194,Z2194,Z2194⟩,Z3319⟩,⟨⟨Z700,(R Z4924 u96 96),Z700,Z700⟩,⟨(R (R Z1469 u30 30) u61 61),Z6502,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7491,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3527⟩⟩,⟨⟨⟨Z272,Z3808,Z272,Z272⟩,⟨(R u84 Z1005 84),(R Z5327 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1814 u100 100),(R Z6835 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z7810 u104 104),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z453,(R Z4262 u96 96),Z453,Z453⟩,⟨(R u7 Z1145 7),Z5557,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z6949,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z575,Z4734,Z575,Z575⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨(R Z2238 u108 108),(R Z7253 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨Z770,Z4962,Z770,Z770⟩,⟨(R u126 Z1535 126),Z6626,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2515 57),(R Z7562 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,(R Z4980 u96 96),Z795,Z795⟩,⟨(R Z1547 u96 96),(R (R Z6674 u104 104) u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2538 121),(R Z7608 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R u84 Z1010 84),(R Z5343 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1820 36),Z6848,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2719,(R (R Z7823 u104 104) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z464,Z4279,Z464,Z464⟩,⟨(R u71 Z1161 71),Z5582,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z584,Z4745,Z584,Z584⟩,⟨Z1359,Z6002,Z1359,Z1359⟩,⟨Z2245,(R Z7268 u108 108),Z2245,Z2245⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,Z5034,Z859,Z859⟩,⟨Z1623,(R Z6727 u108 108),Z1623,Z1623⟩,⟨(R (R Z2586 u54 54) u58 58),Z7691,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,Z5395,Z1046,Z1046⟩,⟨(R u36 Z1836 36),(R Z6870 u108 108),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2837⟩,⟨⟨Z488,Z4386,Z488,Z488⟩,⟨(R u84 Z1220 84),(R Z5620 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),(R Z7017 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 Z3078 64)⟩,⟨⟨Z635,Z4797,Z635,Z635⟩,⟨Z1392,Z6134,Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z7354,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z5222 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1706,Z6764,Z1706,Z1706⟩,⟨Z2635,Z7742,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5438 u96 96),Z1082,Z1082⟩,⟨Z1903,Z6893,Z1903,Z1903⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z540 u79 79),(R Z4454 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1276 121),Z5723,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z7134,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u127 Z3255 127)⟩,⟨⟨Z679,Z4862,Z679,Z679⟩,⟨Z1423,Z6418,Z1423,Z1423⟩,⟨(R u126 Z2391 126),Z7438,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3780,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),Z5301,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),Z6810,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2663,(R (R Z7787 u104 104) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z422 65),Z4191,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R Z5511 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1959,Z6911,Z1959,Z1959⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨Z1328,Z5805,Z1328,Z1328⟩,⟨Z2208,Z7204,Z2208,Z2208⟩,Z3337⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,(R Z6550 u104 104),Z1476,Z1476⟩,⟨(R u127 Z2441 127),Z7522,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z4985 u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1578 u63 63),(R Z6698 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2547 121),(R (R Z7623 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z3839,Z293,Z293⟩,⟨(R u84 Z1014 84),(R Z5348 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u36 Z1824 36),Z6857,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7843 u104 104) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z473,Z4307,Z473,Z473⟩,⟨(R u71 Z1169 71),(R Z5602 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z6993,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z595 u108 108),Z4774,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1365,Z6022,Z1365,Z1365⟩,⟨Z2252,Z7276,Z2252,Z2252⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5049,Z882,Z882⟩,⟨(R u1 Z1666 1),Z6738,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u118 118),Z7705,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z3974,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z5408,Z1056,Z1056⟩,⟨(R u36 Z1842 36),(R Z6878 u108 108),(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z492,Z4415,Z492,Z492⟩,⟨Z1235,(R Z5627 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z7032 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3091⟩,⟨⟨(R Z650 u69 69),Z4824,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1397,Z6202,Z1397,Z1397⟩,⟨Z2336,(R Z7366 u108 108),Z2336,Z2336⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z5238 u96 96),Z907,Z907⟩,⟨(R u36 Z1724 36),(R Z6775 u108 108),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2647,(R Z7750 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5460,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1919 u69 69),(R Z6897 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R Z545 u79 79),Z4546,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1282,Z5743,Z1282,Z1282⟩,⟨Z2180,Z7152,Z2180,Z2180⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z687,Z4879,Z687,Z687⟩,⟨(R u84 Z1434 84),Z6442,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2412,Z7461,Z2412,Z2412⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z5316,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,⟨Z2668,Z7800,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R Z5516 u96 96),Z1129,Z1129⟩,⟨(R (R Z1974 u104 104) u118 118),Z6925,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨Z563,Z4642,Z563,Z563⟩,⟨Z1338,Z5830,Z1338,Z1338⟩,⟨Z2214,Z7215,Z2214,Z2214⟩,Z3352⟩,⟨⟨(R u7 Z719 7),Z4942,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R Z6586 u108 108),Z1487,Z1487⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z7539,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5008,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),Z6716,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2556,Z7646,Z2556,Z2556⟩⟩,⟨⟨(R Z297 u69 69),Z3858,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1018 84),Z5371,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z1828 36),Z6861,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2758⟩,⟨⟨Z480,Z4331,Z480,Z480⟩,⟨(R u71 Z1175 71),(R Z5608 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u104 104),(R Z6997 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z599,Z4785,Z599,Z599⟩,⟨Z1374,Z6070,Z1374,Z1374⟩,⟨(R u36 Z2262 36),(R (R Z7283 u104 104) u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z5198,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),(R Z6744 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7709,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3991,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u69 69),Z5420,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1885,Z6885,Z1885,Z1885⟩,(R u120 Z2854 120)⟩,⟨⟨Z514,(R Z4434 u96 96),Z514,Z514⟩,⟨(R u57 Z1245 57),(R Z5639 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R Z7049 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z654,(R Z4830 u96 96),Z654,Z654⟩,⟨Z1404,Z6318,Z1404,Z1404⟩,⟨(R Z2346 u125 125),(R Z7379 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,(R Z5243 u96 96),Z932,Z932⟩,⟨Z1744,(R Z6789 u108 108),Z1744,Z1744⟩,⟨Z2655,(R (R Z7759 u104 104) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z387,Z4083,Z387,Z387⟩,⟨Z1105,Z5476,Z1105,Z1105⟩,⟨(R Z1923 u69 69),Z6901,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2939 57)⟩,⟨⟨Z549,Z4558,Z549,Z549⟩,⟨(R (R Z1311 u30 30) u58 58),Z5766,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,(R Z7168 u108 108),Z2187,Z2187⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z693,Z4899,Z693,Z693⟩,⟨Z1447,Z6466,Z1447,Z1447⟩,⟨(R Z2427 u63 63),(R Z7470 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3519⟩⟩,⟨⟨⟨Z268,Z3803,Z268,Z268⟩,⟨(R u84 Z1002 84),Z5321,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,Z6831,Z1782,Z1782⟩,⟨(R u120 Z2693 120),Z7805,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z441,Z4254,Z441,Z441⟩,⟨(R u7 Z1139 7),Z5540,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6938,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z572,Z4703,Z572,Z572⟩,⟨Z1343,Z5864,Z1343,Z1343⟩,⟨Z2235,Z7241,Z2235,Z2235⟩,Z3372⟩,⟨⟨(R u7 Z725 7),(R Z4953 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1498 u125 125),(R Z6610 u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2507,(R Z7547 u104 104),Z2507,Z2507⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1613 64),Z6723,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7662 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1022 84),Z5380,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z1832 36),Z6866,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z484,(R Z4370 u96 96),Z484,Z484⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5613 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R Z7011 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z621,Z4790,Z621,Z621⟩,⟨Z1388,Z6094,Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z7313,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R Z5209 u96 96),Z895,Z895⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R (R Z7723 u104 104) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u69 69),(R Z5433 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1898,Z6889,Z1898,Z1898⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨Z519,(R Z4446 u96 96),Z519,Z519⟩,⟨(R u121 Z1268 121),(R Z5648 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4836 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1413,Z6374,Z1413,Z1413⟩,⟨(R u126 Z2384 126),Z7416,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R Z942 u20 20),Z5275,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,Z6798,Z1757,Z1757⟩,⟨Z2659,(R Z7771 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z410,Z4099,Z410,Z410⟩,⟨Z1114,Z5497,Z1114,Z1114⟩,⟨Z1931,Z6906,Z1931,Z1931⟩,(R u57 Z2946 57)⟩,⟨⟨Z553,Z4575,Z553,Z553⟩,⟨Z1317,Z5779,Z1317,Z1317⟩,⟨Z2195,Z7195,Z2195,Z2195⟩,Z3321⟩,⟨⟨Z701,Z4926,Z701,Z701⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6518 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2432 112),Z7492,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3530⟩⟩,⟨⟨⟨Z285,Z3809,Z285,Z285⟩,⟨(R u84 Z1006 84),Z5331,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1815 u100 100),Z6840,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2703 120),(R Z7812 u108 108),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z456,(R Z4263 u96 96),Z456,Z456⟩,⟨(R u7 Z1146 7),Z5564,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6953,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z577,Z4735,Z577,Z577⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨(R Z2239 u108 108),(R Z7261 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3382⟩,⟨⟨(R Z780 u48 48),Z4964,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 Z1536 126),(R Z6634 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),(R Z7593 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z797 112),(R Z4981 u96 96),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1553,(R Z6682 u104 104),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7609,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨(R u84 Z1011 84),(R Z5344 u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1821 36),Z6849,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2735,(R Z7825 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z469,Z4283,Z469,Z469⟩,⟨(R u71 Z1163 71),(R Z5598 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6985,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z586,Z4749,Z586,Z586⟩,⟨Z1361,Z6006,Z1361,Z1361⟩,⟨Z2246,Z7272,Z2246,Z2246⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5043,Z864,Z864⟩,⟨(R u64 Z1624 64),Z6731,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2589,(R Z7693 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5403,Z1049,Z1049⟩,⟨(R u36 Z1837 36),(R (R Z6874 u104 104) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2838⟩,⟨⟨Z489,Z4387,Z489,Z489⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5621 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2099 57),(R Z7018 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u64 Z3088 64)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4800 u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1393,Z6138,Z1393,Z1393⟩,⟨Z2325,Z7355,Z2325,Z2325⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z5233,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1712,Z6772,Z1712,Z1712⟩,⟨Z2637,(R Z7743 u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z361 71),Z4042,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R Z5439 u96 96),Z1088,Z1088⟩,⟨Z1905,Z6894,Z1905,Z1905⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z541 u79 79),(R Z4455 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1277 121),Z5730,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7145,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u127 Z3256 127)⟩,⟨⟨Z680,Z4866,Z680,Z680⟩,⟨(R u84 Z1428 84),Z6422,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2393 126),Z7446,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z952 84),Z5305,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u100 100),Z6811,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2664,Z7797,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z424 65),Z4195,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u118 118),(R Z5512 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1968,(R Z6912 u104 104),Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨Z1331,Z5809,Z1331,Z1331⟩,⟨Z2210,Z7205,Z2210,Z2210⟩,Z3339⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,(R Z6554 u108 108),Z1481,Z1481⟩,⟨(R u127 Z2444 127),(R Z7527 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z4986 u96 96),Z811,Z811⟩,⟨(R Z1579 u63 63),Z6710,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),(R Z7628 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3840,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1015 84),(R Z5350 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z1825 36),(R Z6858 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7844 u104 104) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z476,(R Z4317 u96 96),Z476,Z476⟩,⟨(R u71 Z1171 71),(R Z5603 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z6994,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z596 u108 108),Z4776,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1366,Z6026,Z1366,Z1366⟩,⟨(R u36 Z2256 36),(R Z7278 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,Z5052,Z884,Z884⟩,⟨(R u1 Z1672 1),Z6740,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u118 118),Z7706,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3975,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1058,Z5410,Z1058,Z1058⟩,⟨Z1871,(R Z6879 u108 108),Z1871,Z1871⟩,(R Z2851 u63 63)⟩,⟨⟨Z497,(R Z4426 u96 96),Z497,Z497⟩,⟨(R u57 Z1239 57),(R Z5628 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7043,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3095 u58 58)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4827 u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1398,(R Z6218 u108 108),Z1398,Z1398⟩,⟨(R Z2342 u125 125),Z7370,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z5239 u96 96),Z910,Z910⟩,⟨(R u36 Z1726 36),Z6785,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2649,Z7752,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),Z4067,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5462,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1920 u69 69),Z6898,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z546,Z4547,Z546,Z546⟩,⟨Z1288,Z5745,Z1288,Z1288⟩,⟨(R Z2183 u108 108),(R Z7153 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z689,Z4881,Z689,Z689⟩,⟨(R u84 Z1435 84),Z6446,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2423 u48 48),Z7462,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),Z5317,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1767 36),Z6822,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u36 Z2669 36),Z7801,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u65 Z431 65),Z4235,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5517 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u118 118),Z6926,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨Z566,Z4643,Z566,Z566⟩,⟨Z1339,Z5833,Z1339,Z1339⟩,⟨Z2226,Z7220,Z2226,Z2226⟩,Z3353⟩,⟨⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1495 u125 125),Z6594,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z7541 u104 104),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5010,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6717,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2560,(R Z7648 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1019 84),Z5373,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u36 Z1829 36),Z6863,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2761⟩,⟨⟨Z481,Z4339,Z481,Z481⟩,⟨Z1182,(R Z5609 u96 96),Z1182,Z1182⟩,⟨(R u36 Z2043 36),Z7002,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z605,(R Z4786 u96 96),Z605,Z605⟩,⟨Z1384,Z6074,Z1384,Z1384⟩,⟨Z2295,(R Z7288 u108 108),Z2295,Z2295⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z5199,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z6746,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z7712,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3995,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),Z5426,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1894,Z6886,Z1894,Z1894⟩,(R u120 Z2855 120)⟩,⟨⟨Z515,(R Z4438 u96 96),Z515,Z515⟩,⟨(R u57 Z1248 57),(R Z5641 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z7051,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3121 u108 108)⟩,⟨⟨Z657,(R Z4832 u96 96),Z657,Z657⟩,⟨Z1406,Z6350,Z1406,Z1406⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7381,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5245 u96 96),Z935,Z935⟩,⟨Z1746,Z6791,Z1746,Z1746⟩,⟨Z2656,(R Z7764 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨Z550,Z4559,Z550,Z550⟩,⟨(R Z1312 u58 58),Z5774,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2188 u108 108),Z7181,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3317⟩,⟨⟨Z696,Z4921,Z696,Z696⟩,⟨Z1461,Z6486,Z1461,Z1461⟩,⟨(R u112 Z2428 112),Z7472,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩⟩,⟨⟨⟨Z269,Z3805,Z269,Z269⟩,⟨(R u84 Z1003 84),Z5322,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1791,Z6832,Z1791,Z1791⟩,⟨(R u84 Z2696 84),(R (R Z7808 u104 104) u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z446,Z4255,Z446,Z446⟩,⟨(R u7 Z1141 7),Z5549,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6939,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z573,Z4714,Z573,Z573⟩,⟨Z1344,Z5954,Z1344,Z1344⟩,⟨(R Z2236 u108 108),Z7250,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3373⟩,⟨⟨Z758,Z4955,Z758,Z758⟩,⟨(R Z1499 u125 125),(R Z6614 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7548 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z6724,Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z7667,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3864,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z5384,Z1023,Z1023⟩,⟨(R u36 Z1833 36),Z6867,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z485,(R Z4371 u96 96),Z485,Z485⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5615 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),(R Z7012 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z625,Z4791,Z625,Z625⟩,⟨Z1389,Z6110,Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z7325,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z5213,Z899,Z899⟩,⟨(R u65 Z1701 65),(R Z6759 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R Z7728 u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5434 u96 96),Z1076,Z1076⟩,⟨Z1899,Z6890,Z1899,Z1899⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨Z522,(R Z4447 u96 96),Z522,Z522⟩,⟨(R u121 Z1270 121),Z5712,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z7078 u108 108),Z2151,Z2151⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4857,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1415 u20 20),(R Z6382 u104 104),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7427,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3473⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3775,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z943,Z5283,Z943,Z943⟩,⟨Z1758,Z6799,Z1758,Z1758⟩,⟨Z2660,(R Z7772 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z415 65),Z4113,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1116,Z5501,Z1116,Z1116⟩,⟨Z1937,Z6907,Z1937,Z1937⟩,(R u57 Z2947 57)⟩,⟨⟨Z554,Z4582,Z554,Z554⟩,⟨Z1320,Z5781,Z1320,Z1320⟩,⟨Z2196,Z7200,Z2196,Z2196⟩,Z3323⟩,⟨⟨Z702,Z4927,Z702,Z702⟩,⟨(R (R Z1472 u30 30) u61 61),Z6534,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7505,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3531⟩⟩,⟨⟨⟨Z286,Z3823,Z286,Z286⟩,⟨(R u84 Z1007 84),Z5338,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u100 100),Z6841,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7813 u108 108),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z459,Z4271,Z459,Z459⟩,⟨(R u7 Z1148 7),Z5575,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z6955 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z578,Z4736,Z578,Z578⟩,⟨Z1352,Z5982,Z1352,Z1352⟩,⟨(R Z2240 u108 108),Z7265,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3384⟩,⟨⟨(R Z781 u48 48),(R Z4966 u96 96),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R u126 Z1544 126),(R Z6638 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),(R Z7601 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30239 ok30239)
