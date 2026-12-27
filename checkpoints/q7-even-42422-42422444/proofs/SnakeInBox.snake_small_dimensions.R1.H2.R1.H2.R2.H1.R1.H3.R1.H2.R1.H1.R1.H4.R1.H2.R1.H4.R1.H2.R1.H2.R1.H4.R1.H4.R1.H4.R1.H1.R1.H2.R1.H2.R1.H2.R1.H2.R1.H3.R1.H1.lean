import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328492572) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 1376342) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (lf 1007715)) (node (node (lf 756688309476966532) (lf 15033171975) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95668988559498) (lf 1117004865827602476) (lf 95668988559498) (lf 95668988559498)) (node (lf 66526426882073) (lf 675621314274443284) (lf 66526426882073) (lf 66526426882073)) (lf 3260681)) (node (node (lf 14027071633) (lf 1080956279747117080) (lf 14027071633) (lf 14027071633)) (node (lf 3691405335) (lf 1144042956669141050) (lf 3691405335) (lf 3691405335)) (node (lf 1925347) (lf 7969732114849716273178) (lf 1925347) (lf 1925347)) (lf 3473723)) (node (node (lf 5972959257) (lf 123156577386524) (lf 5972959257) (lf 5972959257)) (node (lf 125907840311491) (lf 1080987063388209238) (lf 125907840311491) (lf 125907840311491)) (node (lf 129207851638955) (lf 7969903263730184568880) (lf 129207851638955) (lf 129207851638955)) (lf 3391851))) (node (node (node (lf 1204359) (lf 128654135877738) (lf 1204359) (lf 1204359)) (node (lf 6778363941) (lf 1053958872312397908) (lf 6778363941) (lf 6778363941)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (lf 8121147447)) (node (node (lf 81000833945388945089052676) (lf 1080976068271767559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1144037459110920236) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 7674584206371291693076) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 14161240211) (lf 8264961083723387158552) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 139652204838996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 128108474179749) (lf 7453232291282698944544) (lf 128108474179749) (lf 128108474179749)) (lf 3260743)) (node (node (lf 972865490711117960) (lf 12214255644) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1468220762757849094) (lf 9372026976508780085344) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1957999) (lf 3424627))) (node (node (node (lf 4630683653) (lf 131950724382764) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 1117018063188721764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698586323) (lf 675616916227932172) (lf 14698586323) (lf 14698586323)) (lf 16712122600)) (node (node (lf 1187975) (lf 1008926172627337306) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 12214517814) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701911) (lf 5903651740395191353366) (lf 69825498701911) (lf 69825498701911)) (lf 3195173)) (node (node (lf 954846693886673028) (lf 8412634115505134338072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719070832476190) (lf 131956428636256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16040648871) (lf 7969849213937586257956) (lf 16040648871) (lf 16040648871)) (lf 3424597)) (node (node (lf 1279039888305635348) (lf 1144030862041055260) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129207314800843) (lf 909820591472197674) (lf 129207314800843) (lf 129207314800843)) (lf 17114718443) (lf 3539325))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 139646432919596) (lf 128104984289445) (lf 128104984289445)) (node (lf 117112082825364) (lf 7969759128750899150860) (lf 117112082825364) (lf 117112082825364)) (lf 140204243271870)) (node (node (lf 2214731789) (lf 83565836730392) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 15033172026) (lf 16174686353) (lf 16174686353)) (node (lf 1585320401457315872) (lf 7453250300183650320406) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337)) (node (node (lf 819742003801809030) (lf 9371954879332323426328) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4765294659) (lf 8855464088253328293964) (lf 4765294659) (lf 4765294659)) (node (lf 15638241449) (lf 909818390502785062) (lf 15638241449) (lf 15638241449)) (lf 3318163)) (node (node (lf 10805829783) (lf 128654135607340) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082885) (lf 7453160220494521352200) (lf 114912724082885) (lf 114912724082885)) (lf 13577312605488510992432) (lf 10201686040)))) (node (node (node (node (lf 155659) (lf 116557561364508) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 15704850538) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 7969903241739952013320) (lf 16040730831) (lf 16040730831)) (lf 679987)) (node (node (lf 221195) (lf 15301959780) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1117009263874179116) (lf 26941055131685) (lf 26941055131685)) (node (lf 12691900407449987498008) (lf 7453178241490100633620) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260685)) (node (node (lf 1543675923) (lf 10200907800) (lf 1543675923) (lf 1543675923)) (node (lf 7986405399) (lf 119860458373196) (lf 7986405399) (lf 7986405399)) (node (lf 15772442787) (lf 747682206847385626) (lf 15772442787) (lf 15772442787)) (lf 3211583)) (node (node (lf 119307280507029) (lf 136350717116444) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840311429) (lf 1117021358502264918) (lf 125907840311429) (lf 125907840311429)) (node (lf 129207784521898) (lf 7969876249829001691198) (lf 129207784521898) (lf 129207784521898)) (lf 3162479))) (node (node (node (lf 1597579) (lf 136350717239416) (lf 1597579) (lf 1597579)) (node (lf 125905424130181) (lf 125355600674902) (lf 125905424130181) (lf 125905424130181)) (node (lf 123709085556881) (lf 7969660049559096819724) (lf 123709085556881) (lf 123709085556881)) (lf 17114800375)) (node (node (lf 918813498284261508) (lf 116557561380948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 1144039658134208556) (lf 3154468903) (lf 3154468903)) (node (lf 12765696388194831515674) (lf 8781397857995132813332) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195163)) (node (node (lf 46731190509587) (lf 10201022488) (lf 46731190509587) (lf 46731190509587)) (node (lf 991287) (lf 15704342614) (lf 991287) (lf 991287)) (node (lf 125909249589412) (lf 7453367399271520305184) (lf 125909249589412) (lf 125909249589412)) (lf 3244363)) (node (node (lf 50031738740763) (lf 139646432919580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 9150666049822886068324) (lf 1663051) (lf 1663051)) (lf 69826438324303) (lf 3408249))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 1144046258022760560) (lf 11745435815) (lf 11745435815)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (lf 1040507)) (node (node (lf 1302667) (lf 1144034161448697946) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 69825364451415) (lf 6272613643467817746454) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 47832447000599) (lf 9150539907251877609496) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 131956697071716) (lf 12819292319) (lf 12819292319)) (node (lf 1071984269831225510) (lf 936838888755429412) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3359063)) (node (node (lf 1302559) (lf 1117021358502264860) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456714) (lf 6493884492663606050824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17114718415) (lf 3441023))) (node (node (node (lf 1122313) (lf 116557561364538) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957412) (lf 15033172012) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232775720983) (lf 7674755338759085572108) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 5435957257) (lf 1143997876691763224) (lf 5435957257) (lf 5435957257)) (node (lf 483379) (lf 16643981370) (lf 483379) (lf 483379)) (node (lf 15101264032) (lf 7453340372176197894166) (lf 15101264032) (lf 15101264032)) (lf 3375413)) (node (node (lf 13745439023113) (lf 9150638986443679940632) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 9150666036628746534988) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803301) (lf 7969786166841337839658) (lf 136905372803301) (lf 136905372803301)) (lf 3514795)) (node (node (lf 12819095703) (lf 100066832891958) (lf 12819095703) (lf 12819095703)) (node (lf 114362968260748) (lf 6051252706886319079432) (lf 114362968260748) (lf 114362968260748)) (lf 132507192074449) (lf 83572212547608)))) (node (node (node (node (lf 548883) (lf 128652189450268) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 112161461026892) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 5534689831825006821388) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 1269899) (lf 16107266160) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 131948912230444) (lf 59926403964965) (lf 59926403964965)) (node (lf 136904298930329) (lf 7453205263087864905748) (lf 136904298930329) (lf 136904298930329)) (lf 3244303)) (node (node (lf 10134659219) (lf 981868287690637336) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 136353133035596) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930430971973) (lf 7453277323980437848090) (lf 59930430971973) (lf 59930430971973)) (lf 3326271)) (node (node (lf 88520954912905) (lf 360476) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026932878448541828) (lf 8855446081551400173658) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742797) (lf 7969930296323065118788) (lf 7315742797) (lf 7315742797)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 100064886702124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 139649252048982) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1008921229322190992) (lf 5682272791614206427148) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783927)) (node (node (lf 253969) (lf 119855827861590) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1117024657037197356) (lf 7449468967) (lf 7449468967)) (node (lf 14698496154) (lf 7453277320681902964756) (lf 14698496154) (lf 14698496154)) (lf 3391773)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040927431) (lf 936836689732173856) (lf 16040927431) (lf 16040927431)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 15033171996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99739700883462732043010058) (lf 9372063014101892137072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503584176538449985582) (lf 3187075))) (node (node (node (lf 13221601413) (lf 100064618528822) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 918834384642424876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1531272257522515988) (lf 6051252709085342334988) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 25502367852)) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 1369155862660497424) (lf 9150503894947532996662) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 105785658228184424395685918) (lf 6272631657866327261206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195179)) (node (node (lf 84023517546408279848181766) (lf 1026904284635775000) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551833759) (lf 136355146301546) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 7453250308979743342630) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 6375612447) (lf 11274764332) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 5534689829625983565832) (lf 44535388921925) (lf 44535388921925)) (lf 62129856946281) (lf 83572212072472))) (node (node (node (lf 1188963496369373188) (lf 123154631229498) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1400875) (lf 16643981356) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 5682272796012252938260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443)) (node (node (lf 9731940489) (lf 11275534360) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 1144030862041055290) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 7674755344256643710998) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 1677910025) (lf 11274649628) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 1144030862041071700) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621449384) (lf 7969903260431649685546) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3457381)) (node (node (lf 10625473221738958618640) (lf 1376314) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (lf 132507124957392) (lf 1053925885017407512)))) (node (node (node (node (lf 1138821) (lf 1376391) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1117004869049188428) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502292496) (lf 6124985642184786214924) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 135255098540210)) (node (node (lf 24740957921293) (lf 112159514869836) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532859376786292772) (lf 1080983764853276716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354006204568) (lf 6493992585651732906004) (lf 136354006204568) (lf 136354006204568)) (lf 3195157)) (node (node (lf 10403111059) (lf 1116976278525018136) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 125358553464916) (lf 135802505322647) (lf 135802505322647)) (node (lf 13134550210374361710628) (lf 909811793433018394) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227973)) (node (node (lf 720660063086346376) (lf 123151745122332) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 47834057990211) (lf 9372026973210245202010) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584194605) (lf 972891875030270032) (lf 7584194605) (lf 7584194605)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 9328836652) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1080987067146436704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (lf 8121147497)) (node (node (lf 647199) (lf 136348502523990) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 954863182198292534) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034767) (lf 891794096388620308) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 117108257235077) (lf 128653061865496) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 16040878247) (lf 7969759141945038684196) (lf 16040878247) (lf 16040878247)) (lf 3293521)) (node (node (lf 18143888236565) (lf 16643981340) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206509478091) (lf 972858891627593748) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 73735) (lf 1026920779927552054) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 125351036928044) (lf 97318121824393) (lf 97318121824393)) (node (lf 117112149942421) (lf 7969732107153134878732) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529086)) (node (node (lf 1695919) (lf 1117024658312331376) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 13690830906) (lf 16174686383) (lf 16174686383)) (node (lf 53332690018337) (lf 7453232285785140805654) (lf 53332690018337) (lf 53332690018337)) (lf 3457325)) (node (node (lf 100615985488019) (lf 8265123213309972791320) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243169) (lf 8412670172889455689804) (lf 12819243169) (lf 12819243169)) (node (lf 197920146980969) (lf 7453340380972290916390) (lf 197920146980969) (lf 197920146980969)) (lf 3473755)) (node (node (lf 4228112407) (lf 11274993708) (lf 4228112407) (lf 4228112407)) (node (lf 12249124497688531386436) (lf 7453151213295266594824) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856716849) (lf 819738704125280280))) (node (node (node (lf 92919001391241) (lf 13691347020) (lf 92919001391241) (lf 92919001391241)) (node (lf 90067113590792198824411146) (lf 981896874993221676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426882133) (lf 6493929535256949604372) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 10805715081) (lf 981877087944785944) (lf 10805715081) (lf 10805715081)) (node (lf 303125) (lf 1144037459110920250) (lf 303125) (lf 303125)) (node (lf 1876195) (lf 7231844337501482516506) (lf 1876195) (lf 1876195)) (lf 3277113)) (node (node (lf 2214797333) (lf 112161460944924) (lf 2214797333) (lf 2214797333)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609002) (lf 7453340386469849055280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3228009)) (node (node (lf 15100813471) (lf 136350717116474) (lf 15100813471) (lf 15100813471)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 132506722107568) (lf 1143997877564981272))))) (node (node (node (node (node (lf 155653) (lf 100064886702108) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 14631108698) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (lf 1007699)) (node (node (lf 756688309946753158) (lf 15033491552) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053937981793255562) (lf 1144026463994478636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769429) (lf 6051225691885624573972) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 14027202705) (lf 1116985076766146584) (lf 14027202705) (lf 14027202705)) (node (lf 4228309031) (lf 1144050653250650170) (lf 4228309031) (lf 4228309031)) (node (lf 1859779) (lf 738675007592628250) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 5972893705) (lf 125355600674844) (lf 5972893705) (lf 5972893705)) (node (lf 125908377182403) (lf 1117015860944044118) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857656139978) (lf 909823888060923952) (lf 130857656139978) (lf 130857656139978)) (lf 3441003))) (node (node (node (lf 1335431) (lf 131952670539783) (lf 1335431) (lf 1335431)) (node (lf 6778298373) (lf 1117009267095699540) (lf 6778298373) (lf 6778298373)) (node (lf 132505178595533) (lf 7305577262904345001996) (lf 132505178595533) (lf 132505178595533)) (lf 8523800663)) (node (node (lf 81000834017446539126980612) (lf 1080976070084001868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1053967664244621356) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 7969732111551181389844) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 8412535036313332006936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 14630469718) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 127558718603460) (lf 7453250305681208459296) (lf 127558718603460) (lf 127558718603460)) (lf 3293511)) (node (node (lf 1269787) (lf 1053942375476805660) (lf 1269787) (lf 1269787)) (node (lf 12027664488512300269574) (lf 9372063005305799114848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 69826572574827) (lf 3506547))) (node (node (node (lf 4630814725) (lf 136348770959404) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 1144039660952993892) (lf 100616656707747) (lf 100616656707747)) (node (lf 14295916739) (lf 6051225687487578062860) (lf 14295916739) (lf 14295916739)) (lf 16712122584)) (node (node (lf 1302673) (lf 1053962168901124186) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701903) (lf 6272586621870053474326) (lf 69825498701903) (lf 69825498701903)) (lf 3162407)) (node (node (lf 116558232961156) (lf 9371864807339775852568) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070564040734) (lf 136354475212896) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16577519783) (lf 8560172045895129923620) (lf 16577519783) (lf 16577519783)) (lf 3473749)) (node (node (lf 1279039888305635340) (lf 136347495612444) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 129207314768067) (lf 5460866824533992112136) (lf 129207314768067) (lf 129207314768067)) (lf 16040943823) (lf 3359103))) (node (node (node (lf 1237127) (lf 1144014369970962486) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 13690830892) (lf 128104447385737) (lf 128104447385737)) (node (lf 118761551593620) (lf 7453277316283856453644) (lf 118761551593620) (lf 118761551593620)) (lf 17114775742)) (node (node (lf 3288473613) (lf 10200776728) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 15301640250) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1585320401054597152) (lf 765694406333644822) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260721)) (node (node (lf 819742003734659206) (lf 8855464059666025971736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 9371972922318135263308) (lf 5033730115) (lf 5033730115)) (node (lf 16712081641) (lf 936839988267057190) (lf 16712081641) (lf 16712081641)) (lf 3408225)) (node (node (lf 12819112095) (lf 131952670539820) (lf 12819112095) (lf 12819112095)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488510795824) (lf 918817896196046872)))) (node (node (node (node (lf 286731) (lf 9060401180) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 16107503728) (lf 6644129827) (lf 6644129827)) (node (lf 13893198023) (lf 909801897828368392) (lf 13893198023) (lf 13893198023)) (lf 13651140118577370775602)) (node (node (lf 352267) (lf 15704612970) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1144030862041055276) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930389) (lf 693635712783958036) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 1812111379) (lf 918817891967926296) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 7010528444612839030810) (lf 1876069) (lf 1876069)) (lf 3244351)) (node (node (lf 88520954929289) (lf 139649252048924) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377182341) (lf 1117024657037197398) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 7674755366246876266558) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3260783))) (node (node (node (lf 1335443) (lf 136350717116427) (lf 1335443) (lf 1335443)) (node (lf 92370051022980) (lf 128654135607382) (lf 92370051022980) (lf 92370051022980)) (node (lf 132505178579089) (lf 666609716973174796) (lf 132505178579089) (lf 132505178579089)) (lf 2040055)) (node (node (lf 112159850864778) (lf 981901276328181844) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228243499) (lf 1080992560946429996) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 6494019607249497178132) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 1946361877) (lf 1026904284635545624) (lf 1946361877) (lf 1946361877)) (node (lf 991257) (lf 16107044950) (lf 991257) (lf 991257)) (node (lf 127558718357668) (lf 7453376406470775062560) (lf 127558718357668) (lf 127558718357668)) (lf 3260747)) (node (node (lf 85231410240267290920763402) (lf 13690830876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 50032947060803) (lf 9372063007504822370404) (lf 50032947060803) (lf 50032947060803)) (lf 13503584177088541573198) (lf 3424633))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 13221568645) (lf 13221568645)) (node (lf 12282306727) (lf 1144050656069271672) (lf 12282306727) (lf 12282306727)) (node (lf 46734814781461) (lf 7231817308207136849932) (lf 46734814781461) (lf 46734814781461)) (lf 1007723)) (node (node (lf 1433739) (lf 1117015862219309152) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 131953610063926) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825364451407) (lf 7305631311597431685142) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 9371900836136794882072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325175) (lf 136354743648356) (lf 17114325175) (lf 17114325175)) (node (lf 1108013066850189478) (lf 972867685774458916) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3408215)) (node (node (lf 2214846491) (lf 1117024657037197340) (lf 2214846491) (lf 2214846491)) (node (lf 8634058123378647646346) (lf 7231754255613330292744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114718383) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 9060401210) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044928033423917192) (lf 15301640236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48934106488855) (lf 7969903243938975268876) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 3288604689) (lf 92369177640984) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 17046683706) (lf 3959873587) (lf 3959873587)) (node (lf 15101198496) (lf 855766398881218582) (lf 15101198496) (lf 15101198496)) (lf 3424565)) (node (node (lf 1677910037) (lf 9150666008041444212760) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 1026937269984608340) (lf 14161584323) (lf 14161584323)) (node (lf 132506789388457) (lf 7453340383171314171946) (lf 132506789388457) (lf 132506789388457)) (lf 3375461)) (node (node (lf 1318945) (lf 12215189558) (lf 1318945) (lf 1318945)) (node (lf 112713499443340) (lf 7453205256490795139080) (lf 112713499443340) (lf 112713499443340)) (lf 132507192074417) (lf 981868290979348504)))) (node (node (node (node (lf 548899) (lf 136348770959388) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1008918477992099916) (lf 15235063971) (lf 15235063971)) (node (lf 62127843434573) (lf 5682263784414951669772) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 59926403964941) (lf 136347495612460) (lf 59926403964941) (lf 59926403964941)) (node (lf 136354476007636) (lf 7969714097152671875092) (lf 136354476007636) (lf 136354476007636)) (lf 3260687)) (node (node (lf 10403094675) (lf 1026904284635430936) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 14227783764) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731139018789) (lf 7453340374375221149722) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 119307817394325) (lf 112155286667292) (lf 119307817394325) (lf 119307817394325)) (node (lf 1026937276495052932) (lf 9150593986731289870426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 972885277960503364) (lf 7315742765) (lf 7315742765)) (lf 3375473))) (node (node (node (lf 1089541) (lf 9328607276) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 1008926174573494362) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080978823360118928) (lf 5903633720499123699724) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023607)) (node (node (lf 385041) (lf 119856096297046) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 1144046255204073516) (lf 7449600047) (lf 7449600047)) (node (lf 120410617757850) (lf 7969786154746709934100) (lf 120410617757850) (lf 120410617757850)) (lf 3490077)) (node (node (lf 5704491029) (lf 10201251864) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 125358956118106) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040927399) (lf 7453232293481722200100) (lf 16040927399) (lf 16040927399)) (lf 3490125)) (node (node (lf 86871821664394) (lf 15301640220) (lf 86871821664394) (lf 86871821664394)) (node (lf 99740291233317385855918090) (lf 909801899774525448) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175194347) (lf 3219847))) (node (node (node (lf 11074183301) (lf 100064886964278) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 1008906378532012076) (lf 97318121824421) (lf 97318121824421)) (node (lf 1531270608053633044) (lf 7231844329804901122060) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2089087)) (node (node (lf 1695879) (lf 1080992562758418538) (lf 1695879) (lf 1695879)) (node (lf 1369155862660481040) (lf 8265096208204882935862) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 105785658223678075989245982) (lf 6493992586751244533782) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 1080947480969527320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019320927797406) (lf 136355548954736) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66528037642341) (lf 765703202426667046) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 2080595991) (lf 1376300) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (lf 62129856946257) (lf 92369178386456))) (node (node (node (lf 1188963496839159814) (lf 128652189450298) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 32438747504683) (lf 17046683692) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511405016791359471638) (lf 5903633724897170210836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3318163)) (node (node (lf 10805715085) (lf 918826693161484312) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 125351037157434) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 972859989193064470) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 48929945346057) (lf 100066832859164) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 9150566961834990714964) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 909820589526040618) (lf 1925227) (lf 1925227)) (lf 3506533)) (node (node (lf 87046200935750735069642768) (lf 11274993722) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436465223) (lf 7453223270889304653832) (lf 5436465223) (lf 5436465223)) (lf 132507124957360) (lf 1116976279532273688)))) (node (node (node (node (lf 1204357) (lf 1376395) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1144026466813460556) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540220432) (lf 6272559594774731063308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023543)) (node (node (lf 24740957888517) (lf 981896878281670732) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532857727317475340) (lf 1117012562409111596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 136354476007576) (lf 7010501419716539875348) (lf 136354476007576) (lf 136354476007576)) (lf 3227925)) (node (node (lf 12013723795) (lf 1143997876691894296) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 128657088397396) (lf 135801968320663) (lf 135801968320663)) (node (lf 13134568224772871192612) (lf 972862188216320026) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162439)) (node (node (lf 972865490711134356) (lf 131948911886364) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12027664488512300269574) (lf 9372063002007264231514) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7315693645) (lf 3482023))) (node (node (node (lf 4630585349) (lf 119856096297004) (lf 4630585349) (lf 4630585349)) (node (lf 1324083581831888902) (lf 1144037461929738336) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5839167571) (lf 7231799293808627335180) (lf 5839167571) (lf 5839167571)) (lf 8121147481)) (node (node (lf 647215) (lf 136348770959446) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053942375476838454) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701915) (lf 7674755343157132083220) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 83572884127876) (lf 131951596797976) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 15235342503) (lf 7453277329477995986980) (lf 15235342503) (lf 15235342503)) (lf 3342673)) (node (node (lf 18143888236557) (lf 17046683676) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410282221763) (lf 909811795379175450) (lf 120410282221763) (lf 120410282221763)) (lf 17114734831) (lf 3441021))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 128649974464556) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311307415701) (lf 7453232280287582666764) (lf 119311307415701) (lf 119311307415701)) (lf 14093884496544902398014)) (node (node (lf 7600842271574581133446) (lf 1144050653854679160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879653521) (lf 14227767354) (lf 11879653521) (lf 11879653521)) (node (lf 53332689952801) (lf 747680007824130070) (lf 53332689952801) (lf 53332689952801)) (lf 3522861)) (node (node (lf 6715326495144419672198) (lf 8412697165899917639704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450145) (lf 9150539935839179931724) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098148) (lf 855775194974240806) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3490139)) (node (node (lf 6375596055) (lf 119858042454060) (lf 6375596055) (lf 6375596055)) (node (lf 12249124497688531386380) (lf 7969660047360073564168) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129722695761) (lf 819738704393715736))) (node (node (node (lf 6198790635083801870468) (lf 1106006) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90068884478223274941366282) (lf 1026932871938015276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106603545) (lf 7010438369321756573716) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 11879456905) (lf 1008898685709058072) (lf 11879456905) (lf 11879456905)) (node (lf 169328146415636) (lf 1080989262411497530) (lf 169328146415636) (lf 169328146415636)) (node (lf 15772459235) (lf 7453205266386399789082) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 1677893641) (lf 116559507521564) (lf 1677893641) (lf 1677893641)) (node (lf 11953940561512599404548) (lf 9150639019429028773972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288167125515646877738) (lf 7453367408067613327408) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309929)) (node (node (lf 10805780625) (lf 139649252048954) (lf 10805780625) (lf 10805780625)) (node (lf 6375989323) (lf 7453250292487068925960) (lf 6375989323) (lf 6375989323)) (lf 1007735) (lf 11275427868))))) (node (node (node (node (node (lf 286725) (lf 9328607260) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 15033761888) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 891787499318853640) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 1138699) (lf 15033171979) (lf 1138699) (lf 1138699)) (node (lf 128654538793098) (lf 1026937269984591916) (lf 128654538793098) (lf 128654538793098)) (node (lf 66526426865689) (lf 6125012668180596998164) (lf 66526426865689) (lf 66526426865689)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 1144006674530418712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309015) (lf 116561923440716) (lf 4228309015) (lf 4228309015)) (node (lf 1859747) (lf 6272640667264605274138) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 88520954929301) (lf 128654135607324) (lf 88520954929301) (lf 88520954929301)) (node (lf 125908377247941) (lf 1117018059967332438) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139946) (lf 8560199074089963962416) (lf 130857656139946) (lf 130857656139946)) (lf 3457387))) (node (node (node (lf 1204363) (lf 131952670539787) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1144030864859971668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353743) (lf 7453151215494289850380) (lf 132506252353743) (lf 132506252353743)) (lf 8523800631)) (node (node (lf 112709673787525) (lf 1117004867103031372) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 1080989262411497516) (lf 4228259887) (lf 4228259887)) (node (lf 12765696389844703002698) (lf 738671709057744916) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326231)) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 15033172054) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 127558718603428) (lf 7453277327278972731424) (lf 127558718603428) (lf 127558718603428)) (lf 3342663)) (node (node (lf 32437539397651) (lf 1144014369366392860) (lf 32437539397651) (lf 32437539397651)) (node (lf 13893165251) (lf 8855491123045232099428) (lf 13893165251) (lf 13893165251)) (lf 62129856929839) (lf 3252619))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 11342766243) (lf 1117021361723605098) (lf 11342766243) (lf 11342766243)) (node (lf 14295916691) (lf 6125012663782550487052) (lf 14295916691) (lf 14295916691)) (lf 136905708339416)) (node (node (lf 1433745) (lf 1117012563684425818) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701855) (lf 7453178242589612261398) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 116558434312324) (lf 8412670144302153367576) (lf 116558434312324) (lf 116558434312324)) (node (lf 96114251522628260181950494) (lf 139653010145376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108016365787955398) (lf 8560181053094384680996) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3490133)) (node (node (lf 1279038238836817932) (lf 1117015860944044060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8043708269824413548682) (lf 6051162634893771505672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943791) (lf 3383707))) (node (node (node (lf 1368199) (lf 1144014370239397942) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 14227767340) (lf 128104984289417) (lf 128104984289417)) (node (lf 48934106587159) (lf 7969786150348663422988) (lf 48934106587159) (lf 48934106587159)) (lf 17114710206)) (node (node (lf 2214731785) (lf 1026904284635299864) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 15704342586) (lf 1466419) (lf 1466419)) (node (lf 123709622460577) (lf 7453277321781414592534) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 1253401) (lf 9150611964845915668504) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 8855491109851092566092) (lf 5033746499) (lf 5033746499)) (node (lf 16175145129) (lf 972868785286086694) (lf 16175145129) (lf 16175145129)) (lf 3440993)) (node (node (lf 10671579287) (lf 136350717116460) (lf 10671579287) (lf 10671579287)) (node (lf 114362968260804) (lf 675614717204676616) (lf 114362968260804) (lf 114362968260804)) (lf 13577312605488242360368) (lf 954846692946640920)))) (node (node (node (node (lf 548875) (lf 119856096296988) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 16644374648) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 936823495592640520) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 614411) (lf 16107044871) (lf 614411) (lf 614411)) (node (lf 59926672416811) (lf 119852807929900) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709622493337) (lf 6051252713483388846100) (lf 123709622493337) (lf 123709622493337)) (lf 3162383)) (node (node (lf 1812127763) (lf 954846689523761176) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 128656551526476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 59930430972003) (lf 7453250302382673575962) (lf 59930430972003) (lf 59930430972003)) (lf 3277119)) (node (node (lf 119307817394327) (lf 100059182366748) (lf 119307817394327) (lf 119307817394327)) (node (lf 1026937276964839618) (lf 1144046255204073558) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584194667) (lf 909831584642318398) (lf 7584194667) (lf 7584194667)) (lf 3285391))) (node (node (node (lf 1597587) (lf 136350717272184) (lf 1597587) (lf 1597587)) (node (lf 125355601207458) (lf 131952670539862) (lf 125355601207458) (lf 125355601207458)) (node (lf 132506252353681) (lf 8559955859918876213260) (lf 132506252353681) (lf 132506252353681)) (lf 16712130743)) (node (node (lf 112159649513604) (lf 1008922874092453972) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449468971) (lf 1117021358502264876) (lf 7449468971) (lf 7449468971)) (node (lf 14698561738) (lf 7453250299084138692628) (lf 14698561738) (lf 14698561738)) (lf 3277083)) (node (node (lf 46731190542357) (lf 1116976278525132824) (lf 46731190542357) (lf 46731190542357)) (node (lf 171531867439128) (lf 16643981398) (lf 171531867439128) (lf 171531867439128)) (node (lf 15638225095) (lf 7674755349754201849888) (lf 15638225095) (lf 15638225095)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 14227767324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 58829979623499) (lf 9150666053121420951658) (lf 58829979623499) (lf 58829979623499)) (lf 13503521126143666798638) (lf 3449251))) (node (node (node (lf 10000375941) (lf 918834388870463542) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 100059450884140) (lf 12282290339) (lf 12282290339)) (node (lf 48933972254741) (lf 7453178237092054122508) (lf 48933972254741) (lf 48933972254741)) (lf 1007707)) (node (node (lf 1695883) (lf 1144037459715145824) (lf 1695883) (lf 1695883)) (node (lf 1369155862660497452) (lf 136351656640566) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 105784551419033653416149022) (lf 7453205264187376533526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 981868287690981400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325167) (lf 139653278580836) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365787725990) (lf 8781623046772594769956) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3424599)) (node (node (lf 2214846487) (lf 1144050653250650140) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 7453115184498247565320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372026984762365821102) (lf 100064886702087))) (node (node (node (lf 9739988966106397196292) (lf 9328836666) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881915957384) (lf 15704342572) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 47834326425623) (lf 909804096851623948) (lf 47834326425623) (lf 47834326425623)) (lf 3252619)) (node (node (lf 5436088337) (lf 819747501359153176) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1144026463994478650) (lf 3959840803) (lf 3959840803)) (node (lf 123709555343520) (lf 7453367393773962166294) (lf 123709555343520) (lf 123709555343520)) (lf 3473717)) (node (node (lf 18143619768329) (lf 9372026936926361485336) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 1080980466318360660) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899561) (lf 7453376411968333201450) (lf 136904835899561) (lf 136904835899561)) (lf 3391845)) (node (node (lf 53328528777241) (lf 1053942379637981238) (lf 53328528777241) (lf 53328528777241)) (node (lf 114362968211596) (lf 720650713478463496) (lf 114362968211596) (lf 114362968211596)) (lf 132507191877809) (lf 1008889888743620632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1026932876501614668) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192783) (lf 5903624713299868942348) (lf 62128917192783) (lf 62128917192783)) (lf 1859763)) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 139646433148972) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159866671256) (lf 6125057704176870785044) (lf 123159866671256) (lf 123159866671256)) (lf 3293455)) (node (node (lf 12013707411) (lf 1053925882802307096) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134568226422340206660) (lf 7674755346455666966554) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3547567)) (node (node (lf 119307280490633) (lf 116553870049308) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276964839556) (lf 9150639022727563657306) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584194661) (lf 8781623064364780814404) (lf 7584194661) (lf 7584194661)) (lf 3408241))) (node (node (node (lf 872488965) (lf 1138732) (lf 872488965) (lf 872488965)) (node (lf 125355601207428) (lf 1026943871617892448) (lf 125355601207428) (lf 125355601207428)) (node (lf 1080987069898670224) (lf 6051207673089068548108) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2039929)) (node (node (lf 647185) (lf 123154631229526) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1144050653250650156) (lf 11879702699) (lf 11879702699)) (node (lf 120410617757850) (lf 7453340371076686266388) (lf 120410617757850) (lf 120410617757850)) (lf 3522845)) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 128657491050586) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15637995687) (lf 747687704405524516) (lf 15637995687) (lf 15637995687)) (lf 3178833)) (node (node (lf 119857371897994) (lf 15704342556) (lf 119857371897994) (lf 119857371897994)) (node (lf 99740291233317385788735498) (lf 666609718919331852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203907735787) (lf 3375485))) (node (node (node (lf 13221666949) (lf 981884783653765174) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 475180) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531272257522401300) (lf 7453205258689818394636) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 69826438225983)) (node (node (lf 1433759) (lf 1117021359777448042) (lf 1433759) (lf 1433759)) (node (lf 11879702697) (lf 9150566945342316298294) (lf 11879702697) (lf 11879702697)) (node (lf 1843297) (lf 7453223278585886048278) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 100615582834835) (lf 1116976278525362200) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564849) (lf 139654083887216) (lf 1564849) (lf 1564849)) (node (lf 197919610052708) (lf 7453277330577507614758) (lf 197919610052708) (lf 197919610052708)) (lf 3391835)) (node (node (lf 4228112411) (lf 112161460944940) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913489) (lf 92369178419224))) (node (node (node (lf 92918464454789) (lf 136348770959418) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438613270563) (lf 954875276826345516) (lf 32438613270563) (lf 32438613270563)) (node (lf 1777753) (lf 6124994653782087483412) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 11879456909) (lf 954855490180513816) (lf 11879456909) (lf 11879456909)) (node (lf 100067571941522) (lf 1117012562409111610) (lf 100067571941522) (lf 100067571941522)) (node (lf 6778806339) (lf 6051252716781923729434) (lf 6778806339) (lf 6778806339)) (lf 3178809)) (node (node (lf 5972893719) (lf 11274764316) (lf 5972893719) (lf 5972893719)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 936842187290312746) (lf 61030076604459) (lf 61030076604459)) (lf 3539301)) (node (node (lf 10625756950164884619280) (lf 123156577386554) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6376005711) (lf 738665111987978248) (lf 6376005711) (lf 6376005711)) (lf 1085498367650955440) (lf 1116976279800709144)))) (node (node (node (node (lf 1335429) (lf 11275427926) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1008922876038611028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101553901350691461298487312) (lf 6493920523659648335884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523817079)) (node (node (lf 42334217805837) (lf 1026932874555457612) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 1080987063388209196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1117015867454554264) (lf 7305649324896429572116) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3162391)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 131955623329876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13134568226422339960868) (lf 7453223284083444187168) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3211591)) (node (node (lf 972861642219094152) (lf 136347495268380) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1468216364241534982) (lf 9371972933313251541088) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 7315693613) (lf 3359091))) (node (node (node (lf 1409392645) (lf 123154631229484) (lf 1409392645) (lf 1409392645)) (node (lf 1324087979878400006) (lf 1053967668405420132) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6107603027) (lf 7453160222693544607756) (lf 6107603027) (lf 6107603027)) (lf 8121032793)) (node (node (lf 81605370723245044590002182) (lf 139647037456470) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034719) (lf 7969930269934786052116) (lf 53332690034719) (lf 53332690034719)) (lf 3277089)) (node (node (lf 954846693886673028) (lf 136349643374616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705583) (lf 125359358771296) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577847495) (lf 7969786163542802956324) (lf 16577847495) (lf 16577847495)) (lf 3375445)) (node (node (lf 15944730714125) (lf 1026937269984591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206375243971) (lf 1044925281758674980) (lf 129206375243971) (lf 129206375243971)) (lf 16175194319) (lf 3473789))) (node (node (node (lf 319495) (lf 1080963975456096310) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 131948912001068) (lf 128104447402121) (lf 128104447402121)) (node (lf 118761551708356) (lf 747674510265991180) (lf 118761551708356) (lf 118761551708356)) (lf 140204310388927)) (node (node (lf 1187857) (lf 1144050654123114616) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 704570) (lf 16174686377) (lf 16174686377)) (node (lf 53332287299617) (lf 6494019608349008805910) (lf 53332287299617) (lf 53332287299617)) (lf 3178801)) (node (node (lf 711652314142883974) (lf 9150566928849641881624) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752126112) (lf 1117004865827684428) (lf 12752126112) (lf 12752126112)) (node (lf 16175145189) (lf 7674755353052736733222) (lf 16175145189) (lf 16175145189)) (lf 3539291)) (node (node (lf 6375858207) (lf 123156577386540) (lf 6375858207) (lf 6375858207)) (node (lf 12249124496039062568972) (lf 5682272789415183171592) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129454063665) (lf 83572212318232))) (node (node (node (lf 684626317392527492) (lf 1138774) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 1053954470104891436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526963769431) (lf 7453160227091591118868) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 14026940553) (lf 1026913084218572824) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1144039658134208570) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 6272631660065350516762) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 5972893717) (lf 11274993692) (lf 5972893717) (lf 5972893717)) (node (lf 11953940565910645915652) (lf 1080983764853276758) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407411962059) (lf 7453376415266868084784) (lf 131407411962059) (lf 131407411962059)) (lf 3342697)) (node (node (lf 15100813465) (lf 13691584588) (lf 15100813465) (lf 15100813465)) (node (lf 7449731147) (lf 7453277314084833198088) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 2953019399))))) (node (node (node (node (node (lf 548869) (lf 1138716) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 15302197348) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 7674755336560062316552) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 128654337392778) (lf 1080980466318344236) (lf 128654337392778) (lf 128654337392778)) (node (lf 66526963769369) (lf 7231817312605183361044) (lf 66526963769369) (lf 66526963769369)) (lf 3195149)) (node (node (lf 1204243) (lf 83566776385560) (lf 1204243) (lf 1204243)) (node (lf 3691307031) (lf 13690912844) (lf 3691307031) (lf 3691307031)) (node (lf 15772442819) (lf 7453232287984164061210) (lf 15772442819) (lf 15772442819)) (lf 3162431)) (node (node (lf 84122774184073) (lf 131952670539804) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289221) (lf 1144039658134208598) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857655943338) (lf 8781560002974881234992) (lf 130857655943338) (lf 130857655943338)) (lf 3539307))) (node (node (node (lf 1335435) (lf 136350717116423) (lf 1335435) (lf 1335435)) (node (lf 125905424130211) (lf 123156577386582) (lf 125905424130211) (lf 125905424130211)) (node (lf 132506252353741) (lf 7674512144379207122956) (lf 132506252353741) (lf 132506252353741)) (lf 7986667575)) (node (node (lf 79174300680324) (lf 116557292945492) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449485359) (lf 1117018059967332396) (lf 7449485359) (lf 7449485359)) (node (lf 12765696389844703002650) (lf 7453232284685629177876) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162395)) (node (node (lf 1946329107) (lf 9371765728147973521432) (lf 1946329107) (lf 1946329107)) (node (lf 450585) (lf 15301640278) (lf 450585) (lf 450585)) (node (lf 1044961022799544484) (lf 7453340377673756033056) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195211)) (node (node (lf 50031738724379) (lf 136347495383068) (lf 50031738724379) (lf 50031738724379)) (node (lf 113263053914246) (lf 9150639028225121796196) (lf 113263053914246) (lf 113263053914246)) (lf 69826572574799) (lf 3375481))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 1117024660258488432) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (lf 16712007896)) (node (node (lf 1695889) (lf 1144034161180262490) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 52232909938767) (lf 693636812295585814) (lf 52232909938767) (lf 52232909938767)) (lf 3227943)) (node (node (lf 1237015) (lf 8855392002071987912728) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 128658162139236) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365787955366) (lf 7674755351953225105444) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3539285)) (node (node (lf 1279039888305586188) (lf 1144039658134208540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8634004080183119200394) (lf 6272523563778688778248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485263) (lf 3408255))) (node (node (node (lf 1630343) (lf 1138746) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 704556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 52232775721031) (lf 7453340366678639755276) (lf 52232775721031) (lf 52232775721031)) (lf 140204243271870)) (node (node (lf 3288473609) (lf 1116976278524887064) (lf 3288473609) (lf 3288473609)) (node (lf 450611) (lf 16107044922) (lf 450611) (lf 450611)) (node (lf 15101264080) (lf 792716004097916950) (lf 15101264080) (lf 15101264080)) (lf 3326257)) (node (node (lf 18143619768341) (lf 9371972893730832941080) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 9150639015030982262860) (lf 13356277955) (lf 13356277955)) (node (lf 16712016041) (lf 7453277332776530870314) (lf 16712016041) (lf 16712016041)) (lf 3490145)) (node (node (lf 12819095707) (lf 139649252048940) (lf 12819095707) (lf 12819095707)) (node (lf 936861435992506508) (lf 7453178234893030866952) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577312604388730732592) (lf 83571944112152)))) (node (node (node (node (lf 286739) (lf 123154631229468) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 17047027838) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 972852292611670024) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 1155211) (lf 16107044875) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 123151745466412) (lf 24741897609229) (lf 24741897609229)) (node (lf 136903762026649) (lf 7231844334202947633172) (lf 136903762026649) (lf 136903762026649)) (lf 3211535)) (node (node (lf 5570256915) (lf 83568655433752) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841255) (lf 131955086458956) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139264581) (lf 765696605356900378) (lf 57731139264581) (lf 57731139264581)) (lf 3309887)) (node (node (lf 119307280507017) (lf 3892674588) (lf 119307280507017) (lf 119307280507017)) (node (lf 954875284410613892) (lf 1144050653250650198) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742821) (lf 936853182406590526) (lf 7315742821) (lf 7315742821)) (lf 3309935))) (node (node (node (lf 1597603) (lf 139649252155518) (lf 1597603) (lf 1597603)) (node (lf 1026913085091496068) (lf 136350717116502) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069898670284) (lf 8781316788803793485836) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2089207)) (node (node (lf 139275) (lf 1117009265149542484) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1144042956669141036) (lf 4228243495) (lf 4228243495)) (node (lf 14698561690) (lf 7969759133148945661972) (lf 14698561690) (lf 14698561690)) (lf 3293467)) (node (node (lf 5704458261) (lf 112160387203096) (lf 5704458261) (lf 5704458261)) (node (lf 34638576050203) (lf 17046683734) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638225063) (lf 909815091967901728) (lf 15638225063) (lf 15638225063)) (lf 3375437)) (node (node (lf 85232590957989897477251082) (lf 704540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 58829979607107) (lf 9372063010803357253738) (lf 58829979607107) (lf 58829979607107)) (lf 13503584177088541343790) (lf 3506553))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 12214255660) (lf 12282355879) (lf 12282355879)) (node (lf 1531272257522516036) (lf 693631314737446924) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1007675)) (node (node (lf 1302663) (lf 1144037459983581280) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 139650191573046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105785658228184424664121374) (lf 720658410059857942) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162411)) (node (node (lf 84023517546404981246148614) (lf 1008889885857857560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325151) (lf 131957099724906) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365385072806) (lf 7010528451209908797478) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3490135)) (node (node (lf 4228128799) (lf 100066832859180) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 119856096296967))) (node (node (node (lf 1188959098322862084) (lf 119856096297018) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044931881915941000) (lf 16107044908) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 52232641372183) (lf 972854491634925580) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 5436219409) (lf 92369177755672) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1117009263874179130) (lf 3959840787) (lf 3959840787)) (node (lf 123709555343520) (lf 7674728322658879438870) (lf 123709555343520) (lf 123709555343520)) (lf 3506485)) (node (node (lf 2214797335) (lf 9372062965723380514840) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 1117009263874195540) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 7674755355251759988778) (lf 136905372803241) (lf 136905372803241)) (lf 3424613)) (node (node (lf 53328528777233) (lf 1116992774421282870) (lf 53328528777233) (lf 53328528777233)) (node (lf 1695823) (lf 6272631650169745866760) (lf 1695823) (lf 1695823)) (lf 132506789224625) (lf 1026904287253135384)))) (node (node (node (node (lf 1106053) (lf 11275427898) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1080976072030158924) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192781) (lf 6051198665889813790732) (lf 62128917192781) (lf 62128917192781)) (lf 1728691)) (node (node (lf 1155085) (lf 17046757502) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 1008926169741606956) (lf 59926672416781) (lf 59926672416781)) (node (lf 1117015867454554264) (lf 6272631656766815633428) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326223)) (node (node (lf 14161191059) (lf 1080947480969183256) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 123159530176596) (lf 135802505322663) (lf 135802505322663)) (node (lf 13134568226422340206628) (lf 7969903251635556663322) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3195205)) (node (node (lf 119307817394313) (lf 5771722780) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 972886377472131142) (lf 7584194637) (lf 7584194637)) (lf 3441009))) (node (node (node (lf 1409359877) (lf 116557561364524) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1053965469382164576) (lf 1368103) (lf 1368103)) (node (lf 1080987069898653840) (lf 6272568601973985820684) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 66528440295513)) (node (node (lf 385055) (lf 128652189450326) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 12214288438) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034775) (lf 7969876226739257507860) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 131956025983066) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16040878279) (lf 7453250307880231714852) (lf 16040878279) (lf 16040878279)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 16107044892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 120410416455883) (lf 738671711003901972) (lf 120410416455883) (lf 120410416455883)) (lf 132507192090831) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1008906381418037302) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 123151745237036) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311307530437) (lf 7453223273088327909388) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902529118)) (node (node (lf 1695903) (lf 1144042957541720170) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 9150639002936354357302) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690018385) (lf 738672808569372694) (lf 53332690018385) (lf 53332690018385)) (lf 3309867)) (node (node (lf 100615985504407) (lf 1143997876692238360) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564833) (lf 139654620758136) (lf 1564833) (lf 1564833)) (node (lf 197920146923620) (lf 792724800190939174) (lf 197920146923620) (lf 197920146923620)) (lf 3440987)) (node (node (lf 6375596059) (lf 116559507521580) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 6051198663690790535176) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913457) (lf 83572212203544))) (node (node (node (lf 92919001325701) (lf 139647037456442) (lf 92919001325701) (lf 92919001325701)) (node (lf 58827831877675) (lf 112155958018092) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 6272568606372032331796) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 14026940557) (lf 92369177985048) (lf 14026940557) (lf 14026940557)) (node (lf 417813) (lf 1144034160575987770) (lf 417813) (lf 417813)) (node (lf 6778806307) (lf 6125039693076896153626) (lf 6778806307) (lf 6778806307)) (lf 3211577)) (node (node (lf 18143619751945) (lf 1376284) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 9150611997831264501844) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 972870984309342250) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3178857)) (node (node (lf 10805829785) (lf 128654135607354) (lf 10805829785) (lf 10805829785)) (node (lf 7449747535) (lf 7453232278088559411208) (lf 7449747535) (lf 7449747535)) (lf 132507124760752) (lf 1143997877296545816)))) (node (node (node (node (lf 1597573) (lf 125355600994404) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1026937274548125780) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 7010429357724455305228) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121147479)) (node (node (lf 80999653353768227677749252) (lf 1053954472319729740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1117015860944044076) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 7453223277486374420500) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 12013756563) (lf 7822239225953552613400) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 136353669906516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 128108474425509) (lf 738678306127511584) (lf 128108474425509) (lf 128108474425509)) (lf 3227975)) (node (node (lf 972865490711134344) (lf 100059450884124) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1468220762288046086) (lf 9150639026026098540640) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 7315497005) (lf 3391859))) (node (node (node (lf 2483134469) (lf 128652189450284) (lf 2483134469) (lf 2483134469)) (node (lf 1324087980348203014) (lf 1080989266169692260) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (lf 1693419988264484952)) (node (node (lf 1187979) (lf 139647305891926) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 53332690001999) (lf 972858889681436692) (lf 53332690001999) (lf 53332690001999)) (lf 3293473)) (node (node (lf 116558434312338) (lf 139648178307096) (lf 116558434312338) (lf 116558434312338)) (node (lf 11732412989545260630046) (lf 128657893703776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16577847463) (lf 7453340379872779288612) (lf 16577847463) (lf 16577847463)) (lf 3391829)) (node (node (lf 18143888187405) (lf 1117009263874179100) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314784459) (lf 909818392448942118) (lf 129207314784459) (lf 129207314784459)) (lf 16175194287) (lf 3506557))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 136347495383084) (lf 97318121808009) (lf 97318121808009)) (node (lf 118761551708308) (lf 7453250294686092181516) (lf 118761551708308) (lf 118761551708308)) (lf 17114775790)) (node (node (lf 1140957193) (lf 92369177509912) (lf 1140957193) (lf 1140957193)) (node (lf 132503030800529) (lf 14630469690) (lf 132503030800529) (lf 132503030800529)) (node (lf 1585320401457315920) (lf 7010528442413815775254) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569)) (node (node (lf 819738705199775878) (lf 9371927857734559154200) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1597507) (lf 8634103159368411021388) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 7969903258232626429990) (lf 16712016101) (lf 16712016101)) (lf 3277151)) (node (node (lf 10805829787) (lf 125355600674860) (lf 10805829787) (lf 10805829787)) (node (lf 12249124497688531337228) (lf 5903633718300100444168) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510992464) (lf 10201653272))) (node (node (node (lf 756683911430455428) (lf 14630871130) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 1080976068271767596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287348761) (lf 7969669061156398088212) (lf 53332287348761) (lf 53332287348761)) (lf 3227913)) (node (node (lf 11879587985) (lf 1053934681982844952) (lf 11879587985) (lf 11879587985)) (node (lf 3691405351) (lf 1117021358502264890) (lf 3691405351) (lf 3691405351)) (node (lf 15369789603) (lf 7453223280784909303834) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 2214797321) (lf 119858042454044) (lf 2214797321) (lf 2214797321)) (node (lf 117111747289283) (lf 1117012562409111638) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411765419) (lf 7674755358550294872112) (lf 131407411765419) (lf 131407411765419)) (lf 3359083)) (node (node (lf 15100813457) (lf 14228455508) (lf 15100813457) (lf 15100813457)) (node (lf 6375989319) (lf 7453340364479616499720) (lf 6375989319) (lf 6375989319)) (lf 974931) (lf 2953019403))))))
set_option maxRecDepth 524288 in
private def p28905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c9e132807e9c5f018c717407b830e01ea792c0591c3d3c8e2ec841a9e431c6c33d467580b2023433a8efe9e0301647804f1f9d9607d277ac3651de9397672e80bc9e3b0aa47124f1b82063c5a78cc71d0e4f1ecc3934f1781260ad406d43c9812a0f2278ac059017a1a343d8867b00de00147134e5f81fe0802269c65509a51c7e0d387d08d2302f472f814c873702f434686910f621e9433d871f00da001c1cd4f13862a0d4a788c0f51e1d0f3604a83cc9e1f019415b80da9d3701cc74d81f49e1307540448f089e1b0c0c7124f0b861638da784c10d06163a5a783c27f001e06aa782ce990da53c0e07383f90cd93c061688de71c493bfe1f8805906ca0e7277ec05907393be677c80bc9df71cd420d4e2d9c5a02f277cc6911d3201ba34bc69701793bde02c816d02993bd62ba83b48cdb01643364ef38d1a02f274ac0bd0d1a1ec474a4e279c4e08ea778c1711c6d3b8677080bc8f3f1ee43cf860a9ddf016401c806a9ddb0cbc19f4eeb9d321b82774c16d01ca0a8c71b4ee789b6107a772c1c91dc538de02c8e6b0ec21b2c11c800f000a38da735c0590d061a8c7354e5d9cba08fa771c65506853b86349870d8f1a1c3276fc5ef05c538f626d80bd1c7a07d276ec10d03a6022c197830b03563b3c73086aa9c8b005405e8e450cd53b6e3b086d68e331e9438c47258e261c9276cc70f1daf1d84357468f8d1e02f276ace9b03e13b4e0298ed1841a08aa767c10d029509e619782789d9b10fc25b84a69c33019470c46fd8f721bf2765ce610d753b263c686d49d8f09ec762c09f1d871b5c3b0868a9d83023c07a8e829d7f07f427746738ce61cea75ec2b704a13aee32887a90f721eda33cc6790e89386615b8e189d731f1c3aac7b90ea91eae3d687aa9d6f1a5405e4eb58e9e1da43e5473f8f721cfa6f2c6cf1bca0b2a759c24b063d196e31184c10cb53ac60f383529d5f011407880611ce53ab6175833b06693aae0798e568f871f143e18e069d53062c0404ea78812036a752c04701013a8e0788e589c3b030c0648e1c9d4302f472286d09d3f1ec43674e9d8f4a1b1a74dc6bb1d331e9433f4e9180ba3a4274bc05b017a397c0a94e958dba0b4237dc7c50df53a4e36886df059d3a4601b806a9d1f1ecc3434e8d9c420b3a6d9c60b0ca236cc3ce4e8b9d0e196a744ce071d0f19446d987c29d0b03dc741c04f014d3a06045805d041239d413d86c51cff1ecc3684e5d9cba1b1a73ec05d1ce939660478045014d19d63928673817a19d434b46698d861b2c33486730cf61c8c72c4e7b8d2202f2336c0bd0d1a1a44334866d0cf61c7c72cce5900dd39e63d2871e9cef1b2c3b087229ceb082411d4e7382ca01f2738c36508de0e8a737c1711c3d37860238de09cdb016c0738171017a1a3434886690cda19ec34f8e6b80d6000c0a54dc580923712734c09f05961a1c36fc7b30dbd399e04a8e65880a036a731ce5f0179396e72d80bc9cc31e9434f4e5f8d3e39763d286909cb71a4c6ee814a8dcb19cc3724e59800e0e7272bc08f1c391a763d8869c9cab016c01c80e502da387e03580bd1c3e19ea729c78d0d5939466f382ca9c6738cc3614e4f83a6052a726c06100f9392e3d886c29c93018403d4e478f661aa238dc7b10e3539163d9868e9c5b38b434a4e4380ba08e40f886c30f621ada720c1f11c7f02f471ece1f0d6d06d604881b49c7704440ad4e398d421e343644e37829601ac71ac69d1c671ec433d46998f661a6211ac093046938c60228e2f831601f2716c2391c5719cc3654e298f8e1e063dc87809c4f1b2c05e86730d2908d615f8284845b08b400e82349c4b082411c4e238596388605e86dd1c3f1ec43464e1d809a029a70dc0c3018a0d4a70cc20d04a1020603080808f33178433bc6770f31385e30e86591b4b369431f4e15803e00bc1154e13809636fa708c41107c906de04881b68dd71bac37d46798cf21eba707c1a70381381e30e8e069c1b18b43214e0b842200c2704c6250cb51bce3e286f29c0f192432d46eb8f8a1ba2109c65104261baa3d0c7a10c151d063d687409c0b158c701c62b0c811d4e3e287529c031cf43a4c7c50e9137fe3d686ea9bfb0b8416c80da9bf70afc1404df9857a0a0a6fbc38507c937d61df83e48f27192432b85df0f861f143c9476589be10de3d587ad0ec910be21780c7086d37ce21d844e9be3006c016838e9bdf083c1404ded80c203ec12f807a9b870dbc6e14deb822204ea6f4c2cf1bcf1b0c6f2c7b10db91c1e3d887069bc7031c06b8200874f019c1d34de180c203e40c8807c9bbf1c846eec78d0d41034e06680d30061376e2ca8dd98a3a375e328876f04271eb43dd42118422084c30c4dd580ce102c1d34dcd80c204046e64cb9997e32042358cb89ba70fc420e4dd181f207840c582009b9f03e40308dcd832e01f26e5c6290c85372631586429b8f018407d825f00fd3716030826300fd370e04a840b078936ee04a83691b75370620384349b7f018407e807e9b7b018407e807c9b770f8420283c49b73101c1d34db7894a36d632887531b671f143da4db185820a126d7c21505011db63dc876c9b5b19342cf82991b57194436c879b0f7936a630b860f04960c8a6d3c64d075a12a26d2c7a71b471f143e14da18922190a6cfc4791701367622184450061366e560847d1589) (q (ReplayFast.packedGroup 6 0x1ef4328479d8f761942305c7a30c1519be3ce860a802b19bc00a466b8cd60052035c0e500b201aa6fdc32f03aa0aac19f417780b2072c0738177006e06e40354df980ba3c726f7c10d00b6393a363c1cb0d8d379607880451c9137560328ebc9b831934766465b8c92196a6dcc0931bf136be0498dfa8d9f024c6f746c380ce36e2356c0fd1b810f1604a83c4815b023c056425180ca09421e3c095078d0f2e04a83ca8503024c140428381260a0a142c09305091a360498dae850f024c143415b80c6056a0b0c06302c1058e03181628107018404140a9811e02a2055c08f0155057e031815e82bb018c0ae41b3812206ca343c36f1ba919fe07e8dc48997012c6e74399808a03c472640bd858e3a9a03ec39900fa02f46ac423981d60a8c02e81771d2219ec3d886c31ce902f61ae8d6b0412344c0448d79054638ec65a80bd18ce038c145803d037a3b1a05ecd131c7632d46b58209011235e4151808f01e602f45ff80e71d960594748867b0f621b3c13d82891d0634fa05ec0f300c638c203ec39900fa08e479d82a5017a132c6838c4d1a1a33ec043828b041209ec3388df689970754265805d0cfe2fec62f8d2301ce00d40dd817f00d73b54035467f81120a941978de4899702241528d5117ee348462d832f01ce06ec01a828b099502f63568d0d18be2fec71d8cad02f606f46a88bfb01ce01740ea8089006e0a94748867b0cfa19fc3d887b30f4a1a3434386e1017a028416883cf07de173c2098f3f1add1ab6152808b0d5a341c5f38c4d0412039c1458d608d5b022c71d82a503aa0cbc3568de58412379413f4f4197b206f45e646ad8116316c653828b021606f413e86ad035538ee0f08063030a38ea11cc2391e7734446aa8f319cb2359a363c089021606e40d5423980fa0e643638bfb04720d7274dc4dd1d353c36283803084733544073805d054a023c0798ecb02ca061465683031d2219ec3d886c3047208147418d368db31e6c36c46c78d8e0d72742c1cf01ce082402e808b054a023c0bb8e910cf619fc3d887a50d1a1b3c35d86e1017a09ec0fa82d10512105467f8e851a293c1e0bb81b91dc31a840f846c781160a9403e83991dc208247658165030a1b1c3d286d304fe0cbc5f38c891dda38cc02e8f0c9ddb039c7484ee181e60a9403e839917ee341c02c80e7065e3b2c0b28185194e00dc035867b0f621b3c2634ecb83c23b16031815b01e63b12764c0f3014d3b1600d80a7811e029a739c06303c2062c0ad4e59855e1b460448209065e09fc36887b30e1207541818eec80fb0e6403e835c9c6f041c08886af1c4b38940dd81b91849389662a81bd19211b5e045832f04fe1b5c3b0868b0d5e000c04f4df7854a35b26f2c6d30f4a1b1e363805d054a3c326b6c0eb059535866f2827a8dbf0c0c79a46cb85160a2462b46af811607541978ec903551aa607c8e588d43022c35e86b90f1a1ecc36a86a91e0d19c636f86d080fb018c0f0818b02b6006c03e44cb9d8a09f203ec063031603e403e439989960e646ac8d791a2635ac67482a303a608243388d2701d63a8c63381bb060e05bc7214671841204340e98089054601743388c67051609ec36987a50d8e0c1c7124671854601741838e250d921e34350814b02d63aac65a4399873234446aa8d6719ca02240ea832f055e08241858f4087330a9475186af1ac234346708c5f01120754086830b01c60e6469b86711a4606ec0b7869583aa1aac76581f08ce3012403080f91ce60c2c35586a10f1a1b2471b439981c601740308205052a00fc11c86cb0d861d843d886950ce21a2c35186dd017a00540518153059e0d7c1cc84131ada36e46b74d61854a022c1048df71ac233126fbc20901160174152830b1dc20c2c104808b00ba0a941978df704fd3b86626828b04f637de6fb86d28d5f0a946a88d0719b2316c04581d5065e0434145827d0dae1d8435781ab037606f46908ecf9bc2329a71bc05d054a08fa6fbc7a50d8e38926b0c32f04fe1b4c3d286c700ba0a947998e248d57075402e830b1d9d132e2658f3b1a251a7e017802d046637dc0a144cb9e6238dc6aa8d5117ee341c66c8f3302d1131e045808f04fe081c7418d3282d304340ea80e700b20cbc04582a502d206c46b084c71d2e054c26586a30e1e0d12263c4c9098e3b841a2416980b21aac3d2869f1d9e05b40b48d211e873aac6534e379e623ccc71b4f3d89ca10d271bc2af1e7a2f9c6888cc501ce07647748e3719f605a47558c889e7b0abc04481d51e7a0cbc1048f4184fe1b443d987091dd93cf66b382af03aa3cf2764c27f0d5b3b243564f3f820210ca798cf311e7607547998f3f1aaa35445fb8cd9054a039c0b88eed1cd61c3e3b0870e9e7f07541578f3f17fa3394631817101be38da79fc2af03aa3cd479ecce117f63bc60738ef09e6b0abc02e81d51dda3cd47124ed79dae1b2a79dcd591af22ffc67482a301ce05c479cc1d31e6f0c1c71b4f358d8e1e943854f3386060c1466c4f319a0e344c5f38d11198a0abc18580e702e2076471b4a8d89822a32396c7130e5937b60248dec80f7011c03d46a78f621a9a0b3c10902ce052a03fc06100fd371e0248dc69e5f078406d4ea19d4209fa6d8c0931b613cb60258dbc9c470a540718e229e5703e472646938d2602f276ec05d1db93ca6081840701b5) (ReplayFast.packedGroup 6 0x824045868b1aba315c62a828b01c6358262bc1651dee03740718bcd1d22315c17c8de118493bde104808b1e023bdc5e64f0182ca03e47488f009def0a2c6b04d5d8d1605946ae839917d535763458ef51d56357277ac0f31dd3059423246cb87e6389a345c0870d1603740718ee918aa2f3436580491c5e3c1276dc36107391b2e071820905421b2c62b827b0da63a7412082fd1e0a0be471d8c248f4312e466a82f918f91a2e0438209054201f477487a118aa2fac145827b0da63b6c74e868b04820bf477b8ef5097233340f4811102b53bde62a8e251dee32423d0cf03179a0a2c3d04f039bc203e478080491c9a062c782828b1e053c1625c8c3c9e070824150827b1db61a2c25c8c7d187a00f40de809e9e03082477ec08b02ee35841458c569def00f404f4ee9810e3ba40268eab17d603c47268ef5830e3bca774cee91d462faa749c2a11d2609ea779c4b919993ba67518d5d97b20be47428bf289730c1c6fc8e391bdd11960228e4c81471d4c25c84a4810f028c69080eb08ca2fdc043805901d6072c150808b02fe05dc699804f014e03dc6ae80731d8719ec34086830ed21af437281f5082a0b426afc1cb037200dc0354cd987c602a25dfc207007209ec782806c88cb028c69080eb1d46021e62d81bb05160a840458087000a3582184c03f040e027c761827a82ef022c1448ee8814701f40bb8c5b01c60a2c15080a3194e06f401e8086860305ec036420b80923caa0c9c32b0fad028e62d80e305162efc1508de117ee00d47798165030a064c0368cd91abe19ec33e868303a604346bc869d1d3e3a3c37283010612053413d80a3059e119410585971b653bce0f1803501c60a2c15082cb0dc23a6403681711d5a3362774c2071ac13a0e1b6836b0c3135e60368e351bdd05de0b48e851a6505a617c8f4280fb01f417e816902ee35e46888d6705560cbc1048e8304fd3b9e74386569dab03e40c880471c913b2e0de832482ef05dc1ae4e9b8f7639d63b384de82ef01f40b48e7502ee317c18e80e305fa3a6c5fd80350e123b2a766c10108613b2e1518ec785fa08fa75ec1e1037a32b40c28ead8222057274dc0f9031639467288d371d2301247264e5181c60a8c10282951ca2090273ac169054605dc03e82fd041239d4626828b1d173a0c13d4e7584120a8c73a8e838da63a741204e7584fe09ec197828b18cd05de0b481771af23cc4688423982da37ba0bbcea302d201f417e82391a1a35ac5fd81d501ce3a0c69187ad02ee3384656804d1cea05940c48d711cd235bc744c0f7014d39d617e87ad1cea3382741c2fd1d06081469b8e85809e3b22741ceab195a00dc07382a304821c26715868300dd08e60b48ea300fa0bf43848e8517fe349c07387ad047237e46748cb51c561a0c7414e8584120a8c17e8df90d8a38ac73f868304fe0cbc5f38cfb01ce3a143d68c89198a3a0e73a8e8182ca01ca73ac1111c3a0572384c2fd1cea2ffc6fc8e2b0d063aac3848cb49ceb0bf410482a31bf21b147158e7f0d0609fc1978be71d563224384c17b1dd91a7e740827e864b042c357431d863a184419244c7847e0cfe73b839c84fb18f4196416980fa0bf46838d591aa2355419782ab02d2316c145827d0daa1c346fd41699a0e35640ea8d5105560cbc6aa807d05fa023c7518bf701ce05a466c80631d06348419f8e750e12329c73f804d022209fc1018207006234cc26380ad01ee1a7a741cd0703aa0cbc07982ab098e3a0636a870d067d39d60e58f069cd3016474d4d618542358236bc2ab0dad1a7e00f869e810f021c7344e23810e388a713c05d1c4d397602e8e5c9ce319247454e55808e3932727c08d1e0519d61fc86749c630a8c780466980be19a270bc1cd1ca91abe15586ae84f3022c13c4e0987ea3b9a3e2c2a505a11f060468ef489a7100c26947bf855e3c223dec3fb1ce11ee63248e8882cf07340b347b780ce3c9a3d9c0671e511ec60e68ef68f5b073477447a587e63bf23d0c2a91d011e6e3278eac8f23192470b478f8c923822037c05900dd01c602c807080db0164036407380b201ca2bdc64b0af515e632585788aef192c2bb44a58c9a12920d5c0890355028e04380a284f7022c13d41ad811206b20d8c08903610e7e02f839e873b017c1ce409f810e027a1d1c05f07450e8602f83a0835f02240d7423d80ba08f2120c05d048108ee02e823a847f017411f415380b6054a0a6c05b0299053e02d814e82a3016c0a8414b80b6052a1d8c08d07610ece04683b28143021c050427f811609fa1dac08d0769195e32486568667193c19944a98c9a12a2253c64d094d0cde3278336866b193c19a46598c92196213ec08b04f901ee031807a8f1b1eb43d0474d8f5a1d323b7c7ad0edd1e263dc87b68d631ee435847798f4a1de234dc7a50d351da63d88ef28e2b1ec43c447058e2a1c12378c7150de11b6e38a86da8d6b1c5435a47678ed21d9a3adc7690eb51d3e3b4874e8e8b1da43a247338ed21cca359c7690d651e163cd87848e631e6c39847718f361dc2337c7c50cdd1dfe3e2877e8e271c4c3c8477d8e261df239dc7130e751d863b0878e8ef71d843bd475f8f1a1d7a3a8c78d0ea11be63c686f88d7b1e3435e466b8f6619aa38bc7b30e2d1b063d986c08ca31f0432847bb8f7e19423dbc7b70ca11ed63da86508f47))) (q (q (ReplayFast.packedGroup 6 0x3ec23240879aa2341c01e8d59065e3a8c62d80871a66097c0248ea9063a3ccc4f44087840e3b2c767407d9d8234ca01ec07d007a34441f18165010e2ff40bf817102f6349467284131961021e0b2808701ba038c69281791caa32c2071c0dd02ca038a043c1651ace3abc63180871a4a05e40b78cb11e063392043cd550552021c0b28f2a87c700f46888d671aaa01f41f18bfd097233941ab8d2503961a2c14b8c628d170394380868b1afd1c0607281cb03d20224154805d1abe360c6588eb7022238ac7808df88d9704440b146b980ae0e3a345c2a91e863d3205ec1e900c602f21f1c03d0d1634946aa8d671a220aa403e84b919ca1ae406e80b501c203b46318d7f008a39340c3818f0d9635f473e86cd01521c941f1839d06c235ea365cd11196236040478d67097233940f48061080e036c16382f91a7619fc6c2863d0b0e191c5a846b99aaa344425c8ce51a4a072c04486b9030e32c408581b90d9601e44bb46cb830e32c40f4806104120aa471387011afa201c365470184120aa402e8d831afe1b0c73e835f06ce1b1433580411af51b2e1f784011b0d1ae66aa8d11097233940f48d250396082404482a90732318c0438e4d018e03f46bf86a90d9635f2354c15d0d3700b41d34699809201fa345c0f9007a359c6aa8d11097233940c580e39bc23934658804905f234ea043c047009232c469d81bd061100f603e80870d1600f40b280e317f605fc0b8817b1a463384656841383c63ab2071c16501c6348c0bc816f195a3c0c67042ff83d20572071cef518be03e40b280e319c2394407c816505fa39cc09ac01b1c99038e0b58de1195900f6043868b1a1a01f40718d23039600f45fd813518be0a5e01a81bb00d504d602e82a3011203ac0e581351ade346474441359ae60fd471e403d9a4634340e580eb05460ce434c8f4919c207a435481bb03e21aec74e823f1a1a348c07582a30d323d2467081cb037607c435d869b0d723a3c723805d01121adc3b486bf0dca0b441658297007a0bf417f8bc0807b06ec0c3818f195a35c4085803d1e8e028409a87010826113439883d89783343469181bb03962f040ad810703561b1e79f83328d530a8c34c8f4919c2072c07586a90d8e061c65681b9181307c435d8e9d047d1b1e1cc8c5e8d53317c15186991e9233840e580eb06720bfc1cc8187195a06e40f886bb0d721afc74e8e470dca1b1c16582d10666166438086d91d8a0a6a34cc1cb01d61a7435b81f1037606167518c5e81c7021c3458d0d0546061406e80e301ce317c5fd8045177e1aa20c2c07d010e1a2c6868c091dfa317c0c281d71ae5147e11d8013073906165fd803500da19f434c8e8f0cf61a9c1518f3919c2078c044805d06721da40c2851f05ef006c0ae4185831a06146b88cad021606f40d681ab026a028404f843d05ee11342cf83330e021c0c398875b07b20fd4252451f85462fec01a806d0cf6392c79c8ce103c608fc17e8e3b195a0be428f8d369dfb1a2c717431186320c4430c4eed8546175c2d64ec5840a08ea717cd191d91358627d85888a3f0bf4194851e9a3301340278d1898131a2c60480470092346665682f91a6d302634580871a1a3cac0c58c0919c13456280854a98130a8c5dfc3071bde1a8c715823e8d5338bc670468b810e0824345828b01c6022c6b0468b8d1631343548165177e3c740bf839917cd2efe0b280f31d5632240bd846517cd1aa6043868b189a1aa45df81d11a312fce0c38e4c977f03ac0bb8cff009e022c7518be7177e322472b80f7181234525dfc0eb05460174776867b0d021a0c3b486bd0dca029c0fa82d101ee105468a46a98d16313467d86a917ce2efc7428cfe8d17021c03e868b17e63b140b2816f02f230f47818c249d8b03ac1518efd179a3b140394f4d9d8a01b277ecf05041203ac77e81cb03d601247a78e251d87061c6f54bf38d16021c03e8ea317e605fc7614c09981201ca761c0eb00e60a8c7624c0981d6022c151805d1d852fce5f9816502de05e45f08f0317b12fce075817717e6013c0e582a309722f847a781b9014e2f6407b8c071bd6062460484dd1e9a07d27a7c0eb054607c47a6c6bb1e973a7473e4f49860e37ba184c28f06113d1e3638f4585d20cca043cd07010e35427a1c0f7006600ec66c8d7a802b377400a4f3f8df61ed279dc0dd00e53cc61b383a69e5300bc1c84f278f421a0a78ec68b19f537a615185d71bd208ea1bec23b0d8a1b3438b87250efa0df41cf84790aad360e1fa8d829df711bc0a94d8781b60b1c6c34ef78ed23bea3d0c6e505a11a2e0438209054201f434580e70f423bdc62a828b006a09ec3698e991e0e01b2784c06d006a3ab47824ef786ae01f23d0c68b00fa1e8477b8f0782f632440b28171199a3c0e0f48eac86630cc46d94ef78f421a2c073808704120a8403e8ef7097233340f4811100e619ec72582411e030bf40b14ef78f421a2c04382a119223bb4762c67b19ab392c73e451f82b600ac119822b04da15b428f858912d11e86345808700fa1e84755817b19a93576108823299ab039c0bb8e85193d315e74c806e8f431e847428bbf03c6082415084b919aa061464f8eed0cf6392c12082fd1d92006c0b147a19d0a2efc0f1820905423aac3d08c9f1dda19ec725824105fa3b125dfc0e705420a245df468b810e) (ReplayFast.packedGroup 6 0x316c7658086807f05940714035806a00fc0358bfb01ca037c6918e2f18bd01f6719823a80d700fc01a86891a4603840c2403f806a00f403580e5007e0d6c67d403f806a01ac06f80e5016600fc01e807d18aa1b44192c35918cd01f601a80dd1cae00d4035803f007a01f415c808f01d2039410480af0166037402e8359192234b408580371de607a43d98d2b1cfa1b1433583611a52014466c41919d060e3a03ec03500d6039401f820901661a2403e8d2680d700d401f803d00d62f9c0c88d131d46313407086a083230c947518c4d01c233ec0c88ded19fe0a3c63143259912371c0d7c2f919fd01ae01e835500d5028617c8d1c80f7099403f406b806a00fc050806b035e0c92035c06b007e082401a80b300f6013406e81af09722fcc67441af841202cc03e40a180d600fc01a80b3024a354404f406b807e082401a80b3007a01ac05086d1196a371c0d7432598ce038469342979922038461242938da232d40d7c2f91a7d02865ff832517b101ae050820900fa01aa050c09f1aaa3a8c36f8c66813f082403dc07d17fd01ae65a81b91a4d00d6035803d00f600d4686809f18be0d6469181cb052d027e07a8d19014d00d603d806b1a1a00fc01e82c91ad60abc0ea83031e72028c67081af18be00d4036867b0cfa1a9c7258e8f0482003c149809f035a36b4050429383763af469141af855e0c0c14980a3840a3bbc719824080f700f41aa806b007a2fec01f81af007a01ac01f8d0d1ad601ec0518d371bda012412f8c5f060603ec1f18d2303761a54670858702ae25ca051c303055e081412086c91bba1aac67080fb05f2028c656407b80d6317c01f803d1a1a35ac18181d5055e03ec16a807b1a6e01241f18d23037630221f1cea91daa0c7465681bd12e501ee18182af040a09043648ddd0d56338417c807b195906be5fd8d6b01f634340d782939d8234da0d7c04506060abc10282410d9237743558ce105f22fcc656406b807e00f403583e3035e2ff4626803517760ce4154820900da19ec7258e9f1bf209fc13d82eb066a0a4c79f4bfd835e2ff41548cd4835f06bc1ac81d7039634ba0d7c1af0552022c02e83591a4a030c0818cb11a7600d401b8c5518d230947348c6b03123c24636867b07ea1da269dc2a91e99349615c82a900e619ec7258df905fa32c40f4805d01161da41f78bb31a2300940b1421384260bea658c2a91e0a0a5c65846d786ce1b0a0d7c3590572023c07a82a900ba022c36b867b0ed20fbc5d9869d196233946af81ae99cb03d472b4cb19e7233325d9c06303d2036a36bc0f50dad0f8e03583e3007a00fc5d98d13189a00d4036867b1c961c025fec67b1dde3b0467f4bb39a2603d41818df91c561a0c36bc06d0066029a1f1c06b007e0aa4045805d007a1b5c07a80ff02060f8c72c8c671b1600d4036867b0ed20fd46c647fb8d0a1cec20f46d7807e01ac15482090ff61b5c13f832f18ce00d47a646d785521b5a3fdc03f00d639643fd8d271abe395c65a47fb85523aac65a80371e991b5e7a586d280d700f41aa806a8dab171c32f46af860e052a350c35919f5161e030825f0ff6036c4c282e30b6e161a0f9c01900fd07c627d8522835f3d2463e410f8b6a161a051c04717e501ae01f82a9041200f40358d1317ce043c67d81cf1d4631340518cc5035e0c0c72141af837e32240238ec28147043c67d82a90412017418581af1912028c0b341af86163a8c626810f19f6073c0d78cff1bda065468b8df90d92377435e86f902a207d423e832c835f0aa4104828f1d15043e15482091d4631340878cc5031637b467f828f17f9043e1548209061607640878c891daa097c6fc8cff0d8a0a3c73f827a821f0aa410481090296028e3518e2b048101ae01f82a90412022c02e803d00d632c41f18d2503e22ecc5ff8beb065e1abc36b86a104fe043c14981f30daa39fc729868f0f6a028c0d741f185520c240f88dc71a7d07c6154830904123b2c76e8ce51a22061c6f681f11a39349604b82a9041206ec7128beb1a4e011c197827f0da639843558ccd1c6e061c09d4cb1855208246aa8d2517fe0cbc7658cb104fd349615483091a7634fc12f80491d5234922f5c2bb0bd60b8a69dc2a904120cbc357827f020e1b4c74e8d3b1ce60bf46fc4d55812e0aa410481bd1aa22ffc7a08169865e09fc0b486d49aa3396465a8047032212e46f58ce89a773ccc6fc4d25897233a2688c1f1192133960f88ccc99631b545ec81698e1a05a2631c20905522ff613d86d31d3a1c061818df88d3f018c797406b80d600fa1f1c1d50396349a035c2a9041201ac633807d865e0754181869e80d73a8c36f8bfe807f00f4683803f17ee01f462d83e317fa34840e58701006a01aa5fec03d06b20f8a380c1bb06b234821f1c03f17ee01f462d80df1aa2341c6ac82ab065e0f8c34487011a411a261ad803c87c701f46838c5b007a06ec1ad8d2082d337ec17e8e3b1e6501f601e803f17ee341c0b48d2107c61a2401c807c8d13072c03543e381ea06e472b8ca683570cbc0ea81aa82d300f476081691a6507c6155832f0e01021e1ac8d58807f341c6a880871a423a8c62d803d07c603840dd81cb007e0a3c04f86890d7a07c25e0c5010b1127a626e84188e03072c770468b81f63932043c03d06b2021a209c5b701b50f8e6e38d3281c7)) (q (ReplayFast.packedGroup 6 0x2540488128802b344404a80911c8635ec194880310ae3a2c00a81298962215200ac84f1ad61f34327808f010a024c04881a7087a19443da86b50ea61dfc25484a705da213404e83ab188e30c40e281c304ea04c4094801502cd0bb61fd81a71ad61f34047808501260244700885d1c7a216c13b83af188e330c6c280990136076c30382ef05da15e433585a50d1d3a2e67b8855034e35ac32786510de2025404982e9065636143ed8277091a07f442d819b1ac2049442c822105f52f0604a8093178138f604a80931ac2023c01480191c793a1e2d08664988b30c41838c448c17182c728c745089d35ee6bd8e430c9e39441948d6b109e1ed467b875310aa069c6e088529cb318342c44e519c86120c72887451cb139a616e8e638b6617ca72cc095012204cc2288439087a0ca425988549cab0ce43304e518c9e1eec1948d6a9c870ca44184e3d87260faa376c7710dd937466e881b9037a30ca71bcc8d0376305a717c1bf198138b613b8d849c030254047842707d135fe04a8091096120466bf88109bd715442924de1887a114267bc095012233da6e8cc71182206ec6394dad887611ec2284d8d8c4e052423d812d08e238042284d8b8de21d1a67bc44109653216047809119ee32140df8c449b0f1e8c33b85de9b0b193c79f83368f331e643d14d8391920cec42a458787f2161a5f9cbf30af136067438658913b0254049858d0b2e165444f8d61113935fe0d388c2821f0254049810e908321044698599107d21062c685931081086e327821a9afb165c3dd4d7b8652200a6b9c705066935ae04a80930b2616746b5885a9ae310d41f44d6f8652212a6b5cd6110b119e633c84509acf025404783e89abf316c2274d598c7e1ea46aac76d0f12180428b4d1181923442363ce350295086e2c982770d8d086610c821b0c31354604582a11d6d351e1fc836507463c641da4d3f87fa34ee1b283a29a6704343484d2f811a0fec3b44d2d855e077473d4d2b83c6036a694c2b50d9d349e07c80491c911f0e3e187a69a4b13cc28d4d2387a60f4461040a981520e8a0b9cc2902e63042690ceb9094d347608080f3184d11961f98465074132a615182a7195134663b387ba9a2f024c15f80da9a2704240868c128d23016c3484d0d80ae00c213dc2a1040e0a2413d4d0788020e7267fc01d00fd33ee2ec82d099d3079408c816299c30734731815099b30adc12c82e299ab1d6c3e587590f0a168c2bb85fd0cad33162488646996b10ec23b84508f9310ec23b865b08a21d043e44145822606ca09fc145003604fa658c44108b90e563b78782871b0e3400f8394995b1e8c33b85e6994f0da41c74c9f8882117a648c73f0eda1454302844e991311042304c6d9b560a6a2bdc7a30f0a15ea1b5c6130a4a148c02b836b071d31ae16e85f898d30e142944c67884e13ba631c45118b71d143dd4c5589f6160a626c3bf0959302e35987ba9813105c5ffc59707b52ff622084ac97f7079c0d94bf783ce00fa5f9c7850f452fae08f81b297cf0afc3674be189f614925eccebb0c7d2eee279857a895310f425446d1857e3ac2355c05d0e4639e47158e7b0d4f002c11d46a1811a0ff43b44695803608aa1a2c32f06891a261e483cd06d20fb22c3c3650a7b0e74232cf2100dd0dce02d846f0f7a377c0a943258076039c03743098a02160a14bc03b073a02a6790806c808b01140544293823239ca0d7c1e5023206ca0c2c2611dbd05a6182814a80f703ec025807a81c70764185814a81c3044c06fc1df0365027e31e8558807f06cc0da8121095900f614482071d2500d601e8035007e027c5fd835b02fe348a050c2e301b210ca04fc16501f60d6c69181791caa32b2035c08900ba0abc0ea8e2c807f00d40b2803d007e01ac04f80e501be028467d837302e239646668f031a4d02860508c4d1d5605ec64440a182d23aac72c8324813f01ac06e803502ca027c0508be719f603842328c4c8143027c035803f006a059401e80a101c60c245f540e380d6037401a81651ca902860b281851bda03740b28e4d008a0a5c07180e10141027e04f81af1bc22f9a0d7c53d013f00d40b2803d013e2f9c6448ded035d027e01f8035007a0d641548165013e37b4149453d807e00f41ac8de1013d14de234815280d700d403586890a6e05fc67d45378d1201ac01a8537006a00fc035868902fe396469345098a123c3229bc17f1e0d0f8e29b853d0c310dce0bd817f192105a61ac82a90da205ec65a406b807e00d40b2806b02d22f9c5f581850613027c0b78f0317c106165f5817917b105a601e80fb007e00d40b28e5502d233ec0bc8c8882d305946f680fb05523ba471280e30612327c0bc8d1c81c730940bc8c5480d700fc1548209006a00f403580e302d22f9c1ac809e82d30614644816b02fa331468b84e51ba101ae01e803f0552082403580e39bc2038c5f3409f8552027a071c35902d22ffa035c03d007e082402e803501c60dcc5f38c0b06b2075c1fa806b17fd0dce01e803502ca37b41b981af19110dce01e8035007e06160b28ded06b20aa414940e382ca301c65d8ded05f2351a01fc035007e2fdc344817f1a41021e1b983710c3100fe01e803502ca03ec72a803e80d7022c155832f1d4100fe01a8ca7007e05e4690403f807a00d40b28ded1a66329c6838207007e) (ReplayFast.packedGroup 6 0x31ee09084ab036d31e607c808298ef05fc072806c98eb010c289837a98e7141c1de858298e325c4110898298bb01440534bdb97b605c463f4c5788f611fc2408b74989f012c726484f81f6213a624c01f074d31162cd85149883081441d44e39a32138a61dc1cd01d61a42619cddf074530c60ed8c0f88de0532603c3e11b76327c1c74c05819e00840d94bdf8a46184c2304bdd8042005c0a1848d027519ce18587ac883b19cc20e4bd58412389a5e9c2a91cf92f3e00883a29783301c1ea8bce937b1c8473c8ddd1cf600240a648d789e6163c28b48c989f21492461c57109f214a22a6c2af1e1515262a6860d0a9122de34e814a9167187432b48ab83a634ca452c2210b3a147244fc013000a14f244dc6290c812196031806110c9226640c8e02910f16540b3429786c20a5a436c06700c601846078be508d63012432c85d10ca05e4434c16f17a12196031885d00c221865ef816b17a921760bf817b02e231ca0a9c2411c72054a3e5ce750f95216e316864090af13e42a548198ace206242ac06500c60d2c18e4853840a1c8c715877b047a0ca42ab484f84ca020a426c01d04a1211634087210746001c036483d8afe16042a2483b8546389a41bc1711e6d20ce334823a9063063c0ae481186c20e8a406c20510130ac411d480598ae1cda401c04b01012006280858a8fdb0b0c78947e386d20f123edc1cf1c811f5e31886608f9f12840d847cd83a604340a9479f80b6076c75b478583b204240b581688ebb0e2c02985288d1f07fc347475b881a15f41ba83c68e9709c41d4858a8e3f1e8c3c285768e071c0c3ad84a68dff1e143ac46898d120fa2374c77f0dd11a3e21484ea8b4b0ea42bb44bf897e239409789bc897f04ac09989448953018c0ae802501b5112e2dd83df8c5e197a1d5c4f30a290bb6318834b0cc509d622084e5095e038464f427383c6345a04cc58d0976026430285ff0aee38a432b40998976163466a8098827b187431f41318c0a112c28d41298a4a148c02b8ca6821f167c04e87a30e620f7a04cc4bb0949021602880ac80fb123c321403580fa01ba00ac015006a21d41948844806b00540878035010a02643208567102d02664228d1101960324314813110da0d4c04c8305013502166e4801510da005401a8871108a344406480bf0032021467b848f10de1f741008e4d096e0eaa042c015100a211408788331a22009400c88690286023c0498085026631d46088c7706060a2c63d835918f1021604780911ba209d201ac8451a2202540128019012220144368dc909161244434813d0fba10ec09681491b1a31c463e84a1096221ba00acd110252021400a8035107237244008095004a0064048848b092204f441b87d7087604b40a48d8d18e231f425084b1107500d6403810f1a22032c06480910952069c01a86430c521bfc1a982ed04e609dc45b84c911ad09ce04980911a0a0c0c68540358122023c622809d004a0064049848b092204f413a84e5006a359c44f88990fc609dc0a48cc2806b006404a8029012602442b98d611c7a00d41c988990fc6052413944a9897e12a413b85a50dfe190c2458e3d0d1d1bfe04a80931cb11a3e688808f004a0064248813d1afe22cc455889b0fd6027409681491821169604a80910962230a25fcd7f0672360c25ac6290cc512a608782eb1a22032c064809306661bfc3a084a906a618a46bf86431166122c24888ab0fd604b46d644a99a9e0c1c66f4015810a04a400a8843102612d425488431c0223642cc881305d6069c5e08e2d11a912d668880cb0192025404780930122229404e84b504ee23546bf88c5034e30c418285011892162c2e08352896b023c0498091188e069c254cd7f1189021600a808511290ebe30d8e5485df0cec10d4085810a21f213ac091011e311464283071c5e31c2139c08f10f206960d28c3f07a230ea0d2c3d307aa33ba087c2ef1c0502163158084813733ac1838d5a8133026446084c11191026625b84c9119d021606680c91afe04a468880bf0052006404886410c860bbc087848f074e393410083af0952052425a8085101e12dc406408583ae025404780850126069c0d2883b0f9e230425f81ed199230cc6668ccb04e609d404c809b06ca391225accc102fe2f72254c7eb096e1fb21d7c09105da0eac38f87ea87570524667817f17c9043e32082ef1afe04a46888091021e202445688ab096e069c176ccc7060e3422087cd11025235fc176864105de190c23a810f110e12dc43f410f8c4e0bac68880cb019202fc047809301220eac1d783071a12354c182827705160a3c6ad88111aae34d41a9810f04c20b8a1d7c43b0c9e02fc04a8093012211c46638ce30e9609dc145828f0f3e20446738cd709e2162c13085ea875731041838c5c85df032c013856704a10bb61758091107a200441b883b034e10f425b84a7198e0c146b9875c8387105c74d4131812a024430784b4825320c409488570262215467b884f10a6193c6b587bb0e8a11dc21d84510266200a098c1311005059e68c84e08263069c42b88311ad6193c4298db51b8104a600a88611a2204a4098848b1b9104c64278803034e20c405f80250032024409886290c8612443ed813d1c9a04b45e9817118e104c643281a7011e024c04888530992343c6278277013a216c71e884c8253)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae675c8b1a9f930c9c4814fc78c3a187c5c64fc5844227927e1c4f30aed3f061368e9104d13efe2a98a0a9f7b187c5ec4fbb86f22c427cecf9d0f69348631184c9087e348432b4fb986f22c225b7c43d087e2dba7dbc4290842036a37fc6ff1b4d248e19489229f6b187c5c34f7b8c963dea653c503194d3ece1bf84609d6b3ad42384fb188fa299a304c609094d3eb60928fac9f5f11d47d6c37708c53eae2ce858f155917862ce87890f6a3a8c3ca877f0bc20a247d14fa98442279a7d3c379161d1d5e21f8757094d1e3617386270f193e962a88e0289c7105c2714aa3954616342c9858f15492df625d84c116f92a3625d8a8c929b12ec260894c9f4713cc2bc4dd78c96375a3abc75708e13b3e1d683d896bf3b3c5af4e5186f239427d0c52300ae08aa7cfc5a11de5198631786609c230ea47084ef18ec61f1c7784f9d8ea6129a778c62309823bc27cdc41716393e6619c84b49f2f1dec2ab4f958c92192c5d74f938b42197a7c8c4f90a4d3e3e00e802f071d38f61948abe9ae3023c04a80bf019a35c26e8cf8f1ba238f458f4c579f1e37447c0894918ae2dba7c7cb17168611e45924f8d874e15227c5c15d06393e262068ef29f0f18845ec4f8586720d727c1c2c906b93e06243847d12653dfe49a84811649359e6b383ea9efb0fac07b84349ef71ed43a98da69ef3217c19387f29eef0da41e34099875a02627bac32b1235249e195892694fb29f42c885930b1a29fa5b3cb670b22164c5404b67955a167c5b347cb898211f43e588b29ee718cc12584f90ac2151a7b8c47508c53ace3198eb29edf102421a4f6d8a96151c7b5c40f074d3d0e260847d19090846108822a96cb19347a143db882e02741ed456d8ada226a555c2211bb129f653e8b650b3e2aaa7b4c369079529f62cb859914f91d5e3a68756974b2d3c2a98b4695472e942cc859515452e965d2859d15553d9e23e8b289ea708847a94dd79bae0eaa7b2c22113b93d8e6ff8f618c0e0bea7afc6330a0a18627aec4c909762e0a7abc6130c1e3d5a491c32b12453d6e2b585229eb308844ed4f57849a153a7a9c79d1bfe1dbc17d8f530a353d5627c855d0a453d4e1bb812508c133063198cc09ea3110402b805308c11d963b2813c9ca30eac3b9ce510ee53d3e21d8b7e9e9b154444d4f4b86f22c327a3c12f08a13bc632b8ef109bd143e2878db29e8710f46af4a538652294a7a0c37919211f6e07687da9e7308847514f3788de30aa799c77b0e453cbe30482fa9d973b2c3b94f1d803a375278cc4c10cad3c4e2b585f89e1b18cc1914f098f761d146ab4f0785ba17da782c42709d53c0e3168ed49dfb109c2734ef5884e17c216fc2df05ae036a779c6290cbd3bc62088ee98b4217c2770c04f01593b760fe84e89dab15bc3204ecf8b1e3b3a768c2c9082217e25afcb5f0b3a166c53e4b5f9546167c5af4ecf8b26164453d4ecb8e8a1152762c41109cd3b0e27c855d0a4938c62028e309d7b10141e34ebb843e376275cc4791651316e62d84549d6304cc6314eaf86f237ca755c4c102cd3a8e32584f30b1e3a866eb85168e3f192c279858f0e3d3a4e20284e69d1f069c4d94e8b8c4613247384e7d8aa626da6b3c3cd080a0fb2270c095006204ec6b3443789c210dc31f444f8aa62d420a0c02d003e0502098c455089e0be40984bbb8b1e2eea229c4530e8a1dca73ac631063d3966317854e86eb0dd41b485229b3f120c6cf4e55820210d2722c40d0b99390e2af8e029c830abc41b48e9826604bc4744e3d88fa2c4a719c0ef1ded38c620685f68d971b2c0cf4e2f826632d2716c7450f5e04f2714c4e709d607f424c4ce180b6338270cc6490f121ea409e4e098b1a2ea2700c483169537de3d4863e91db0ca419588ec9bbf07ac1ae4dd1890611dc596457b8c96163c279857a9b732eb42ca8ba6908b03a44224db581de33ea696c05d1a591196074846486e7076c1b9434585560d126d2c2a31de119d607486749b1b039c71840998b4602623e7c1d70f9d14de0ed85369b0b10ec6c64185820606120b4c1d902d109e615582789b0703b47044d7b81d61f123e0c3f90f81134e0ee84d28f7b017c3de4d0f84aa343a117c057045d0ec61f883b09ae7065c63c4d258b1e34923f6c1e90fd9336607d8cd88f6f03ec3db468d857a1a326b5c3c9078e11046b3c36908c1356e0c68de28537088414d4d57825e36b22b3c5671c051f5e1a587d687370e6c000800d0151354e44f823c99df18542a5430181ce20ca084c36100760c1c677867b0e36392c1ce80bb047d00de1838171021200dc180814b016e02c46a7c23f1c6601b2180c0370d4637747158681047e02cc1804d33860e212268cce3500d9344630b83229a1f01247684d0b84a63862684c361073d1b2e0b086cb034134161448df69067227c4194cef82e201c2675c2050481339e029814299c7338c67385970b2a2d7a673cce3174a166c5b24ce38b1a16442c78b6097a305f45e84cdf963204cc4d947c982661f2266ac37913f933363fb87910fe5332e05d80b9048238e40a84cc9847a1b243668ddd0e4a331e0a880b9074103c610282af048101160788044845f0984290820f045d330e22084ae998318647418ca78a0a00c2642c61d1b4a195a493c927065225ba1d8c36307a20ec263fc2151b7131f615783031cb9) (ReplayFast.packedGroup 6 0x3f54660505181ce17747914eeb9dd63bba827c05508b935a619d82eb0665045e2808d688227044c08b84aea09b16cc184504b8606411a824c09305823ffa823c2af047d411611f8e771a11253e307894e898f0abc2635043880220ca50cc4750aa218f43238a189fef092c1344d15869a198a2b7c56f0c8d33e6273810109d1314e2a98dd69897312c0de81b918a5312e62581bf19f1323e68a85cc990f03f43618029003e036c03f83471fed06ee64381bb191d40fe200903ea083308460c8c230802081481fc361200540f64688221108540ee2ba888aa073036c0138250a06f1af43715035805636ba819c16502b940c62908c04a05f08646d74eeb9dd60b2a816ce6102d140ae2808584a0531af40fa4ddf8672377a813c5990b2a29aa812c0c301ae10ca811c48d03413dde2028f76a02b06cc00d9014a0430bac19a501f865624ea434c17903d62174434501d80ae00c41c18c04a0370c541ae501981fa13aa710c2a71c4236d280bcc1d182e05dc60d5015805a0e42809c2f11ebd3c7e0e68f1f0295403e24684e89e470a841684efb81fa020a77cce731d27006c7544e65842a0af41284e638232398a0afc16102be030c09a4e318206096403f4e2d901a1b343be855490a7214c1ce4d978d560e746bbc00d1acb004c7134d3b88060fdc26f486d89f221b2679c4030b61336e74984ac99730fc420d4c0580ae08ca46dc24d045523362de8546918f10ec23c8e2d08a122f62a98595117335642fe85fb1d4122c6125831c912f14042a348938a020c24343854e8b6f38c42db8582910707dc43dc34906b921de16e856b0be521b62b085248ec7015c63046578ec61f1c26f85d50cad0c06151830090d7077c04881011cc9218e0778f2290bf016477c485187a231d2424c3071bf120661ff8810902b0fcc23588109017024c15e80da8fef0fe469d462b83b63bea068c4fb0b0900de0688893006e0ca442a884888db06cc66140d1806e206444d409b891e372a01bc87b01a200dc04d8883112e0ca442484c108ea019c0328063063a403419c87c30aa2152a070c32710bd034644c8892806f026c441806300c203440ce803701c211b444c87f288db11fc0b540e18c8622e201bc06300c2067401b87e7090e05aa01bc06300c20674033806508fa05ac315886d1aca33cc01b8cb881a3402406888bd0136220c070847d08fe236c03e87f681c3402406888bd0136220c0328063101621b46b28cf308da0c1c3fb88630646301440a861701c221dc68d81a7118d202e80788cc81a3008400b8143201e233444c80d1117222c4092806500c60184194832b10a21f9c18e819f067221ac40581eb1c0e383c35887c681a3403c466889901a2224a236c47f02e233ca068c623110611f40328d6500c633cc0338d9708da336c06880cf0042005c011813b036e059468d8def0d4638ac6fc82811aed403e220900ea023100410290028137026c1948633109137060d38dc08fb30ca419587d89d6b0ba419a40e180c601840ce819f01c212ba66dccdb1c0e0c1c75a48cd9106233426084bb116118ae3fb84c10fcd026e31788830c56236c45c84c10c660344067806500c6217c66d83530135403e60284ae99b7019403183050606336a22ac13308a940360328063201718543068322a013008400b81428cf319e431f4db5854e36d21a2c1d5068936961838da49f87163c7e14fa38b1e3e8a1d5c58f07552bde3248af69603192458050078c5a3682772c2b31dc933262358cc89cb7016c72d49bd80b626f2802c30301e1400e19f8808908b00ec03647b1800a08ea054c16d108a37743d88011000602a2455c0891155129e21f81a7094d400631786629fff04047534ffd83fe0d327fdc48d08bd0d361a7834d01b53fe62468edc9fef0b541ae47c38f8604f27fac32b11e91e3e25d878e9fe7031406385cc9fe31614346854e9a9b023c04a83ea9a9705541914d418c1e18440914d39870a148a680c63304963db227ec4fd0706148a085cd01194635046a68d391a96075c0854fef8c2a1834190487d890221f27aec53f0c313b660ca826c9b2b18cc2a54d9380f209b26a6cd411b2a3532222c441088a06da5bfcf5d16fe2e4a6c4c5b91fd217da14cc27705311ba637485789603193c3258b0095ef19343278af69ad316cc2c24d3d8d1a3faa632cd931b11318604a8ed898b331646b48c65051e34f262ccc5905120a546304c5998b20a2c69c4d958caa352a6c9cd930caa36527f6c60f1ed93fae34385489fd30ad415d85849fcf13ec76185b31a5216127f2c2b50501398e0f2815c97c7015c2914bdb8aba398a0b5cbdb02f605ac5f1469580561a5276cc36900611c46389871085ff0cac48241ab86460bfc18f410b821606ac76c83449fc711bc4554f4f878631525b7cb6f1e9e2dca7f0ce3107913f7e55f8ac509062b327ebc5f91fae17ca7c0c6331faa18627bfcf811efd3f761918fdb823a18627ecca69090629927eac2f11fa93f5e20484309fab0bcc0184b7f89822dfa4acc65b16fd233646688c7096e22f24a7c617063d25364a689590992253a4afc95f096e255a1cdc05f0735351e2508d469fa718b47e84115822a045c30c4fd185e60c7a3c9c5a30f25251e24089469f9f2c7c49e847b16593f365328485121124e658d848512713f2e532847914cd)) (q (ReplayFast.packedGroup 6 0x1004183823f0d921b346ee8725179e053a6dece93080201ec61088110e421c8c6ee8e2b1b7a05947188c1905620c1c73bc241001e053a718c0f91c620bf478e4e3182a207648594dbd84ca31e2669c0f919a636f47248e31184d334e07c8c4f18423a4c0248c1719a6306412e808299a7334c3918e2b101932a66178e9301f2062c6278c212152309c33f8dbd182e020c00d826504ba39cc60e8c1919520bf46698e7719d542a60c590a9109e3072854cc2f08023a4c07c818b189e30841b083a31cf21cdc0f085d901de107c26a82009d273cdc60880f903c2062c0ae801b1b7a39246138e3104ca3072254c1e103163a4c0ae406ba1523cdc60881e101f2062c0ae8e6302c212a400d8c1305fa0aec16382c1058a36f460e8c1f1836306461380ef041201aa854c0d71856119c2378c291822065c0ae801b1b9d214e1b083f30eb6144c60e85dd10a53e5e07c869f1bdb3cdc6084c7581d201ba429d0a907391d6e2448c29099630841b081970aa20fcc6f68c1717f2214c60c82591f220e7447e872306563e5a3a8c4891852132c6108361032e30bc80b85d5183a37b48554489891230841b0875100921d6c61785d521551d6e5fc8c1718420d842a883f31856119c1d1871d0e2e214463a8c25079e1d6c2938b268913012c24483f30742119c61550b584b215223a8c3f3073a122673c87370e4638ac390875101f20fcc615846709ae42c460e863d091205946f68e49182e096460c900521670d6460f50b181de177420f4f279852132c6104e319c623c9c5e150af8afe31fa856c289059d2136426807ea1572fe468390a99e66155278ec2591e3a01fa394c3650f821ca473c8d06a14f05bc6f74c7b85fa0d241ac8c1518f607340b78d130295004e02e86971c4e1cb400983b497ab022c5ea509183a230aa837c17f106e30448378303183e42940449091182542963b48e270cf6001463b50a38116023460d8c25080a345a837c23f1cba392c000906ea143168411b83970cfe152284fd09f0dc236d284fc4011cf23a741ce909d8026202284dcc211eef0f847bb4be781d607445f3509987c2308284bc2030412306c15f82829ddb3bb484ac40318552f9e2eb82a317ce022c0058c1b04760afc36682850e2615cc2d64be78546389c6208209182e2f9c60d509386de1b0a431c8630b5a0f3c2b983c6a12304645fd508f8d0e308a01ac001001600d2846c6871849422604683f11e2936966d28c109e1730440b98f0aa10b1a3460d50179b6a0a9c2ec80ef07e61b8436e86e71cf21c5439d83a10b5e107c2608c2a9f4b307415385d901de1e847bdc7230d06341c003806e9e4f0a9c07790431832176412b8c1700723c9c0374e31854e1764077825d04c6306460b880d1d3a1b841684d6f853217542eb8c27183a0ae43d94cd386c210041d147fb87ee03a42ec87fb00e532ee63f90590fd932ae0a2845e9873244c61ac59f1281242e2ce859b15050a3e2cd890a85170a2c147828918710a2e61a828b19a52f16474894a932b26546558c1b052a325a4cad083178a30740739016921b2434095812f13292436486813311c10f566b78cbb07aa309a6b7c3d707a23092402c0e9100a22d269bc16d02a133f60f0815c99731b0c00f8e3095d70fcc26e841e919301540a148b587a232e244bc9ff09062812448c04b00fd21a62018e1690c316cc44b485d8c92193c5754859964e337c65a48418b36298a41fc85d10d2218240bc5b30be11b661ad88648af30d6c27543378b223dea14cc299210a0cda251c1fd06b90cde41a908905323e9419b85790c9a025400c8093004e024411082330db2045c41084f3102e0ba413b8d3719fa128c31c8db28db3006401382331f4a0a642a882dd1fee35ba2bcc0930b1e167408b883e866f207c14c8fa50032009c2a882dd04663fdc42c4299a11a41f4445889120fa210441a88670aa2232410f90890c9a09dc3da87a30df61dfc36c82990bae15e43038337034e201a456c64f0c9621ca454c8a908f2120c45a48a9915211f4456508d9f4a22442a9888890b30ca442c508b813a04cc0e350899afe21fa62fc43b08f21142623c277012a023c0498091013a317c62383ad034e21ca843c3851a9921be326864f10dd42162a880150052006401384f91d8634041155083851e0a2c64c5081819a00a41d34801812a024c4004e378c2218542a24cf5849609b246ac5950b1a234483e88d4991b18b43224c519c6e320a5f8cc5119ea06f46464bc99d860064013822a978f2f1c5e2cbf1178a0a245e44bf185160a3c5f84cef8c2233ba5fccc170a2630820f9c0bf03e52fbe73c839c8a97092c2a58615063d2f1e5e38bef052a2fe282cc62f0a0241627d2cfa5112941fe22384ac876f0edc256507d812602546b0507b88ea372a78fc3071e3d41e626d81d103e941de207869ea0eb081411e4f659eca28d2839c1270cd541c609989b0a0df19ec036506d9e4201c2835c1331371375e2c78dd69c032cf47008b18a0d32c642a98b1ca0cf04bc4df42d785ae091c1365065890a25424afc5bf0be525364a6895f12c138860778e20a0c70ba413b8336a0c31894324833b1b01417e28085c10b09045608a8030a0bb0c7c19181e91fba057282dcc911bed41662e085449e5300747945057809a02b282ac5c10fad414e2e08ef29983) (ReplayFast.packedGroup 6 0x97460b8c1d185a0a6438c80db18461d442048c2710a7214c2448f268ea330bc3a885d7184e37342028c2b1852309431e84670fee3ccc2ac4ded8586078c03080190092012c60b8c211bda096412e8c1d185a1c64611836110a6309c86ccfff185e175c8554ded9bda30b429a85331846053c6174ded809601242a8885197f23e44503471980c203e40f182990586036c2038c27081e30bc2ea840b184a30ac1f7855106b230742fa80ef0e3230a426583e71a462c3a38cc4d7083e1cdc3bc809e87630ec46e9470b8baa027a2d3c1d9054a1c2c5e180e7106e05c460c8e6b0e1e1b941a182d10d1a306c0458e6d0b4e37b2385c2a50592076407c819709963a4472680831856308460b801f0e321c2c1a18655185e14c42a082688e333a7438c80f118321a1c361825d184a309c616836310a14126235817502a114de20780f900c2024c13982c1183e036c34f82af03be3044615830b1a2614dc3518e2b19d63e5e3678c168a6f14dc6148dcf9b9e007c7b5427b81f2371460b90051d3a1b843648ddd0d8a39fc1328c1d06060abc0a78c2f04f6306c04982c12092035c0ef81e11f2e437460950498582024c07c80612092309c85480da84f7053c07c8dc5182e15445da828904f60b34165858d01de361a6e9c0f91b8a305c03081e304e6306c6e98265183a0a2486c8c23029e30bc1638c0701b601ac41c50d980c203e41398c1b1b8a305c6e98265183a0aa4102823721d609043628e7f04f614c461785752119374e03080f903c6371460b8237112201fc00c801f01b60b1c61783a720810ec61d88c4f8a6a30621d8c40b184a101c61383ef0a6230bc1d884bd983a01ec13290d887630ac407c8dc5182e081411b805d184a02346158c2701de17646278c211a4643ac12086c50d9a3a74393873b1cf60ec425e8dd2989f305c102823701f2313c0c590eb18220904715879ea1d70bf407c8c19060e04d66088e73031604d284cd0990865439e32a8c2aa17b076402d830b02a639ec74b8e9d1b79054e004800b02a53a7e045820910753a3618587cd848238e43e64e338bb238ca674c435184d19f60e681cf06d3304418a8c1e859f022c2a08c2300be14cc61680dd018e030c06280bf06d22f0c07e80f921ae309c60a8c1d07e6177415082891d1a0b3c373873b217a2bac6144369840e087c2a08c230a6630b406e80c7007201bc2c3867b0cfa1a0c6128e9f19d21b043728c1d05420a2413d8225059e15cc5fc85dd06d2309c1f083c699d3040c6138ce907e60fdc6118ded8a8230ba674c0ff182a040c61380dd018600e404590e71846119467482ab055a307c61785390a7e37b4874c31502c63f6e08d8fda99d3016470b87691822072c0e78c13183e0c5467450e78206309c063803918ea087c33d86831c961dec8728c190a8214d46178c2d0baa15547988bf8a1cb081c154823aa1c705940b6815b182143862378e76a1bf1c6c2a083a1184543763e68c10a1b715cc14150d987ce348c4fe50d780c203ec06d50a785fa0c548538c10a1ab02248664f2180d203fc0cc8e8302ca040c61380dd018e434c7988c231e423bfa869c103184e03fc60a80dd1842348c42286850e761064868c4db1855433e0e782a50ed142fe1ce8f219e4201ca857c315183e0b14189831b1d0605540ab806305fa025420680db01ba42fc614818d182a433c8578c1aa19f073c04582ab0d261c346fd90cd8366304a865c57f0505432604582ab1cf542fe06e809502ca42fc34086f904fa14cc61650c78cf6392c11f4e83a1862f0c05a80bb07de05947418d4f85fa3cc41d38c210c66021c01d83131a9e3062861c18f218543161ff83fb218d3c6e15182a9183a3c6c60d50c3831643148618c26a18f423461150c587ea30aa861c1a102ae018c1f78c871d07301c6114d0d9d06343285fc0651dde01b460b8033041a00ec0188e83184142f60e481cd03963044609818f023205724f4c0ed00be0fc404689e9183a32a485e8befa12239ea4f4c0ed06ca0fc403d8d23109e42fc0e68c11031e30a44f48bef0e6d430618a8c18a17f01ec61080fb04ca03b41b2805f07e202341ce8e790e6e39ec45a829f0b9e0b8a85ec3f121730d945f74ca985460a9c6548c18a153081415183f300be03bc063840d1856309404690a9182a074426d87691cf61cd473c90b8a17705940fa50b987e610643fb8d2308de119c62790b79822063c61450a9811a0fcc02f90a90e4639e47158e7b0482076c0eb82fd18220a4c60950a986ca0e72749c0390b0d39de0b18c10999733fc063802f074d331e73b8c1902ea332c66382a1054e306c61787f7215e3092665cccb0e41331e73b8c1902ea3a4c5e180e71dde19ec34e8cc69d2705d474983f301de0e8c0068ce1182a334c2448c2c9d27309c1af8c0787fe30aa1afc4751022308402587f7074630941af8c069cef05d4151830719d61b24665cddd215120566698c1901f235cc4488c2918420a8c0ba83071996305c33f8c27102a1c843918ddd1c5639da6dec00f0481332e1838175040a33ac66586cd0e4a2042669c14f195314cc617414f8b423a4c6548c111b7a30746698165029e306412e8e930b4232a46088dbd183a334c0b2814f1832100407c8891184220443908ddd21520bf41828c1f05862132854c1511c63076c615414f854e))) (q (q (ReplayFast.packedGroup 6 0x96480b8c1c829f081411e814f0d9108de0218c1502de0734615846f02a21a9439283a08417010c60a81cd1c263084615836108de30cc0a842078a5e0c5c187861900f630841b08c07008630544f48c25073a1c846ee8c7a829f010c60a816f039a053a0cbc305040a0abc120818b8d923a746ee8e7b0012052a0a7cddd1e6e054207cc5ef19b101ae12c835c808701ac616800f0e32307c0a78c23032e095460b8853184e010c0c58bf901f230a46e6801b0a5639cc5638135860a304207cc00f031630840a78c2300861c6460f80f9026a0c14103418b801e065c12c8c1d04aa305c0a78c230e32307c26582371852062c608830508d6331a021c14f184601ac6168c2b0086132c6148c8d0c7a119c5964043801e065c123814f184601ac6168255182e214c6138259183a0a640308c2106c2010c60881e121b1010e007819704aa305c6108043029e308c1b0806b185a2fe44298c2718560ffc38c8c1f03ba0bf412c8c1d054a03e4103846f18520e8c272871d0e421c5c386837b06860f3c32a8431081230ba0cbc00f0e32307c0cb8ef918220c144f5419780d630b46b98c290c7a053c6118489184e384c610800f0e32307c17e819717f2081c608831b0c8a3e44520420783b211ac82486a50e4a2064615419785fa053c611806b185a35cc614800f0e32307c024820d1d5208c4608850b03b24124351877b047d058634c8c16829f003c0358c2d053203e40a781e1031608dc6108161183a096415b8f0f1ae61ecc2058c2907ce0f5450c416181f201ac6168299001e053c0cb8c2f031608dc38c8c1f0bae082c1038160841730b461785d7054a0b2461083ef080e102c6158c270bea30941f383d503ba02344508e32840f003c12a8c170e32307c15281e100d630b414c80f900c2036c405824718360a4c144820718260b343388278832f0b1483b41618952053e615814f0a82003a0a7c00f0e32307c60881d900d630b461782b30caa100c0a78259183a0c142eb83430e2216ba0a7cc2f001e1c6460f8655182235cc6148469001e1c642a186671461003e0cb814f1852003c6e78c22801f053c6148c2b099630840cb8c1900d630b414c80f900c20d841ff839d0e4639e4715873717a6306c160800f1822078434f8fff081a309c612875b183a03bc2ee88b4801f30640a78c29099630841b08c2b07fe0e743918e2b0e423774183823d001e18aa0a7c197183201ac616829901f201841058c2104f6309c204814f18460d840b08c1b04e60b0460f869f185630441ff830b098d058660c806b185a053c611819704f6309c1058c21053203e403083b101aa0b1c15d8c1f183a0df425c8c1102c2398c17e8f35182512e61858df90d9a1c942358d088763306410482a908120ec47ff427b832e30640358c2d053203e403084891846103c29b8c1b0552082413d80db07631a7c0f181df182230ac60f8c1308d23a3213dc197183201ac61682c70576307c60e80ef0bba0c0c3e28de71bf1053e0cb840f029e01ac616829901f209ec608818b0d3e3a4415d826884f701ac616820b01f209ec7488bf91f2205d449b427b9832065c29b8c1b081e01ac616829902ca0df460e84b90576304c0ef90d68417065c0358c2d0416309c2448c2306ce3daa105c06b185a08dc31e818b182211d432386d7184611ac596419780d630b40cb84cb185208dc31e8c19031630441838165185e082c60b8205101a1b343be8cc90ab2308c2ea836704f508de0258f2a8417065c2658c2900d630b460c8c2f0562053c12f8c1d0bae082a0cbc06b185a306461782b1029e0ec40cb8c29046e097c60e820b8c7a15643bb8e4b0e2a412c11d8c1f212e15cc7764197985e0ec40358c2d183208dc0cb820a876330840358c2d1832053c2e785d50bae309c60e825f182e2fe440686cd0e4a1df411f8c2909ca30ac35684031db6308a11fc63d0aad053e60c80f9029e30bc04183b1183a01ac61682b1032e062c6148c110c7a0c1c11f86cd0efa169c709870b184d169e2ab8dc717f10ec60358c2d0562175c6b98c2918f2062c608863d060e08fc366877d0ab108de60b8bf91c59053e60c80f9029e30746b98c29046e308c29b8c1b01060df610482a300d630b40b2818b18220c1c12086c90df209f211bc06b185a35cc61482a30912309c7098c21046e062c608846b060e411211bc06b185a35cc6148489184e384c6108361054603e47248d270066305c5fc820506f9053e07c814f032e020a0a7cc19029e0d641d8414f80d630a4616864706b2307c181863d13dd01ae07c82371846053c6e98c2f183e01ac60e82650bd50ec6254831c846f313c11b8531185d08de07c8dc5182e08dc1d88c1f200a1b246ee8265183a0c0c3548c110b4e205461446a981f2371460b82370762307c8028e9d0dc2099460e8db5184e101c0f0818b0d51205660f817503b205442348c2a846f0ec460f823701f2020c0c58c11063a0c2c4f5427b8d86309a035ccd3183209ec60380f9112230846698c19029e30bc654806b102220543918c111c5637b26e9c14f185e1c6460c8f2704c6099460b8c1d1ba610248548c269e4f053c6178c0700d61c6460c80f91122308440887231c560d6460e82a3102a30446f6cef903160bf4693875199d6305a38cc0f91bda01fc6f682c303c603e4030825504b2) (ReplayFast.packedGroup 6 0x72433386e10dc63a6435e82791786010c60a81f50b4e02bc61145a780860b24363835c815f1354067825d185a191438a85410b4e30bc0578c1103d2307c615865508060a9c2d746678592033c33386d318461c4429a826e8e23095c2a08c2d073e30ba369c667178609e474c80590c8a1a740e486c7183e0a9461583ff1cf6003485f46678c8a1a7406780d50086097412a8c15185a305c1cf8c2f0cce306c10a85411846017c3638c1f050615fc612808d07f2433a363c1c903d2079c6088d13181e30aa322c0cf039219ec35b86dd04f22f0c0218259182a307407581f509aa1912333c2a1051235b2322c0cf04ba30b412c8c1d00863054075839f185e035412285410a7e308c2d38d7b1e46307c60d81e903ce0a0c41e8c11182630ac2b98c2508de351a2d3c0d70186173c2ee8ce8847f2fe411f439f854e1c4213cc0cf04f230741298c17007201c2148cc23182215040578c2e84f3039c039420b83c2077c6088def1825053607382a51dd60a2484240cf829a033c5e187a102ae030c04140cf829a078460a817f019e05340f08c1501ca016461581e9183e072406180d500da1a043418e990d7a1be4372820b04a239941068c1b182e34148648c1d08060fd41718c2f0bda309a105c14d03c2305461581c905fa055c47b832d03ea130417682fe819f053406a80cf019200e401d8c1718420834128863306260564686414d829a030c13c8717041509e661687a105fa010c60a8279185e30440e4846b183a03ac15385d702de19140a882d10dca1a8a105c7a104f230bc60885350416308a13ccc1104f20e7c14883b182e22f0a148cc11008605bc60a42798186007403f814d98222f0c13c814d182109e60b88c1503c6307c61581df1826035413c8251073e0bf46178def07621a8a13ccc1503c6307c0ef8d1318262ed4101820d042a305c60d832f12ea071c35a8651052209e481686d2829b2f0c072816d0cce30bc1cf820d042a305c60d803900da19ec341869d0dca053460f839b1a0a1c620a6c1c903ce169c689814c8ccf2f0c0b680e50392425433386c70002000c01c8e5b182e0a9c1568819983a34a460d46c782da199c07281c9103201b400486c690331d6c02c81c901ca199c6bc8e1f18260acc0f38c1e902b00e460b46458c8a1f1606b80c3189201fa3d0c0c301aa213238bc1650105082e20080c31122308417e8043182a1c5c1058c268e2f10041b080ed0e2e0e7460f872103ce3774689879f8c5630aa1cfc5330a82308c47880d504a2055c6088f3701aa09440ab8c1105fa07240a886a51bba1c94340879f178601c4003839e8f3f0354128846b11051c66616871918391dde3af87208eb705fc60a81e10e0f05c4608429382fe3052086c46f074102be05781e303ce30546098c2b052602240b68671178502be0e48c1f056602bc021825d04b230546168c1d0bae03ac18282d10dba1c1c1be40af983e2f0c0868089000200240578c1303be30540b6806d0e1719ec34e8168821b2f0c0b88bc3183e0acc3858c1503be304c61584030eb600e460b8253021a039c60e475b9856195420181df1a26304c159805b0392387c0738c1d060a05a4351870f068a306c10a8fe48e1707ac1cd8c2d04b60d72149c1e7182630ac04482930ce3100c12e8259185a307415385d701d61e843cf42939856100c0f38c130112072406b8bc301ca09cc7f1870b184509ce15382730525199e17e80c301aa0944732820d1836305c04582ad0e5e19c43338bc28e5f0c1460f4719818617aa38bc1c90566100479b89bd19c214de00683a28737307c1828717185e2f0c07281c90736305c01c806d0cf61a7461585371a6d0e6e38b8c2f1786307c2a08c23073630aa293cbc3183e0a940728527182e00e47758289183608542a08283184615fc2c38c248e2f2f0c1398c1f060a307c615865501ca0724735870f06850e6e07281c90186035423783ff073602a415982a5184e30bc60e85ed04a60b8a388c5d705a1149e0f58d0b06b90436086808903920c1472d427381ae030c0678551178602cc15682b3054e306c60f8c1d04e607a40f38c151822344c615816d1a52305c01c806d0cf61a746188c23033214ec798852717f224da385c0891e4a00ec356cf3118411aa62ba909318491a7e15883ef080e102c2d78c2b184e30940749089098a107a33ed06d074119c60f18c1510d230aa333c24519fd191679b8c228b57085460d82ad185e169e615853788de150461144cb855a0b3c61744c783d2058a25cc0b3098e12e460e44c786ca02ec1ce87250d0a0e5c0598551054201cc60d817119763042244c2990912307c05d80b3053e15440818f0f0f6610146118c2506ca11ac5e184a90973342c7498c1689530c546088171217d122615282b3183a30bc08184091e1d11ae07d825900fe30b4024804b1f22012c0248bf904b2281a234cc2707bb1b0c61143b18e1e3b9207cc3b101f2309a1d8c07b1842010c60a8315183e19f417e85350a66308c61783f306c20acc1ce87210e1a0df6873834286f70fcc01c8c750d0a1cec341877b0cf61c5438d80e906f630bc2ea8d07083e106c2aa84651dfe0d842cd83dd0e5e30ac3bf84c10b5616bc1568bba86f700e463a867b0e36103477f8c24859b03a40bf9078852730b412d8c1c84f730841b090aa848f)) (q (ReplayFast.packedGroup 6 0x1b8e015800f1cee0fdc074802f00b638c43718c19042a14d460d8c2d01160ab42ea8eb70ed21d8439a85ad0ae615d4612840b078e0f3c20d46e39c6203a410180270046003c15886e30116023460d8c25056a083c2058c1721ae036c5e180ff182a08ec0b68e4b0cf63bba371c2b100b60fdc07482031cf63a7418382408da70bc47ab8f5e8d8f0ac423787cc8d83016c02e90c118211abe1fb840107fa309c6118c25012a1eca351c00f04b630b414c86c105b63c3a008c1d900b603a433d871b001200443b482af054a306460e86a30d5e2f0a360c40f06f6308a357c5410f4a308a351c53308d51a66074806c87bb14d4616439b83b2016c0748001000e000c0a586a51cc21c943d28c230a8230bc1b8c3f7056639ea1a1c08b01d20c0c6fc8e9d05eb34b46154185856a0612166c043182a30a426e8411047e30740e884ed07ea03a42a08c19110a310213cc541183108fe207800f0576435c00c82990f6e30b211bcc19040a308c40486cd0e4a08dc615846708de42da11bc401074108960818265001e01840f9820b185e01fc00f807b184219fc60b82251832081481f83dc844b003c030810304ca07cc1058c2f1856100c78e853505fa03e461182371821082e15d8ea683cb1b3472587250cf60e7400380708393099485a415f8802017c156808b02be07740a8c151183d057e20082ad011603a4336415181d20d6460a81d11c7e0b32071c2c306b902be5ea8c1a8153003c14f82a721ae3072007c151184e003c1f88c250152423a007c151184e03a40078c1501c6307c0f48c1102de30ac26d81e71a2602bc78f8c1881c7054461380e901c62f0c0af800f182a02a461180af183201740e480d701860abc34986bd1856136c0fa816504160e9a0f1c30b1cb9057e0548c2301ae0234612836f074d038e0078c1502a2309c07480af1832057c04480010012304c0f281e71822307c0b68d1901c5057e0a88c2701d202bc60c81c91e2a0abc60f81e903ce09e46088c1301e301cc33d869d1e91003e0a88c2701d202bc60c81c9001e07840f18bc31822390460f40e981d203b42d340a9815e30640548c1103d2307c1578151184e078460a80ed01e22f0c1f9883281e302bc60c805d02a2309c0548c1103c2305407683f303ca304c04481c903d2307c1578e7b1d3a08940c780f105fa057a112c151184e02a460881e1182a30ac26d8c29029f13b42338b2481533cdc05440f1815e30640618e9101e2305a054c151184e089460a80ed07e608fc60f81e7182602a40b788aa815302bc60c82a3183a05446138225182a0fcc07680a9178602bc60c8dc7182e0c1c0a7423f82a2309c1128c1507e603b40578c19055e42f2112c151184e0fcc0578c19001e077c0f18bc3182630ac60f80e908de1efa105c01f1c9905460a88225183a082c5e180af1832371c60b9005040a307c0f48c11060e08f20a8c20b1786010c60a80af183207243648ddd0e1a08fc608816f1e920c1c6158c13029605440f3810708de307c18e8c23055e1b0c1a1802f06e2195417a83e3185d08fe0f48c1f073608fc614439b815e30640f48c1f03ca304c1058bc3018603540c78e4d0dbe007413ec281183508fe36486f90d9a0e6c616820b178602bc60c823f1e5a0594181827c847f082c5e18225183a371c3be839b047e30b2112c20b178602bc60c80d701861a6421a84d5044a1a8c357904b183d1abe0b284d50086305407580af183207a40f38c111a263c7a351c1650086305407581c920521b22112c0d701861a6481280af18320a8c1cd8c2d04162f0c06a8f2d1c9a3a445fc801d003e00cc60b820504761b1436082250512306c14183eb0afe3e3234cc5cf015e082c5e1839b0d461a6416482688d47010c60a80eb015e306415181c901863a440b282d10dc21b8c7308e9d0d7a07d461584d91852063c60883071b7a052a34cc39b185a082c5e180c31c26191634c88508737082c5e18043182a02bc60c8645183a0a8c075839a8c8b030c06a82651dbd0e6e1058bc30cfe305c0218c15015e30641cd816f182207a40f286a3183e304c6158e9d01120a44696439b815e306461582910c8a02240048c1303ca079c6088c1f07360c2c71c80af1832082c5e1867f0ea119161058bc30cfe305c0578c1900ba07243498eb71bba38ac351864518211a8e0578c1903d2307c1818cea8c8b082c5e1867f182e02bc60c805d03920e6c68981e7032e307a1cdc0af18320724357429188060ffc61782738a62308a105c0af183209cc0728c1503c2078c6088c1f06161d6c10586a31c56411a139c0cf015e30640e482731846365c1578c1f04f21b1c71a807284e71d6c139427983c607a460a816d182109ce3438c25011a02bc60c8c2b019e07241398eef00da305c0028e2710760aa440c4273811a02bc60c867b1d321a746968c1f03d2079c6088f491825033e8628c2a815f02bc0678c15008607843838bc2819f02bc06781eb04e62f0c12c816f182207a41ae427382fe02be06781c90c8a1a740578c1d04b609646168bc30522016413c8c1f18561a0474c86bd0da6305407281f507360b3426a8c11184e079460980890e2217b46178273080639ea388c0d7018610d2369c1e1026a082a057c0af0ccf03ac07385a7982a010c5e142918c8a1a7406781e90d8e0a42057c6450d3a) (ReplayFast.packedGroup 6 0x1c0758bc300b21004349870d21ce0d02075c01301ce306416180431f05039e016846900ba199c05780130232304c04480071d6e38ac0738c1f015e0464609808918f9039e15f8c1b04122022057c119040e304a009c02d01ce004c1d38c22802703ac61280af185e0094010800f01ce036c06e8013183e0c5c60c805d0232304c044811d000e00b420081d7182a072c75b8e5d0ec216a417e85730b62194c1a940eb815e30bc0128021001e039c06d80dd062e306402e811918260224003802b07fa03ac32981ad1846075c60a81cb1d6e2f543b08c1b21b616c20ebc0dd0086410c5e141ad81ce1a6a075c0af185e0ff40128021001e039c06d80dd0026307c18b8c190232304c00381ac815f003c08d811d0026307c0f780eb184a02bc1f181d7184503ae2be80eb0c3107be05780e7023a046c08c802d07c6308c0eb85a91849075e0128021001e039c06d80dd0026307c18b8c190232304c00383f9035b30ac04481d71cba0bf41a940af804a008400780e701b603740098c1f062e306408c8c13023a046c003802d0056197430c8c2b03ae06b461283fb0a020a0c05741ad8afa16a2075c65d06320d4a073c0e7035a306c1f783171832046460980071856075c5ea40e78026307c18b84cf01d62f0c07380e5183a07561ac8c1481d703a46138407008630540758c1d044a15220d6c1191826081c1f783171832017408c8c130112001c75b8e7b0d2e38ac73c872d035a30bc0ea840b184642741f7839c83ab04646098089000e0fbc18b8c1900ba1a5c39681ad00560a0c61283ef0112001c02e86970e5a15cc62a81d5094230aa0eac3ef005a006c1da83b306c60f3c1c88c20835b0fbc015840f081a308c6158c2509420d943d04013862e306402e8119182602240038107005607540d684cf0a76394c00983ef081e103434b8c231856309439684a10f9e0d9419781ef0769004e29d8e53035a133c08c8c1303aa0c5c60c8089023a046c003802b07c6308c3958c1b050615cc2bf8c2b184a0ffc25080128e5707540038107005a08241978bd517a606c41fc86c5093e309473f83cd0ae609fa2d4c4af079914ee08d811d035a046460981d50112001c18b8c1900ba133c34986c900560f8c61183f9184a2f4c269d0cb1835133e0108025001e037407480db0812309a0d6c11918260754003810700420094015800f185e14ec06e80e901b6309c2038405184630ac61286550942134c2338c29035a1e2c3958cf30f8207be2b98283183506b60748c271856101461284a1016a394c3af81ad099e13540f78d5b1829134e69f877709a514ee61783171832017408c802d0b5218cc29d84690ae630bc60981d50112001c75b876121ce16c229dc11918260c5c60c800700560a0c60d83030a7516a661781191826075418b8c19023a046c003802b0c3214041418c1b17aa00b4234c3f7080211a229dc1d500ba02241978df915761b2474e870d1cf616a41a243178232304c044811d0236001c18b82fd06360c5430c8c1f03aa14ec611805f04961d442808c2f18fe100460d832f0f4a1efe75b870f1bf51e9663f8c1b0042009400780dd01d2036c6138405184a15d44fb475b8802091c3368bc28a770c5c08d811d063614ec30c4317823a046c18b872998461c7629d85430c310c5e08e811b00561d4461782510232304c00383170e3a081c3ad471d880200ac0748c27080a3094615836509420e74394871d18361c9c3d0d0db07691d6e3a881c9178630bc20080890cd90726617840100be0e5c04480430392097460a8c1d185a072c0758eb70e331b941cf4317823a046c0158751185e09440108025001e036c18b8bc3048e03f46134317804a008400780db01ba047408d8751185e100408c8c130112001c336820783ae30aa003c719040e30bc0038c11023604743a84007804a0a7c010800f000e081c617802b0e320c5c2e180db0a6630b42d982510eb6308c08387a10f4a2f0c0b887b7986230aa3d2c04304b203f403c8c15183a309c0b785dd12751e863ad8c2301761a94392810d185516066138d1d01fa30545e1816d00e50c5e1038c2f0eb6308c38c80bb020e0bf41798751023a3044615862b0d4a1c940864207800e168418482a7183a0ab460d82b3183e16843ad8c23000e1c6414f80250056003c10382511a16072412d8c17178630b482c883d09121b446a08c2705b60dec5d94207800e0ab460d8581054e30741598c1f0b421d6c6118719017602dc059810705fa0c5418b8c110a8a1e845e18225040e309a3d0c171052e052c6108ddd045e1a047778c168eb71d6c612840b0d351d6e1d480070e32150418440078e32001c61782ad055731fc60d4007800e17242068c251856103c6118719053e041c015800f0506306c1558c1f06a61fb417e82cf86e63042003c719017602cc14f802d00360084012802b001e036c1418c1b05420aac60e8c1f21ae03fc5e18c150a7215041678c23182e342c17e8f81062a12a40bf81211822001c6bc8c128ea314e47ae471998320abc60f82a9206a306a38bc2b1185e003c2048f1a8d3f0ac411d86cd0e761c4c34f401d8b42080c017802b003a003c282871705fa18cc1268547183205743db82b1048205945e18e4b0cf61b0c61380e9108a3bbc6108c170a423ca434383e88e2f00ac388c00f02c5))))) (q (q (q (ReplayFast.packedGroup 6 0xaec61782b518362f4c725867b0d9a1df415c8c1f01ca30540f7820702ca063461481b70c7a155c038850b044600cc60b801d0461081e003800f02b907be6088667183a0adc60c82b518362f4c725867b0d92377415c8c1f02e205a40ebc00300e106de0a98c190cce3074031904b0d9a1c9416a81b1801e03740748c270532199c60e820b185e1ecc06d8c23080a341c1b28c2482a70a643338c1d01d2309c05980dd001e019415b8f0f04161ecc2028c2f1856308c612865506ca341c391876119e615cc2ba8c1b042a0a0a04fc2b704a20c546088171013e308c007836102a630bc357829701ca07520a9c065001e14cc61681530532041c613415381d20fcc254409f856e094418a8c11061e18cc17e8065000e003c2a08535010e1c746178c2d08d61abc14c8d6f17861ecc0188171184e00cc07486991af21a0c3428c130ef61cec04f8555083630a428583cf02a630841ea840b09560f120a9c4570719048609081358a6a308a091cbfb182504861fe83650e360e7208dc1b71825046600780650d061b9414c80db1e1e0b1460e8c2f0cce0e7a083c1030415039e04a8299184a30b41fc8272815f0b141638c190ce6307a003c1191846301c0038c2a802705c403940078232308c0098c11005611bc0738c19015e0b0c09182fd04a2001c3338c1d1a16096460b8bc3007205c433e40078236304c057812305fa00ac0738c190586048408f8751026a306c0458c2f04a2004c60881db0232308c237805b000e041c01086910d2e1d6c3928c270f7a30940b7886b182904d61ef86d08247039c60c80af0586004c60881db0232308c2378007020e18ac3528725024604d2057c0e71832307c05781530cce307415b812282a7307c08c8c23020e004c60880af0c561a9439281db08de001c09ac5371d2d039e09a81b1183a046461180e7002630440ed846f000e041c09181531d2d039e08c8c230026304408382b50572306c60f830b01ce18aa0e4d0b3182906c633380131822076c08c8c2308de001c3558d770745046e08c8c230026304402d80070112074c08d8c19036230743338c2b08de0ffc34b87251aca0e8a0d8c1b1185e046c60c80131822074c0038025001e0aec26781c921ae20dc5e141c9836230bc0098c1103a6022408c8c2300b6001c1f7840d0d2e3094615872506ca11bc1d141b1823630640098c1103a604646118007080207240f78c1d0cce06c418581d7183d07be0e481191846046c60c801318220ad415c8c1b183e082418586c71855072608d8c19002630440e48307024507260098c110236306418381b18232308c20080131822074c00380890236397460c41238232308c0098c11020e0084012800f01ba03a406d8c27080a30ac1b98c248237068c08c8c230056048c16181b103de307408d825105fa301c0098c1103a6022400381071cb639b40b785a68237068c09182c30362004c60881d301120464611805b000e081c617811b0392100412b8bc30ed2305c33d81711ddd081e1038c270346048c16181b10026304408c8c23020e0084012800f08123ffc06d8c150b0203f433d8bc30d3a05b43db420783de30740d18123058606c40098c1103a6022408c8c2300b6001c1f9875b1d6e30bc3728533185a177416841ef8346048c16181b1002630440e980890232308c003802b03de309c1038dd51a161d6c12c8c17185e1a8c5e142078112004c60881d3000e068c09182c30362016c08c8c2303de309c1f986931bba429c0ea41ef8346048c16181b10112046461180131822001c0108025001e040c10580db1856046c1f78fe3044a0d6441f41b18232308c0098c11020e0084012802b001e03740748667099e036c6138c1d0236101412d8dd51856309417e83728247004c0d18d410056048c61681b10cce307412d8dd505e60c820d8c0131822307c0918c2d0a6630bc057805b0232308c20081d3000e022475b870f036200ac13e8013182202240e9800700b61efa0d8c2bd1836439c1a24123983e068c08c8c23002630440108025001e154408d82c5099e048c1f783f301b6309c68e8581020603f460a867b183a2f0c34e823902da0bf42934123802604640d1855102360b142678c1103a60224611805b000e041c3498ddd015e1e7a08dcd411c6e151430981228233046408d80af183d046e0d88c190a82046c124854302320bf4007865f06a504d600983071821046e08c8013182204d408d41d785720afc60e8c1b0cce2f5209ac13502320bf40098c1100b600ac2a085351baa39941288c2f185a307460d82c30bae199c60f81d91aa2072e3728f228363004c6088307023106b63338e9e826b00b41f783a6823b307c68b8c1a82370c1c60c41198d3630ac0098c1107de076c2038c2701d2041c003840b184a023472d8165018e006c72683b081d701bc0028240806b00d472e40e79c7237e2057c1350027004c0578c2f058a30641608c1b04120aec60e8667058e307c06c81191826047408d800707c6308c3958ed7047502be00980e7183a0ae415a82b7183e306c60c80af0d8a1c02057c1191826004c0738c1d0572307c15a8c1b065e0adc60c8209015e03640038107005a39fc723827f036215cc2ba849f079a3092073c11d0236039c60c87290232304c00980e718320b0c60f82bd18360cbc05786670112) (q (ReplayFast.packedGroup 6 0xb1416082c71832306c60f808b0412073c603883a817b02f4611807b184e016c6168043182a175c153819704f63cb40b28c2b03a2062c81b8256832f01ec61382552142306205ec4d51846065c608807b184e03f402d8c2d053201840078c07017a022c0468c1b184a101406d880b0582152205ec043182a02f460f82a500be03f4333805b185a433c36e818b073e173c7b78c2e817b017c07e866700b630b414c8043182a018400790a3017a30bc2eb82a70802062c36e90910ed1065e164804306ba010c60a81cd00f6309c07e866700c2003c851819718321c5c1838c071cb9065e007806101fa428c02d8c2d0532010c60a82c301b630ac2048671185d01ee0218c1500f630640cb8c11039a05bc02d8c2d0bba199c0218c15046207d435f86e51e4635ec0db8c1a832f081c1188043182a01ec60c8255182e016c61685dd0cce063c614863d032e308c57587370e721de4372855b04420b4a0cbc4110086305461584ed07ea0744166888511023884617407b80b630b42ee8007001e0a8c03d8c110462062c373873b2162058c861815c8317199c168408385460fcc85887371cf23a7428f407b8546199c0218c15039a01ec61183f31b2d01ee0218c15039a0a8c02e805b185a1774333807b1d2a0fc4846407b811a423202dc043182a01ec608805b039a065c61380e90106099412e8263183a306460b816f19520c1c67586c91d3a38ac6ee86bd0dc2052c12b82d10012105475b4083831630bc1398043182a01ec608816f00f6304479b8043182a01ec6088197184e03a40418c1d19520fcc0e689bd03e62f3c61d41f381063074654807b1822065c61383f3008630540e680e9137a14da0c5c197184e020c60e8043182a01ec60881cd02de30ac26d82570d7e1b946da4083808630540f98197184e03a403d8c11039a016c07d8223185e0fdc6e3808302de305c0cd820b184614d460c83070562062c675420b832e309c1cb820b046d088e0cb8c2700863054007823f01f2308c4f48c24832f065c1128c1c832f15440518c2f00f630440218c1501fa05bc61584030cfe305c0e6805b00c2003c3338ca9044609f412e8c19060e33ac0cb8e9d183e428c73d427d81fa01fc00f86c2844732a43338551014630bc03d8c11008630540b78c2b08060734611822308de012c4de88111841095e33381f4844715440518c2f0cfe305c07e8e4d00fe097411b414f8086424460a40f9881a0aec86b407b8086001c007815d031e30a4111807b1846309c118814f185501ee1118c23000e003c0b190c3031e30a40b28043182a30ac0e884d908ce01ec60e866703ea1aec73c835e80f715440518c2f0cfe305c03d80f92081088e003800f02c6010c60a80610d0e30ac0e88223184e101c6434223984a104425e823119520b240218c1501d2001c00782231846081c0b281f518561adc3438163184a34bc360835c8463010c8688c148447001c007883107e632a407482231b2e3062111c043182a30a426e8411008609742778a0484170e5c1118e79041608c460e424787e63b6a105c3f300f6082a111c2230d76010c60a818f1822073407490d12175088e1238043182a27a461283f3109e020c0408223183a031c00f87231cf20a9c2ec87610e6e218a118d0171845088e1f9880304173b6c6104173808630541f9840d184a30ac4f484db216230b2075cc2318320a8c07483ef213e30bc2068c251856365c003800f03a2076c60a8c11008602d45e187f70e461c94715868500e603ac0b2817283df076c0ee836883cb016404682a707de38cc42f8d2300660d9c06941d78cf61a746f78122836f08546d78c1e82e70bf40ad40e79822076478540e589f614a2051c0e5183a30b420880e7018a347407e8c15178614cc60c81b7183605cc151817f0cce0bf40518f9682e7307460a8bc3183205cc60880070e2106de0728c1d082230b40738d1d182a03f45e18533183205cc6088007001e3c040728c1d0546199c2d08411176a37e46c68e9d0dc20b2c1468d8682e70c1c3d640e7983a102400780e71852075c0b980db0126306c0db8533183105ce0308063178606740b987de836f30a45e982a30cce06da0ebc667053e0b1c16082c5183e306c60c83031bf206de74e8e4b0dc219ec1658289182e19fc5e1818300e5039e2f48409086a30742728c2b182a0a440e8853301ce3062084cda51785039e333800f00ba0a8c74f906f18362f0c04982c100c2036a072cc2d0bd210240078103044a14cc2988bc31832308c02c8433086a039c61484e51856305414881d101ca05fc14b8c2107c230940db808d182242940318f1a81cf060c0738c2107c230941fc8365073a07943928bd30d0a306c03881851029039e01d8361001e060c0848071182219ec031871b020e039c1ce41b782de03942a68355183d04367718c1e816b001c007846702ba0634614406998561c1c60882990cce30740748c27001e01a400e87b3184602d408687210e4a377434281d71861054e14c8667183a03a4613800f00d200743d98c2301ca305405a8359183e06dc0a98c18836f0794825401d9786039460a8667183a03a461380b501ba001c00780d905760adc15a8c2f1832306c5e986cd0e4a00746118d0703ca0d941b08165184a30840ae83e102e61394218401d9786199c60e82b71832) (ReplayFast.packedGroup 6 0x3b7c6164043985a00345e1826104b6305c60c8039008630bc40686cd1c961c9433d8c77182a31d46138405185630943de8d3f016a3042021c00d178600e4003800f0146309c61580e908ca438417e804280b70574608401da1c63052001c00300ce0194031855119de3c3400e4043a0ea00e4384401d8006019460c80631a663042001c003185e0a64006800f00b630640218f1701b6306c00e82b901162f4c60f8e9d212a0bd202dc003185e0a642a8800d1786001c0078f0f07de01746118e3700de309c2028489184a30ac1b28d070e4a1a1403d8d0b182e00e402d807100d2020e0b2815a80f700345e183651a0e1c84386808d05fa07bc3368069062a0432037c00d17860a6400380e900b6305c685820d0c663434610824700761c943428c7480bb0fbc15b8299000e003c3d9840b074a309c6158c2500ba00cc069824d0dc50176046800d17860adc14c800f0f66309c2ea80e900b231d434186851d321dec39d85591b06107c31a8c1509aa135c614849b031a30440ed83712165016e0068bc30072161c612840506f6309a021c2b1053200345e1800f01b20fbc021883318461ecc61385d50d3e082460d8d29040a305a021c00d1786001c00780690362054c39181651c563b1c0ad40038532003c15d80db001e0a640838c27001a2f0c2068c25081e308c77f87250d0a1c8c7158e79011a30ac1f780e90086306429f806f001a2f0c0038003007600e46108c171a16083468682fd06260b3a021c00d1786001c0078d2d1aa601cc60f82fd21c60752006c00d008601ec60e4043815200340588c2300ba30bc02d8c2d0532018400783f30bba02f416280db081a05cc61290b90e6d003602e8c2f0106306429f853900b630b407d8c1d01fa309c2ee80b118460fcc0218c15001e0034608823121621ce43728d7b00bf43a460f400d8106306402d8c2d01f6307407e8c270162308c1f980dd00be010c60a8061000e073407190b10e6e1cd473c839d048e0e84006836518421da4612804b0b563182071c0fd0462309a041c0b11846016c61680fd184e03ec60e8231010502f660c80b100ba30bc02d8c2d0532018400780bd01b610240758c26817b01746178043182a0b041638c1b183e2f4c6f38d7a80f702c4611805d185e01ec02d8c2d0532010c60a8061001e041c07c8c27184a03a41f9836518560e740e884db0e4239e435e873703ea10640b28d2300963922058c05b185a0174617823f183a02c407e8c270bba199c14c8061000e150460c82a3017a1b843738e9d0e7608ec1018205182e0124018836706de308445a8c24817b0174617823f183a016c616854118320a8c05880fd184e17740c540b180ba30bc11f8c1d081e01ec02d8c2d0532010c60a8061001e036c14f82c505820b1c60c8c1b183e082411d8e9d0dc234140b0405d80ba02a6613807b1c2603f402d86451859017602e8c2300b630b480b8c1d01f6175403d8dc7112209ea02ec07b00b630b402e80c7080e102c6138c25015230746e3889107ce348c7c88bf9161502a602e840b184a02340218c15185607442038c2709b6016c61685d501d20fbc06385a100f60b2415385f5104610744488d2280bb016c6168299001e017460c80a9183a03ec78740a980f6017460c8ccb1856016c61685d705920a6405485a100f6010c60a8061001e100c0e880b1183e0b0c06d825101fa1b0461385f5104a3882058c4030caa35ec2d787150db9017602d8c2d053202a40218c15185607440588c1f017a307433385d700ba35ea05ecc2b0162307c32a8043182a0744201805b185a0a640548061001e03ec78b8c1b17a62f5436680e90e26309c3548cf28163100c02d8c2d0532010c60a800f17ce307415c90d680bb017402d8c2d0532018400386e10dba3a74350823b101a30941018c1706de0124018407b80b630b414c8061001e01ec60e825f04b2305c60c80bd016602c40748c27020e30bc40686c90e1a038c3d982b9183e0c0c1be40e380f63074007805b185a0a6407182d521ad038e611807b183a097c60b82591832003c02d8c2d0532018405e80e9184e041c617880d0d9a1c940038405184a30ac3de8c11046e057205ec07b183a097c60b82591832081402d8c2d0532010c60a8061000e003c05e90d707de038c05b871705620abc1548c27185e307c60d823f01f2308c6128c2b06ca136c1ce87210e461d7c715823d05fa438426884cd0ca612843688c1281c7016c6168299001e01ec60e80bd21ae0fbc12c8c19008630540718c2f047e308c61581d11b2d038e02d8c2d0532003c03d8c1d017a435c1f782591832017412f8c17008630544068e9d17de16840468c250816152205ec07b183a096460c8043182a0a7c15d82b9056a30bc60f8c1b039e42545ea407b80b630b414c8061001e199c03d8c2701fa02f420380db053e06dc61780e304aa306402e814f073e30ac37086e508063a743538eb681c7016c61681b7185e0a64030807b184e03f400780bd080e036c1648043182e07cc0718c1883e7016c61685d7053e199c0218c15040a08ec6f48e9d05121b8460d8d7b057e307a0dbc05b185a0a64030807b184e03f400780bd080e036c1638c1f058a30641608c1b000e065e36f90cc817b01ec61380fd0cce016c616829900863054030800f184602f4617840901b6))) (q (q (ReplayFast.packedGroup 6 0x5740b280dd00b23c846128f3b215e3a6461790d506e10016003800f02c6057474181650006031c0068bc3000a016c798800b020a434c846400b800e003c0ae816502c6000c06e80c7018200345e181031a9e30743618f1b054a140c319805f18310016003800f02ba000c00680051a3a0682002c007001e0574001800d0016001460e400b801a1044003800f02ba000c16481fb0209001607f81a0800700345e18007001e000c0218c23000a309c005803d081e30ac61781d103b63054608806900b630a426b87fa80d3002c61581db1822001c0079032807b010c611803d1832002c0388c1103b2307c00780671a2e306c034867b1c962122038c003007a30641518007001e058c17e90c700d300146138043184600345e1806f0d59002e0028c2700d2010c6118067000600f460c82a3001a2f0c333800f00e2306c03d8c21007601bc42f867b011a002c7258c250482102c68b8303183d01ee0218c2306ce010c61183a7001a2f0c02c80030cce00f460c82a30086308c2058c25185634bc36e8005184e103c67d8c2e80e301a4001803d035a3062037c03b18e9001603480431846019c001803d18320a8c333800f080e0014051829901b60b0460d8bd5000a010c6118067080e003c051829901b60b1c038400580de309461780431846101c0078067000a01c468b8c1b0aea00f460c820900d2000c151800717a61b143668e7f0e4e1c4c13f85ad0b9e10cc1e783b3093e06a408d400580de309404680431846101c0348067000600f460c82a30cce003c5ea811d00d2000c01e8c19054600345e1866700b2001c0078e271cba001417e830b1c3e020c6084071983e0774615406f8086423a034cc2b000600f460c82a30cce00345e1806900de039c60f80431846019c00783f508060fec6138c2f184a0b1c733406f80d230441f780431846019c001800d1786003c84a8c2f18560fd41fd8c27184a399c05785bf1e7a3052034c007001e01ba021c007001e01a405c804300df0574741816280d300f460c800d1786000c1518667106501767188c1080b706340ae4043800600f460c800d021100f60068bc30006016c1628c2f007a309c0218c2305923e92021c53500b60b146178003007a309c2ec82c90bea0924505403d80b60af460d82c5185e000c333800d1786017461685d700d2305c01e80430ae615d43708c251d323ddc1928c2080d3000c02d82c5185e017461685d7057a306c034824900de045c505406f801a2f0c3338f7718420c940e5868280d30834001800d1786016c15e8c1b058a30bc06c80cb00ca001c612857502320c94610805700620db42c582491411017609a805b058a30bc20082bd01b2000c333800d178614bc124805d184a01a4610803b06c214f2034c071022e3dda02ecc2f18360ea42ba858b1411016e032800f00b6309c7338c2500d20174611406980b6309c032800f080e036c14c83dc80bb30ac1fc808d00b6309c03280030cce00345e1805d185a028c61782a70cda00345e18007001e07bc0ed8c110242056c33d8e8080bb000c333800d1786003c14c80db081230bc38c8f7a80b70194007805b185a0a6406d800d178630b400185dd0822199c1648007001e01a46118541081630bc2fa8c2b184a282c125824502c601740f24069801a2f0c0019017185e10342e18c251dfe1c8c37290510555016e00182c9001a2f0c29a8c230a663e946174043854242b2001cc1d000630b4021805b189d01760ed8c1080b701746138c1d0086019c007805b182e01a460d807b00de309404a80db05760ae46178c1f07ee0d0a037c05b182e01a460d8c1d00f601bc02e8c270086019c0018c2d001e0ea41f88343183e0ae406d852d0a62162c6178575104101ee154808b00ba309c60e800d178601641f7834302a230aa034c06f00ba309c60e804300ce000c616800d1786003c78b8069045e102c2e78c21184a00ec402405b80ba309c60e804300ce003c02d406f80ba309c60e804300ce000c616800f04c2096c60b8c1900b7016c33d8e4b21ca203460d8c2f081e3c5a02dc00d178603a4003800f1dde05940b8805a80bb30740018c2d008614d460c8003185a17bc0218407014630bc00780671e2e306c156805d01620b8a02ec209001a2f0c007826105aa08ec60b87b31c9600e4048867b182631dc36f81c88087000c6168c230086017405185ef185e01ec60c80a900dd02c615a8c1b0572307c003800f032d02a61b283612132309203dc00300ba028c6178043185a0034007806504b60adc81c8f0f1e2e200404880951836304c612857510e60cbc60f831506b2066441f87f080e30f84219406f8802400c8088209182e061460d405d8086308c0078c2700ba30940378c1b01263c5c7878c1900c630440068bc31dfe1c9434280e900e219d41578c1f06b221940394071839a07640e4406f84e201746128c23184e010c0018c2d001e01bc60c852f0a663c3c2c5903b185d01be0068bc31dfe1c8c7158bd280bb309c021800f012a3c3c60c8c2300ba30bc15d80db0046134c1f9800d178603a4154883280d30ad4171405d856200345e180e92085010e611800d1786010c61380e900ba10346128eff0e4a1a14039835b052501761f78c23001a2f0c0218c2701d219a444f8c2f10123064615815f2109010e001804301b2) (ReplayFast.packedGroup 6 0x7be6c58de083cf165404f41cf839e1ea20f2c2f9117902e625d80b883c723a45e2812b13810776016801f0285076e138811683b3171418441d7834e10f438190208173069c05c41d5933e04cc55c41d3935204cc57841d19be223220e7c73f1bc107360e6812b20cd07364a4813311cd00f601e896a83973cfc3cd41c98732200c77d83ec8387109c2fc41b79b16038a0d8cd8b05f506b60f38bea83530ca4562419796fe2e6a0c5c137027200c20c2c155198104062cd8f408007040400141838c463c620bfc3bb20fd05d60fe902282c7184c0b1405b83c2016a0b9c08f1e2105be2ce8f5282db0bcc7ee416b8b1e39420b4c64b0bc1058e2238fec82c3167414d415f81d23f3a0adcb231676130459841538d0e1b5c1f4405380a6382a0a8c13b027e015465840b382e20c1c6bc80b3177d053e3078d10829b0de4241905a8297137c70884a4828316ec3eb41358b2e070a038c59700e1048e126821c8243069c7ce411f89f231a208ec0430721046e2cc879c800710240014119871a32da086c44300863eca084c55f10b503fe67c843309cd01461c9805107d103f628b86ed01c5037e08f80de81f707440e787c2807f00fc25840f9813a36ac14e40f18b820c22075cb71090a255a074c0e90902121458940e9926211e449940af88b602ba04bc097051630da073c69519cd038e17482fa81bb0eb437f857681a70ce481040cf9ec2145a003c0070a8d03062a98b56817b3e9c58e40bb8c5e172432f40b99c0e02de3e386fd0eaa182419a40b598060f4c60040b1834a33b2057c05502820e4a04bc0970516334414a8cdc810f021c1d340a9940e33544ff40a381e602aa04fc64f0f1102362d18fa2811716d43eb4089880a0f12035c06b0639020e6058e0e81032dfc5d1407b805e0a0414382c118e501ce024808080e3105c2ef406f88863402036c5b9082501a61bc8c4480bf0e1c230405d8bfe17ec6314059825a318a021c02d003e04ea01ec12b139500ee25b8b8c806b2e445be8b98803b0074667817117d900760bf816f17c9004e307861706410046174858f0442418c13b829b037a0bea007c59f013a31b2006c3bf0b1100261f28e8907d5001e30a860d063d00160b5817503062f42001c2c71a5500060028c11000e1cbc00382fd003a306400080030012342c60b84cb18360b6c7324009800e0bf400e8c19000a30440068bc3002630540b680010176000c06e8c1d020a0a9c150800f185e306c61180a30972154429f8c25052e20f484d4007800a30440068bc3002630540b68001000603740038009183a0a9460f81d700e5002600e8c190002000c06080bf001a2f0c0038011183e00d460d84cb055a305c6178d0b041a094c29f830f001100d60088c1f003a30640028c11001a2f0c0098c1502da000c06e8007042a2fec6098d79006600e460b8253045500460018103184e007460c8005182200345e18013182a05b400080bb016e0374159839b185e01b433d8011116d00760008007055e307c09180051822000c0068bc3002630540b680dd01e1004e000800301fe30741538c2f0546306405d80051822003c61180130cf63cdc86f4013800600345e1800518220374009400f80020a9c61782a304f100060678000801300d404f8c2080030014608800d178605c400080051822074c6098009000e2fea005c59d02cd000600480011832003c0058c1d000603740068bc300b2387c019803b0072010c610400f800e02240914001801a2f0c0028c1102e20024000803d0cf5000600180dd001a2f0c036801d0002003a01ec69d000a30440038f4902450076002805c801f000c06e800d1786016473d8e1f1d3a1ec2005c0051822000c07f8c15039a03740068bc300b21da433d807280130014608800301ba00345e18c1f03b2003c60e80ff182a05b4004854d183100260028c11001a2f0c001800f183a03fc60a816d0016307c06e8d0b182e00e470b806d00121c2a007c00301ba00146088c1f03b2007400781e31831003e00580051822307c0ec800d1786016400180dd003a1da433d800f184200f401980390087305c1068003018202fc0068bc3000e00c46308367184a393c611403d800a304460f81d9001a2f0c02c800301ba0074737400f801a2f0c01d800e803b002c60f80051822000c060800d1786001c045808d0002002460d8c25007a305c10787631842003c33d869d02e205a2007c00301ba00345e18007001e01bc0368d1d003900f660f800d178600146088171001a2f0c00480051822076400180dd060a00f2005c00b183d00f60a58e351ddd002e00580891826001c00781b28017001460881d9001a2f0c17e800b1cda307201ac20d1a19002e00180dd001a2f0c02c80051822076473d8e6105fa001c00780ff182a08e486640058006037406080bf001a2f0c003800f02c605740b28e83000a308c0058c1d006a306418a831b0626307c01e8c17041a343414b8c20807b0594006814d178500d60058c1d054600345e180051846001c007816302ba3a0c00180dd1065002e0028c23000e003c0b1815d1d06059417e800301ba00345e1800b183e0c5460c80730cf6392c6a9400b800e003c0b1815d1d060bf40058c19000603740068bc3055e03fc60a81cf0069002e00180ff182a073c0068bc30206309c003800f02c6)) (q (ReplayFast.packedGroup 6 0x2f646c386210b421f5c55f425f82622c7c58e81b70aa61654033817500060bb423a8f87157d04c61c6825f085e04c45888b5304c62d0c20b84931ba23642098c25f036e05d413e8b0f017a367c056879d0ede1d04098427d9ba2154c2ca817517b21e742fe861f0ede01a4583425f84be0a445a9425f80ce000c23a82ed036e097c58882630b2a05d46af879d087218143b78259095a01a45a883a90511097e2ca855302ea1e745ec876f0bfa18840348abc8007000c07f860f19b502ee34780050c5e02ec68a41b7852e2d2a0a5c1b7029507be0028629096a1a3c1a78d151f1200fa0ebc3790b2a32443ca8f9f00e106de2b389f082972ba40a5832902822ada0a6c379029a17f42ff87731889052e5748adb15c62b9c141827c820304046fb40678896019a097c32b06522472069c59d0b1e29b2067c5011fe1019e0698067016b159c4ff406781a618a40338b3715ce2d2405a86431b420bb423a8b2b16822b2c25b8627136e069c0eb83050ead02d65738a6f12760ba4097822105f61bbc3a28d571655019e06980b5019e06dc17681ef204e18a46d0825f087a226c2a88293051a019c0a5428d887a0a7212fc43d02ea2c9c59e84b7051906de06981b703df159c50141b7816a034c06782951b9611d40f782ed036d07be48488e304be04cc0f780e2836f10f41938a4f044204bc0db8f46852b24dc193829480cf26bc4d884b700ce0ea40784293853a26820a5c2eb02ea0a4c4c881691369033e813862902ea2b8c56f8a55087a033c49486431b4211d456e8ae1096e1ed43dd8b650ea61d9c1bb814a819f08840978dcb113611d42a88f470e861d1c3b886f1019d0a760ba829302422b1425b8ac08527069c3da86fb05250a6e8298b4e85273e6481040d381a62c7c1768e3c81a7034c317829b16722ba45a582ed159a29c411082930672198a14dc2970aa60a4214bc329052b0bb4563428d824226ca141cae30aa62b9a069c0d305060a3459c8a710c5e198c1768acd04420ce4149c9b9043a069c07186eb204105a6279859502d2086c6d985a1075d0a360698283051a0a4619482ed15950a3617681750b2a194437887a30ee20ca4145ca4f0442229445e844d01c50a0e5738ae904fb165413e861f15b909f60ba827d17b1034e5a58b49204e034c30f8b2684ff2b2c2a98acc81a705d40698bd884f3158c42d40b5889602d2129c59f14d5034e23c8b26816b02d4069856713f9034e13c80b50506034c58a8fb9166a3d346eb40d3850609e405a82530516034c13f428b850609e467180b516363d2c21e817520f6357a141c279016a094c1418b1884a72b945718adb15be034e7a68379075a3e7c12940b584f2338c0ba80b516122b643da86fb01a6069c4d540d385da40040698abc816b09e405a8b1515b62c6c58c827f875a15ec13b8a64816b09e467181750c5e02d4141827f166e2d3c5a9828b09e60eb421e8379051a357a145c3ad06f20a2a146c3370af618dc198427f84f202d4141837919c609fc13c80b505060de46718175051a09141d682898f461c7c3988288851b10f41bc8dd706f205d45a88eb91abd0a2e7c98252851317541ec428396662d1c21e8e8f066d02d65728ae315be2b9c574843d0aa602d40b5427f9672314c59a427d88f22b7213dc221026603f213cc0f11b86417c28085c10d1a3962056c5970b362d22042c38b0eba1182026c0ad010a0134230404f815a021402780e484e70efc5fb84b084c72c7c7dd8b4a84bf088449b425d800a1422001c0051afe000c32f421da0d62c7a105c21d041509662e083de833b0efc62684b1089206ca0bac85d0c5e193c42e864b15ca170432f40e186522ada05acadd08f22b6a028c0511be9019e3268db680cb0dfc22e406386562902030c1031e1d00867ed815c802f02d45e540059132001400b802104ba04ec36c8061002e008412e813b00ca018c3ec8855029e4034033847508be0962033c06500c60c7419c825d00ce18cc2a78d950b4215446664061802e008412e813b04ba1fcc002806500c621941ac831d01c100de2fd86030cf1008e21d8c62800b01940308005006e097c0ce882904da099c030817500ca018c7bc8023029e11820cec06102ea0194031819d04da099c0118461029e1f62011c0232061097e00280370042005c12f813a833b0cac3e94005a012018c0308263000a124c0ce400584c6018c030849d000a1f7a131c06300c2098c3ef84990009098e031806103fa066212ec03703fa018c030825d17ba0662130cf9300e1097e246825d80c601840fe819e84b309643f384790fc905362cd814c84b7143c6af4259890a120445342578ed61dd437d86db0de2004212ac38517bd094e1d583951f8506fe0df8c50821731c40854251848e154c124c3291595091e1948ac6848b2e945d3844f175906fe5f881bf0372310a120ca0d1f7e281a11fc455026606c20d2c449088e00c2058c1a5016230f41eb8cf08007198c274800309cd08ee316807c846f19243278b0284631a3411a831e845f11e44a3422b897612dc597411580c2011c08a4225a1060002111c103086908767bf8b4308fe24f210ac4270bf20fa407a8206841f0de4765806884173dfc59642098c2218542a3420787d231741f242059f562a9c2c98ba683eb104427541f3877e0c22043c0870a9d) (ReplayFast.packedGroup 6 0x3e2001c0031691058e0b184ac854b1a1c2a4840d191d016621d8058815b0d1c16a84a28007000c05642a185b60d72056cb270c6a02b4120429d868e093c14e835c815b02b414a429f865625120d8c48108f22512056c63502ea03044d98283015a2ccc154843f099204842e88d20815b06c4319824b0aa2058c7fc84ad20d21a1c23c80ad0a92152c1db82c7191d0a7631982b90576001a13ec2f31a9508762e585c901b5084e195895083cf168400341b78b2e138a0aac155006106c631a8b3d16920a0c0608b270c7218f42608657013e176c2e887ca82df10ec09981b108a103861948fde816f026c0ba800b16ae2d2c5668ae9137205bc5a180e1016e2ce40f38a710b3a1ed205bc33b0f1e12ec0d380b681c3002c5668ae905d603845a5416f95d22d2c0db82eb01c305d410e8a7104fa1674109400b8652038404d8acf158e2adc4d0829d158a0a7c6cd800a81731674555400b93d60b74174817500162b0c2208a4f0b3a05bc70c84f30aa239a4564400b82ea02e425d833906ba293c0f5800a853f268455b8acf02ea2afc7ef8133053e1674527429f9c321e7462d8dff0a26038a14ecac7156e268414f8ff905390a7e55f817505d204cc527859d0442084a145c1fd18cd09fe0ad84bb09922c920e5c47509d1038604d817504fe03845ab8b4b16a62b3457485951372072c59c87b503cf0cec37d90210346330a070c0e106520a82070c27f06520384123809b159e2b2c2ca81e706720a741458d9b1c310a2e565817503fa1234277835d08220b2465641e7959e0ba456585950c3a26844238175054a11d414e828b024a3fe456281e71ce219443ca87c70986131426c84d70d6a1bc42f38659038e0bec1538e228397069c0e5408d84ee0232145cc9f053d09fe04d82ab1c7a0384123832902ea2b2c13f85950ca21e8c378877105150aae5ab8b4b16a62b34574859505561c146b4827120c216842d1902b16a10aae0ba865085533a3c59942a5959e2b2c2ca8e18854309fc56340c181362d340608b54853f2b3c5618e8b15810a5e05d902716910a462e185c501b50a1e10c8286836f0c9c7fc893c81fb0c9c49e409b8896000a041c29706b9000e00181b70136020c2b388f081070c9c0418003036e026c5a489b712762b2c05d812b0fae216c2a88ae714de088407e84f3053d020e1488003036e409c15082ed01050a8e11080e28107026c48e8ac5156e04ac0f681750ca21ad40e081a30106330c56142a185da2682148c003052206da12cc2db05aa036a0dbc25916a6092412c89b7036e02ec0ba86510de21b6c3da86fb0fae2b9c5378011053f17045a74259836e02ec0ba86510de21b6c3da86fb053e26e45748a710022096214fc329000606dc05d82ed0aa605d43d187710ca21bc455b8a4f0442229407188bd06ee04947b8429d865624720a8c47d164d044e08981508163017c0184017816205c400b8bc107a20f5c5e6429b865623c214bc34b002a07ba14ac32b126d0a4e2408b068523122c6e5428d8442274a144c14b064509a6135826900961a2a141c28315d101be309806e810f184c30b808684fb088453840ad82ea2c9c5858cdf087602b463141a583fe036a002c0050349014e0028052831700140c54185800a061213dc00505bd097e0028ca680db0014036425b800a399a083c005020d083e0028f8083eb001480e41ef800a0d320f2c0051ffd075e0028c6082d700147db414b800a3f520a4c00509c104c60028dfc81b7001406d4031800a00c2096c0051b3903c61bc892e817716742ca8a6e816b0de44d540038896000a033c59d1081000e05d80b500ce000c05d814b025a2d244db8a6f0b3a03c45a784f31136154413d412d80ce02ec001812d029618a40ba9027113615440a481310f3a1ed43288dff0ede1d0437d86db03ae05ac0f289af00222ca20f2ccb502663ce44da41d78daa05ac0eb83771149075e1df8f7d1be905ae4c88e2f14cd052605d80670006409c0968175167a1e743a088588263159c502412d9afe07ba001c131163a000c58b8b051f362c642ca812d017504c60a480bb05da000c314814b02ea190c23a889b0aa204c45878b0705d22af42ca843b0c4e36cc2799053161904c60988b2b03ae2c92098c43b02d604c40eb9053167d052605d800316922c2c59e80ad082e2d24096cef30b4205d444d85511b0d000e05d86290296019c6d082ed000624c41938abe800718a43318339000611d41768da102ea05a40f28b07125e0ba455e843b0292189c4d58d85025a36b439e86f30df61d24337830d066611cc27a8bd307fe0cfa0f2c6291b4202b40f28933113615444d7812d041e13cc8298b2883cb0de43148663069e3abc3a18731007e001431486631afe0ea47c483d91ffa07d20b4c567140d04c60b5829a8177052c0db813103ca2d4c05d82ed159a0bac58f817514e23744596843b0c4e096c0b4825984b22d4205dc8950175096e12d850d0a22182a0f2c291036e05d42ca855304be37440f28fbd162507962a9859502ea2f642ff81e518c503c61df80f084bf00140db85530b2a019c0988d7f0d1e38a4210825f1a2a0d343ca87970c1e186c33287810f56313425685a10c7e0ea47e18eb884bf001434784110842177c1a68e86826306dc0988b1d160a2c7c12f8b171ba2105c2a9859502ea)))) (q (q (q (ReplayFast.packedGroup 6 0xc1e1bb8c888607049423142f5918614aa175c09b16410536241814c807300e463b42e181362d3216fc4431f650486327812081bb164406e42d9888a32aa16bcfd914e10b4e2cf83da8583158416042d18ac23e42141c73f05050b3e307808681af2ff41e380d7028a330a15dc0d705750b365978479164107a621f84c90241067e36581e9033d08be1178b6d090a254a0e2c1c50906121c48f42cb8266317a163c1fd03410b162a98922857b10242e641c59242121456941a983f213aa07cc3290aa206a4001863501f202dc16082bd02ea2b245278acb13422af43dd86b30e6607145628ff9025d071604e8175082e302408783a9075a0ddc5618c89088212cc09281a303890b0e1618a630b2229b2161c5930b3e2c3207cc55100060afc0d482c11eaa0ddc761821f065205d45648a4f13422af42c980f91da2043a160c4f91a710a2e194832b12490796246828a83ab0ca44f541a98352000c71e41a98c7a06a415e82bf000615440ba81e5043e07541bb8f90857b0b0415e8b4e858316342cc8a6c83cb05d432886f1065226840998f2f1d61075617c8c5a8353000c71e863d057e3b0c0d48f5510ee168410f8377089607520d4c2bf1d8613e400185511c2a0794160847509063bf40d44005800a12b20eac00306522c040ea8abb047e268a0eac2c30b260752161c2c5149907560ea82c3058b263411fc2e9047d0b0e13b8d5f0c0a2fca0eac1d518b50b0615f8f5506ee112c0018329160227b44e789730b2604cc62d42bf8006002e31a800a84b713e412d42af89f2215c1b38f6c85530e0c154406b80d60662001c2af0006154431982098496215c27c82091a010af62c98a6e856f082411482270061096e14c855109fa0ada0c3c12d04b5053e0c3814e8573035406182e282b3056401042b79eda09341548522855f000c27c86330aa20abc70a8f6d049a3e82157c00309f237aa154c4f907160a9213dcff31edd096e0c58ffa84ab0b5c06d424f8c9e2bc210bc34904f5085631985bf049e151a104c3670a45079629186b90a4906c60d885f883bb13f41c282550a4613fc0c541b18856108c06d419b8c620d4433140479dea011c10a4163885a17e2085caf3090224aa04fc1b120ca2daa02ac8e51282027448940478b421692003ca3d0b26277a001c00305321544319809f055e0154003842d084a07f414e80db0692055c4418fef008e17b42a2848d0f8a1b0c0ee8198800f01540018141055e027c31982990aa20ad458080070b4210242f685bf1106079406d8a0f06ba10ac30e833916be3602003c551000618cc15a8055000e0d1c1a482090a92042c14c855116be17cc21180608217027c0018551055e01540038347069208242a486330a8a184c18a8141141e0ce408586350926011c0fd825b095a058a023c19b033e011c6df4209853215443d985f2800f000c2a8810b0c66015415786350532001c1278209026210ac2f980db03ee055c7f78545092632e40cf4209813e000c0858055028218d42118a0f112e0e3424980a918c9042e00181410aa218cc15a8b0100aa027c08583390692283c30e82170b42102432c82b90f8e10ac104421782160d2400182990aa20adc0018551013e050402a810b141e0ce431982b5080a108c5fe8b5f02c7058c3dc410b80aa0abc04f80030532042c10b85ed0b7e0d7444181e4842f18cc2a8813108560ae40fb81571fde004c2a282bf1e621a1c70e83ea826310c4766810306b9042e04f82af000608b40a085510c660ad4580805508220bf414c80d9018e035c20285bd0846101c1428bfd16be02ac2a286d302c606d42818fef0316042c23a818d1d360aa202ac0030aa201541a4813080ab0abc02a81bd83fa13aa02ac633055e154400180550bf20b8416c8635053206f406d81f702ae3fbc190831d042e0af40ee81150926067a15ec1570c6a124c0cd4055855e0154158c48d1d7d06f62a881bd000501562a88003102e050458082af013e18cc15e80c3069207dc0ab832100260b9415f8125141e01545af82b10ca21b6c3788705058213047b282fa858325f44f989d91456004451442bf833222442304131837a0a642a881310bf10af600182990aa217e409881bd8b7a17c2085c2bb036a058c31e822d021631bc65f81bd1a350aee6449015198501562a885f10b7a17e417082b906920a6402a8e1d07d90156319805508b20dfc0a58751063d0ae614c85510262257c06d42b7826217ca15ac1170d1a2182158c7890f8e3ba445942af813e0a6a031c63500c623f2156c4410c310aae126905c85533d940df8980854b04b410740078c66001a141c3771be509ee0ab831c84132d7c3c4416384fe283a075cb2708f22c62060d04f08bd027e04f8002815b03ac23c84811295027e12586330aa20b747fb8cf5009202b42a882dd19ea3fdc024824b0c660a6413e809f110601e412f8347119a036a05dc07704d502b6119802b05e206aa04fc24b0c660a642a8831f0a960c74104840f02ae16fc06d827b00f233d2001c6350482000c2a98b2b0006154c80f809f0552092c31980030aa618d42a880ad02ea026c0608283054a058c59b843f099202ec09042a99cfa000a0f3c6491d55027e001855301363f1c5a086350482092c59580c10aa20a0c05d84c10c66027c73887c70672079c0c142a78b3e) (ReplayFast.packedGroup 6 0x8bc0f180ad129600dc62d422f8c9238641178fcd0442376a192c29b06170b1416c4301822a012c64442c585ba15947fb428b858a0a2a0d4c2db05aa036c21981a884df01e416d826e85b3001400542d185d205ba161c32907a50aee0ef8e18823b117c060811d08b90ab6220834481871414061406588860192155c34b1ce90aa61f983008227044c64f41df865609d2077c1df1985035e22080d7057603ba149c32520990a3e5508a83029a2a2a143c3d1078d09d661c835f051d039631984f920fa039415482f1055508ae67b8441041d078644e88a283432cbc240893e800b0f6c17683db03c20012091c38308b9001600281a1050e0b0c09182c9079e3b0c13f864904ea08ac505428782460f6c0f081a108ea3b0c05084e6850b11d476e422b8b461e62091c3db01b2048a100c1f910f5048e10081a107b60014115830b0c6a3b0c09182f484030f6c06c83db000a068423a822b110618d416c8ec305ea0e2c1c18cc3040109fe5a2847d165d09d67b38a3684cb11041eb82ac840313e404380c304020a92115c00503420b0c31a8b011ba23b0c0d08475000a0f3c76e8939015a08bc2d18ec51b0d0786319856104960abc16841a183420bb41ed41a1800a2c047618a7d079e38645ec861f165d05de0f0831c824713e4082c2a9010e030a077c0d7191103662b08ff681870bc409140878c6631fc1428db1050e0364043406d84ce406c0cc400587b6039400284fb070641f41c5814b17c218d417681750aba21b4152820f04561b4c091824d129e1684138826506721ed437d8f4513f618746c0404f88820b64257400590da18d40028dd101ca37c47c7800509f62f841ed863503a2013c2ae8633085e0f0c0368fe905c60d547f280c301a214cc4a783d7063d01b624980e50ae601b44018105018a0a0462c890d196632f46518caf01de05da082d07d10f60d740828daf05220342036c4fb0c6641f4441806d03f60a442c18f4f019e0f041d3406d81ca0d740d08daf009609fa002c0e517c20f6c002886d00d907fe4718481135d0696149892e81ff3fd424288f0800b18d407f847501ca41f40e883c3000a012c163815e81ff21b41ef80e517c20f6c036c4fb071641f41c1806d0c66083c19b84570b8603fa036c04f09f641f403683d51b1215e42db83e303f20692036c06d0bde15e2036c5b707c607e413a81ff00da17da1f1c87b06ba0d1c06d842d0562200c08243df90da0f6c17683db0c6a3b0c02780e520fa2f842b983cf03a23e3c6f883c30c660014025822b019e16842e2853305020f7c1f0c0a10af10f7e1ef83390f22279c4ca898b026628921efc35d063a07f40fc815c878713ec7c783c30b8617143f182810b110f6e43681d484cb0f6c13243dd83fe01b206bc04301ad0f6e2cb859914c50f6631a892687af2fac2574219843240bc7f2835c84cb2c3c2cf8a6e8107099403c8082800b3e3c002838e87ab17a46dd8c5487a7166c2ce8a5087a3166c2ce89d4879f15445f080f8878f277c2cf8a14864b1a1c19243c381a2315414080d90fc50ef612681aa8777102433243b593b2317c4eb410193be27544eb810113b10ece4c1898112f605344bc422b845615c21d8c5990b2a277a1d7ca35061228a219bc33718a90eae5c48b9f08ee2dea1d1c3a313c6167c50b43a593ba276c4ec8dc113a10e4e1c98a810b2e2ac21d1c5990b2e27521d0c4951c190e7e6dc858f1c1106ee62581bb00010e76327864b15fd0e6e5568dd7154d0e4e2cf859916d1097600c825c86fb242c1be425d80520e4c6a6407b84ba01ec01840698c92193c3018aed00d22bc21ccc6351ba10e5e2fe8ea0872b0a442c24391872216542ce8a5c872329642cc8afa866f1a1c0674335866a0cda1becb630b3e2aa21bdc6490c9a2e6a0f9c5a103e501a61bc845300d10dce4a1894b029a258202cc47b00b1065e0cb8ab10b2a2a9a15dc2bb09590dc6247856e82c73a446e38162816b26b405a89b281e324c4078893686df16742ca8a9c866b0cd42ca891283b314040ec86cf0b110916122851c86db16542ce899a85773da415d8d6a861f2dec1878aee8687141c03dc07b06850da63248ee686a70d4c5ec436386c6166c2ce8a7486cf019c1298b0a86cb16542cd8b6886c72a142cf8b58848b34941224005878600121a9c6491ab20d4a1afc59d18690d4e01b8b7882e300dc02e4097978e05c404b41178aca045c82685b31a790d462998584869f19343278af4869b22a445788cb08ee22ea1a2c3c309590d0e1de85888683193c57e433f867e16642cb859514f50cfe19f8aa50b3e2d8219fc59b0b3a29fa19bc335122d065e2cc859d175102065bf8081032e12dc5c743358b3216744b1433381b2031c1714317862e23fa198cb531622105c5a143258b66033a191c93b125e105c49a431b92aa2574264896e863302fc06582e2862f23ec479890111f2026448243158d0e3dac2c5427f81ca075c6b0422b8d0e14c462a4201911621e44338835100e311c43f40d59d722d42062c0c501aa08020adc4070445040e13f815b04562d12050c103014100ee5c58b9709922ec201ac03b00690c4e4aa8b8303da270a187c277151100d65c08ba1099200d201dcb7d007600d2186c64f18c50c2e43e87e080bb01745ec43098c3e11f45ec4307824a0c1a080c4790201)) (q (ReplayFast.packedGroup 6 0x1ac2ce82ed13ce0b5c001813d0f521cfc2ce8141076901ae02780d3112e01aa0a0c9d7026625c2069c04f01a616740c5804f01a60a2c2ce8165000606740a089e7027a0a1c3d487550749067602780d3051616742c7850b045a01a40ed89e081a7013c001806b0c760bb413f864901a6062e4ee847d13b1034e110824d024a083a04fc221041d01ae027800305da027a027c635009e167403582d701a504862cd859d0a160d8c53c81211325055e2ce859506da2a640908a8681a7013c2ce81650006034c176815714e5034e035804f0b3616740b2800305da29cc09e87a90e7e051416e8883050e034c0c58a7681a70674069418b8a160b2c1b141458b3a16541b68a9105962a1a035c04f0b3a01ac7d88a6880d7013c0b2800300d60bb40a28157827a1ea43aa859d050e055c16e818b152e2a3c52b84c9094d062e30e8a8d038a1f0a0abc59d0b2a142c1b783911522370454c41458b3a16542c78aaf022e2aca035c003009e11041768251027a1ea43b6859d0b1e0a6c0358441095e06cc0a2801b005a32241bb851909e208aa035c00302ca0a1c220821f05f201a40bf81a3042e0d240ab81f70486062c03541a3800604f43d486fd0d6212bc0a281a3035e07040f5806b0672073c75a8a5a850f26644c787ff132e1ff414342518b3a163c4858c4d155d013e128804f073109460018e1904a10a3e0fd82a0850b000c1424251809e000c1768284809f0944147804f057619247d889b1152e295c0f48a8e8577192423a800303af08846ec8fad041d013e23a8c9f026e11040608cb1009e2ff410b824303ad0a3e176827e84a30944147429b8496085a147c2ed00060a3c5508a950612193c530428f800609ea145c59d0b2a278a143c13d0f5e1d9c3d38da30c3a196c2608183067a10dc26f8d3b0fb50a1645c827b05f22a545458037004509ee2ce811c84df27fc23c8a00849b2f647d78dd882ab18cc0a5831f064209340aa414f88ba053c23142618656240212bc32b0ff1094e125863306ba22c47e88cfc84a3000c70c424784f639141f340b1888205fc809818b016108fe324864f03a62eda117c02b05e2090c0d5420f8f3a3d8c75041f98b42104478341f385d2088409982fa83030b7421385f709ce16840c084751f0a1e420f1c4270379070e2b281c283b70efc82641cf83e61e420e3c2e702dd014621383bf00a107166ef8436830307e41ee417184ae235a0b0cf29180905463248340829b16841b441218266073c09e41018c0a0482070c07901b501c6280820e80d30384002807105b201a414381010c920bb4521410180060eba038c0e113fa001403480e105b204040a8816102ea000c319878900e21e5445c809f044209844f1407188ea274c3dd87330f121e543ce876f1bfe0c240a682211e722294750837709e2181c17d8125145a01c42d0846307662884169874b001d05860018f65142628e44c088bd1d4611d451b816120aa28ea0b0c6491bb20ddc1bc8a1d196227d451981e9144d054607089fd01c20b640a08a0f05b2000c07081010c92194436d89d312ee027479c816103b62822080c0e1000a0a1a070c0a9000a026a054c0e10006001412880e1000601a400280a90202248a070c06901520384002837d000a2e7457e864f06122e1a070c0a901c2001458540e180d2001405480e102a22cf2070c0050152094c70c40a981c218f403480e104fe03840c0847d02e2001423a80a90c9201a419f8a670f3a1dbc11088a51d420ddc3028cb1135e2c8c081812115b906060b88005067e19243ce876f00d205c44d88005067e038423a80a914d21924452837719622cc457081e9164905f60c0817d038d05c60b88329058a2b3a0b8c17106520b1455e417181c2071423e817114cd07160348171058a294a0b8c6490b361e8c3b886510de2038423a80a90442229475083770c0e0c0c17d40e181c2000c16c411d844222e2070c0e1000a0df445c822114e503860708005067e3862070ce19000a045c5af40a9800a03840548003048d02a60708069000a18d470080e10152001419f8e19138e2de4099817081c3001415f80e100d20e62070c0690152001419f81c4815301a4002863501520384700810106ce0472070c1e3058a01a431a80e083c70b1403480a902020b0c0e2ce1911720884147410185ba15441378fd6815302a40018069000a18d462b81010656259c13a8e18820302a40018069000a0cac15d837281530014080828b0151040608080a980d20f640548329038a3862080c5511cd203e2054c0050586248a034c2d905da01a204fce191f5222e2034c069013e0b6400180051ff202a451489831486287c09988c68153001416c809f00d23fe400180a90202262c4fd8fa9059a08fc5124101850e192430e8aab020101a616c82ed013e0014185833f05b2000c7fc806901d6047670c82e080d30b6404f830b1ff2000c1428005067e01a470c85fd0bf6187c7508221152901a6002833f17b222e430082f900d1027e14d82d905da0c94002832b013e25b448d89670442068445e40ad83d2256a04fc2d9013e0c94002833f000602b470c40f183d22442056c475000a047430786130c2e092c82e409f864a001419f82d900060cac05680f1013e3862078c2d900060c9400280f0815b078c4a580ad02e103c619f832b01e2) (ReplayFast.packedGroup 6 0x92c280863320ba0b94117850b032e0bb417d821f0442014c54d82ad01ae08ac1aa830104cd014e11b899d156a297c0f48a92807718cc125850120ba185c0b6822f0a16065c176851d0a2e0ddc2fe860508c21174021805308ea045413382c905b63f9418a854f0b420a441a488b101ae051c2bc84110bca2e2c01d8470806325a44b7892d12d6023448c40238062002401f80231e06073416e813f0a1618cc1258565058a01ec024823305e2141418f8215069206c408c408195de0a8c5444023804600c4004803f074212741ce81cd027e315c040830f010e32ba08ccc57093a0462040c50b032e1e746ff80948047045c01f800900620e8424b81cd027e315c09c8c9302960c4c5dc808106ca008a0a5c94916ea07b44df4081801202041df8c4d0962183c30b8e6304e60c8208cc263023104e6004835b06ae094a040c031001200fc1d0849718ae04fc0e682ed010232fa018c567006102ae0da802100f320fc196894d0dea1a7403c82f91a3e340c5fa823919ad01be652817b17e900e62178103003a0cb419186f91a6235246068681007101b6055826480cf19243278af8806300c4032c50b05ba18cc2b282c500f601bc0248d5c8063002401f81390c6608bc125849b00ca01b4096803100ce117a09cc2ed0296330c0d781388297020421783310416126c6cc41459fa63e2a09cc24b1e1a06b445840ab8c2602ac80540d7849622c44a780aa81770024285844101ae0edc12580bb068e0d2434780da826f2ad45d789cd01e22c0a09ac0c707721084103411d89163832088c35d10f60472070c23302c200ac09d8c88818318b4309861720b902ee18e80ab9cc612ba033c2f30222019a036c01b0182185c0d54009801200fc2b38894801301b4004803f0a1600bc319824b04fa085c0fe900701c2154414e8135018e04dc2a881fd0a160e3413181b3137202ac0dd8ce70176050a09ac2591b26036a070c24b042e07f40708135026f1084275413583fa0964090c11d0945044e449868f05210386319824b0a160bb4803823704c6044c07080510b86224a070c21704b2128c133834701c1044e2858263032e3aea078c22102e102565748a7103e626e2036c06d012903a621d8eb081932cac5aa87c9136d02c6324824e812b002401f816505fa0cb437a869d0a16159c6e88197163e025411b87b50f3a368c3a4874116862cb45ab865b196a10ec26086230f0a11c204ac24b042e1f5c1a5828f043901ee2b28cf480ef1a1c0a983ea80e314041a18f6c809f05d42858b0505d62c4c260813480133fe4036804f007e0024038807b069601da03dc137027208ec12f8077068e092c3198f950a16065c092809500f602c40ca814e8163092c67a812104cd01ee672807a812b0ddc1bf80f100a101ee123854f0d0e056c1f34077849622c44a7818902261172038c2ed009e00fc09b81390c66092c12f821704ca01da004c04f026e04e401f817f00120d0c03d814b0129002611d850b032e04dc09c823b022602c411b8343001202043da814b00e20ea46d187531d6610e42528339173625645c9409584860aaa03bc23b085e0cc40ab404f809e01b6285802f85ba18cc12582c50aca09f413680770466097c0178d00809f00fc036809504760bb47ca850b073e18cc125827d016202043d187710192087c1228377009d0326319824b04fa0b7c0648077029600c411880c281933e54125826b0aa20324538409585da00fc11d8331085e18cc125815704fa085c236406d822e01b203ccc8b1bde3202036c2ed047600fc285819702fe0b7c11d8633049614046808145042e224c1a785510102170c148825903f601e4150819900da0254074417f84764154217803f066205140abc16505fa0cb437a8e4b049602046b1904b1bf208f46c78d75040636ba0a2c6330496140410b82648243154410f820e822704e41bf84590296061403340f18aa23402028c50b00a20e6a074c21f009f32241bd879d0e9a1184231843900de11d42a88397009d0326110879d0e9a1e8c3b888a503ae3a841bb84750bfa18140278460812b1e8c3b8833906ee145427885fd062239c422b81d7156901461ce80b8809f185c6d48eb3028e0ce42388e71171d00fe176804f00a2064c2ce80c9012a00fc12b832b10de1fa43f587dd03d21f42028c051009e142c00c8027046601a47fc825c80a3013c028859d10690146028804f0a160064013823304ba01a2028c04f000633dc437805105da11d403581d7107101ae437847d10e2230440781e9119d014667b886f00060bb470c88cf061222fa027c04f00d61674069806b0b3a163c028804f0006142c1768f75065609d419a8181122901ae078806b009e03a2078c32b009e0bb4035847502262bdc00181a103ae241c48780f111c101ae0018e19009e0bb40358f7480a3013c028859d06562422028c2ed00a1034e19588ea80a301440278f7e80cf092c7864051800638640278003065609ec48d404f809e3fe4069859d1f96034c0278ff900060144033812103c6055a033c59d0b2a0bb448581e315650146069804f05da3fe40018051027a1ea439f814503c6019a028c59d0b2a163c285890b155e2acc0bf8050828307f42518883023b0d1c0b584ea81a7013c0fe81cb05da000c70c804f1ff20a12035c0030239013e31a804f01a6))) (q (q (ReplayFast.packedGroup 6 0x13e47b9824b1b2a103c00f82d50b9a0abc0f8401f849613e4319856102da365415b80d8803b259c1958baa802f04240048168802301240c78288801b0164511400985da007400f8017001200fc006850b004e00440108204804f3f147fc86330526009a006c0170012142c1208009003a00fc00b8fc5003e142c116816505fa3fe4319800d004f3a8c01640238572220a006c50b1f8a15c40118197046e04d41a183a71a8a1404038868d001a014c05c809f1d420d8402084f7005500462a88fc50a1600847fc802d09e6009c02382630a361dac3ba86fb0db61bc400840278f061e1c6ff86db004d00b606a8aff13922e241688b7a8047098c1c68d42803f007c016844b002e0024011402d807e002400b801f0a16090411b8021040a194436d86f1004f1c14008c98913ca27e40088a448047142c120401f8046005c004803f05da007c5d18a9f0c92009c2ce89c516ea04cc04f402780622e8a00fc2ed006608dc7e2801f0b3a267452f8a9315120ba4013401f9f8a007c016403385da00c400f8136806308dc7e2850b0062007c1028051060e083a018cea3046e142c5bf863305262bfc4e48b95040a0404750402d9d423a8c30289c907563ac45bd402b865a209c415898920e61bda013c47702dd008e01f8017001200740b282fd1f8a142c0cb832d104e20ac4f289f913121bdc32780b9041e3a84020812709ea13dc33540218aa218cc15a401f8c660a4a00ec009002e007401f890313ca2624110859d0256007c52587d70116168452289f909e609dc37480e2803f192432886f101c627e200ec017001200fc523850b048215c40048017007e1654285822d13ca08845de8903131204ac04f4017802e002440d401784f2005c004862d0c8619042a8848b200e006c00e828b051a142c116813f047e25dc47880591401007614588f513ae02c404f812b12f5006e803819b0061005e1768009002e00741468e0d0c5a01f423a885b1c0a154400f801b00ce007c7508605162e41c4631401f8a1616542ce836d07222a1c1688a90803705d42a8801b1d4218144dd8eb11641006e2a88ea11aaa18143e3801b0672196c4d78eb11625006e2a88dd906ee3a8430284f106ba0ccc11182b9003e0f941f6868701ea05cc00d401f8a1602f405a8eb1009d007670280171c1a216c004818d03d618b423a855106ae0c7419080130a6614d406f87d7019e12bc5808a0b003a27d44c089dd01e228da00ec103110d005e7028016803717ac2a740178012005c0118e0d0036125400482b90666142c551885b1c1a213c11684750c5a00c4013802b036a007c010834705c603d40168ead02060072010c62d10b600c40138223109e00fc17e81450a5e05cc0108689007100c642d87d7069614cc0a2402b8012009c01540239cbe381415c40179c0a005a00fc94d11be23bc47c81a71a05005e1d0801f10f6006c316885b06ba0d2c28580091c1a009c0da822d046a030c551834708ea00fc17e802b002e37940188023018e395c05382f700f1008e01180da8063013482b86130155008e07b80091bca142c116810d014a0e9c1e682a507ca14bc0578023006a05e40bd8be8802f142c116801703923a940df8987130a26044c5897f013225e200bc50b045a00b402180af1d5a359c21783cb062e005c04b89d4805b142c116803b006900ae2858f6518e200ac0f68030804f01b42978264803f38147068495003e0d5c016401f8036378c72a862d10b6002429785330fae00f400f8e0d1ae607ac013815900b5007e76480a301e6007c1e68206804f1a242858aa308ea0c5c01383c9006602bc00b403d81de0992018c50b1eca3d6401884b7097628c200dce05003500ee0df806f1302262c25d897e806b142c116894d0056237c68f8ca50372340a016c1770289009e5098a1b03ce284200dd0550036002415c8e5f0c5a009c34680c10431009e00482b906aa140442d83510289008e64c8bd7193a32841548c9480373834280801b0c5a008c17883bc8047383424a85010036002442d85510c5a008c1a48daf0042099401380c1005900ce285833f045a040c0188d4900de0c8a018caf70a16059c7b2402d95ee06cc6d784950a02142c11683570b0a16242d085c30522052400f8033078a02940e4805f070e0fb40928411005a00c401a8595041d00c65fa8cd71a6a02cc681402d95ee00ac00e80350b2a361a015c22111d5009e2808350804714041ae80c500b60a041a8831c803700ac00d802d054a1252004c03f0a1600240118019004a159c3fa8875102604ec095808f0032024c0138091207a210c11981bf192e320c112832f06b2326a011c00900463c0c01f803100ca0732018c0231e0600fc17682370a1600c4102879d1bfe00ec7818080807701940114031822e008e2b3800905da00fc285819700763e543da877f0062008c01e812b139a269c4e4808d1339008e01f856705da00ec011850b032e3e5404a40238ace00fc01182ed00763e5428581970f3a37fc05d80530442038c574405380a62a6a01dc567007e142c0cb800900460bb40438125039a08dc3dd879d0f1218cc12585010e9e1dbc3ca822f20ba185c2308c0504d2154417c803a810f159c01f82ed010e08dc01f850b032e02563ce8dff0103025404040878ace00fc285819700120bb411b879d1bfe) (ReplayFast.packedGroup 6 0x3453881fd0672007c00980191622165c0008acd05ce05d40108b5700222ba47fc8b1f08761e743da821b0f1a1bec5a884f11e8a09c46b080d1137204a42e38133061a020c23a819e8043005c00e800d003e004c00c8b110b2e000456682e702ea18947fc80211b02087c2d1856117c22d42010cb110b2e05d458f879d1bfe41ac17d401f802e000405b4019802e000405b801f000200841948abf134205d400c879d0e820b2c00840198002008419480190025008600f8017003a004401084751dba3742010c017003e2c7c21d89b90266004c0ba84510e82046c538401f802e0b04006401d800204bc00080fd1599005e0088013002e159c6e48e4308ea23c424789ff087605d450385951d6225da00dc8f1091e27fa00cc599149d005e00083270ace27aa009c01316a600041244013802e004c00d8b41003200740648b1c803b123c6e4401b9b92124400bc017127500660098b5500022b2c19d8ae6802f00041938aca8027282c2b6809a802328040008ac10652159c596400d941a00040ea40099f9227ba003c2711ac100060008007001a00245e4801100260d2c18c84a2802700040128019000e00340048bc90022004c0a1907d019a032c2e6800703fa13e43198001019a032c05f8029003201fc1d381990a9e0b8c80d40139792033405f908708660ac2008c2ed001204240008017069a41f4456800d0532004c4178d7100223862009c8bb1026004c07488ae802f0004004907d115a003414c908719ee00441768017103a187c0358bd8802f21d445d881311ba07a4462401391aa2362006c021001300040048888800f00040038109001a0004003824b0c6615848408856802322740f0859111a500363ea832b1059001e00080090fde0cac4688567103d000e2468187025a048a000c00700560bb400b8001002600340018ff904de00441d18e191462187c00d8bd88023005c0098001000e003431a814109f2008c199802705ea385434a8ec11a5206cc1f683eb0852041c0308395059e16a2003c013002e0004006801105da08b4034800903ca03ac0018a4302a204f43d487890c660a4c00340118012004c0068a3f0002005c0018ff901d60bb44ef859902a20042009c0170002004c00e82dd1e2610b401c401d803e004a00dc64f0162074c01b4013800200bc004800d002e00041768ff902a2000c0758013067e0042009c009001a005c0008ff901d60bb40a880030c66092c10b81131546004670c8fb517b10006176800d00020044004802b00c50046000800d0022034c130859905fe1874324800317b2166432486510d6a06940ff809d02fa23c2008c01700120034000806301a609842cc82ff000600fc07f8e188003005c006801105ba080400d80a9000215ac7898163085a00c2000c0a91dc2087c0018635001200740a8861d03be00040ef861d0006004c5ec401b802e004416e81c28003006c14f813f097e00041a9848500a9006e7a880e080270024109810b090202b44724011803e00340048294801b0bb400b802d003600340158013002202840de4011803600ac01a8013072600b400b800d1ff213e4319803305ea148c70a80e7008219fc68780111d7d01060fe8237058e066423a803d087226247588a22806707f41bb81d100664064448403383fa08dc163819908ea00f421c8d5f1445004e00b802d00360034015802309f218cc01a80130666009c17a8e151d820e9c1f6810700c2153a013c38107120d540aa4013804607f4090400d803600ac00b801b005a00d4006803f07c2005c0168035001a006c0198a4b145e188c0218411040200fc27c8633002601041ae8e150d2a01cc01383470d860574044825b03b20af42a78ed3107e24ec4b4831b0f25010e00b802d006a00342758017003600b401a8013840213e431980410d2a0574021801308c2021409d401386ae004a021c52103ea0834157404189f2039408282f4807f18cc08f8385021a009c01f82b906663b041d383ed1ace041c067403f8c6608040888e8507da01dc6b3816b0b8a033a01cc1fd0402128c1a38038807b0c44251400d8066240c5178a4b0c9200344c4403981b6109427540358212006e01680091482005c004811d143e00248038e050036054451f8a2911fa260c1d880588063109412a402d806200ac0168031803e005c01a9007006100d600f80350ace065a01ac009006a04fc25f856709322e144b2815f16ee2ee47844035802e002408e8b4a8067291c2cc89e4802f00cc5028017001200ac503401785da005c0198a01000605d41848035149216644f3403582ea0c2423e861f006a3d0c26087650ba629ba00bc017141a00ce01c8033001200ac59e4039803e00e201dc13300b900e60198009167900ce019802b003e00ca01ac17508fa130418487c3190a10dc3b285990b3e0acc07d80ed07ee22344478ef6806700cc001800905c200d4593847d09821d940fc8c84806b0024019817500060a5c1848b268067005c5a18033002e00240158b4a80670bb400b803314e22cb45ab8b530b321304311814d1ee500ce00b803180122d2a016c24b0aca18cc16e82c5005e01ec7e0822f00ea08ca015c6331eaa157401586331eaa157476182af00ae236a015c24b055d009e2208026803f0bb400f40279ea20842010c6330ac2082200fc6330ac2)) (q (ReplayFast.packedGroup 5 0x400189eb000e21dc2b58c6b000a10442d08acd158a2b3c3e58010800f000c2b58007000a00045628ed50ade226c1b8860d08ea2b3c55f80111eb60a0c77840098006001419483270012283450285691136191c320801b0022283c23a860d1de20a0c291400985ce000c2b5800900163b542b7889b0c1a11d47ad852500220ddc10f8df302de1cf46d1800510ee16844d881830025002e001832905ce29c4574844b022e2d5c1778b508013000c2b58327065200140008e43112a24f458f887718d60b740ee800c800b15740048005002e002c256400986ea0022005c44106d5002600b8009001e3af427540058aba001c00b800b091a0dac002800909f2149429180151be20e3c67381991c2a0b74251803d098d00565f18524801700242744005802e0024002855d0016149429586150c1a012c80781908017157400280170012003c10f8dc71a1e01247f085f30bf216842088425085a01fc662804509d211d476c848d0002006400a8b6700162d745ad81c715a1002e5b78001003e007456a800b16e5007e0008b7b00162b5a00ec3ad1c4a369c06e875909e21cc429183771d9d005600085a101f20d7400a833903de1e441948ace8033000400484e908ea17e421684250be6168400789b901f20d7400a833903de1e4419489a4800b0024002856b1df613aa002c00902c6001429540179e0a002600c856b03fa005c004401983fa001a00bc569002e1394323401789ce15a42488006802705bc4dd400f9fce2f6a006cfd7081204c42258e1a80170b9c0b78010801300044768008800f380c00e40059e5a13aa001c0130002005c00e800d0032001c0058329000a293c55e82270452087c4d08597109605d404e800f054e1e8c3988677003e104420b85dd158a000c75f8abf08ea00ea00fc2710b2e2ffc1d48d6101f22b242ba85de800f005c53880210032005c5888001159a004c0ba8007060a008c2178b43066235f4359801f06ba07ac05181b7137211d404e810f211630fc1bb8b1f1c76118a00fc1750026006400b8b110b2e001c01187a30cee0cc401082c90bc632b42d08551003e19845ab401f8b42007c00b80010026168c5a88c5517c2342c7f540238042005c0008acd0032003400e81fd09460b6c574833b16ae008c21984ea80470eec2bc40078042007c0098019002e2c442cb8001159a0b9c44a800d003a05d457489b9013a1e8c3da821b0e621bec5a88f45000e09c41d480d1181210345a181a90945008600f80130032005c588859700022b341738175067200845a18a71137235f43da809d0e661bec60483a915d2001e10d8f45000e2d42010c017003a) (ReplayFast.packedGroup 0 0x18001000a02da001ce05000500160018001001227ac43b85bb0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28905 : (runProg 6 (evenMask 217) (s28905,get4 s28905 0) p28905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h36 h46 h64 h94 h96 h100 h107 h111 h115
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4056 u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u78 78),(R (R (R (R Z5129 u20 20) u36 36) u100 100) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z191 u100 100),(R (R Z4485 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5266 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2252,(R Z7050 u111 111),Z2252,Z2252⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R Z4765 u20 20),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1344 28),(R Z5583 u93 93),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7316,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3594⟩,⟨⟨(R u28 Z565 28),(R (R Z4914 u20 20) u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1744,(R Z5799 u107 107),Z1744,Z1744⟩,⟨Z2764,Z7719,Z2764,Z2764⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4176 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z882 26),(R Z5153 u20 20),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2058,Z6893,Z2058,Z2058⟩,(R u57 Z3022 57)⟩,⟨⟨Z269,Z4541,Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5297 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,Z7090,Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z4806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u92 92),(R (R Z5671 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2602,Z7417,Z2602,Z2602⟩,Z3647⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4954 u36 36) u78 78) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1790 u36 36) u51 51),Z5851,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,Z2825,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z943 u51 51),(R Z5181 u20 20),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u121 Z2115 121),(R Z6914 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4624,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2407,Z7173,Z2407,Z2407⟩,Z3489⟩,⟨⟨(R Z490 u90 90),Z4853,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1577 u32 32),(R (R Z5690 u36 36) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u115 Z2658 115),Z7535,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3710⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5020 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1911,Z6471,Z1911,Z1911⟩,(R u115 Z2862 115),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,(R (R Z5234 u86 86) u93 93),Z1009,Z1009⟩,⟨(R (R Z2187 u110 110) u122 122),Z6978,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z336 7),(R (R Z4734 u78 78) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1228 96),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R Z544 u107 107),Z4888,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2696 115),(R Z7620 u111 111),(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R (R Z5069 u20 20) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1951,Z6758,Z1951,Z1951⟩,(R Z2900 u64 64),(R (R Z4004 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5134 u20 20) u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),Z6870,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4492 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5275 u86 86),Z1077,Z1077⟩,⟨(R Z2267 u36 36),Z7062,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4772 u36 36) u86 86) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1351 28),(R (R Z5655 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u121 Z2551 121),(R Z7329 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3608⟩,⟨⟨Z576,(R (R Z4919 u20 20) u78 78),Z576,Z576⟩,⟨Z1757,(R Z5812 u107 107),Z1757,Z1757⟩,⟨(R (R Z2770 u118 118) u125 125),Z7772,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,(R (R Z5159 u20 20) u107 107),Z906,Z906⟩,⟨Z2071,Z6897,Z2071,Z2071⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z295 u78 78),(R Z4556 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5302 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2320 u46 46),Z7106,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3443⟩,⟨⟨Z447,(R (R (R Z4814 u36 36) u93 93) u100 100),Z447,Z447⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7462,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3665⟩,⟨⟨Z615,(R (R Z4978 u78 78) u93 93),Z615,Z615⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,Z2839,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4322 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u115 Z950 115),(R Z5191 u20 20),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z324 71),Z4648,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5450 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2413,Z7190,Z2413,Z2413⟩,Z3503⟩,⟨⟨Z503,Z4866,Z503,Z503⟩,⟨(R u96 Z1585 96),(R (R Z5695 u36 36) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u115 Z2662 115),(R Z7558 u111 111),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3716⟩,⟨⟨Z705,(R Z5052 u78 78),Z705,Z705⟩,⟨Z1921,Z6720,Z1921,Z1921⟩,(R u115 Z2868 115),Z3883⟩⟩,⟨⟨⟨Z141,(R Z4384 u93 93),Z141,Z141⟩,⟨(R Z1018 u92 92),(R (R (R Z5251 u36 36) u86 86) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2196,Z7022,Z2196,Z2196⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R Z4750 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7259,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3563⟩,⟨⟨Z548,Z4899,Z548,Z548⟩,⟨(R u65 Z1692 65),Z5750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2703,Z7639,Z2703,Z2703⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R Z5088 u20 20) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6779,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2910,(R Z4016 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5139 u20 20) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6884,Z2030,Z2030⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4504 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R Z5282 u86 86) u107 107),Z1083,Z1083⟩,⟨Z2287,Z7076,Z2287,Z2287⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z4776 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R (R Z5661 u36 36) u100 100),Z1379,Z1379⟩,⟨Z2572,Z7347,Z2572,Z2572⟩,Z3612⟩,⟨⟨Z583,(R (R (R (R Z4925 u36 36) u78 78) u86 86) u100 100),Z583,Z583⟩,⟨(R Z1761 u100 100),Z5820,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2780 62),Z7808,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4196 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z914 u90 90),(R (R Z5164 u20 20) u107 107),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2078 u100 100),Z6901,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z304 7),(R Z4590 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5310 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7122,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3452⟩,⟨⟨Z458,(R (R Z4839 u36 36) u100 100),Z458,Z458⟩,⟨Z1464,(R (R Z5680 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u115 Z2645 115),(R Z7480 u111 111),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3675⟩,⟨⟨Z625,(R (R (R Z4995 u36 36) u78 78) u100 100),Z625,Z625⟩,⟨Z1893,Z5872,Z1893,Z1893⟩,(R Z2851 u51 51),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4334 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,(R Z5211 u86 86),Z964,Z964⟩,⟨(R (R Z2159 u46 46) u58 58),Z6932,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5462,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2426,Z7203,Z2426,Z2426⟩,Z3519⟩,⟨⟨Z518,(R Z4870 u107 107),Z518,Z518⟩,⟨Z1598,(R (R Z5703 u36 36) u100 100),Z1598,Z1598⟩,⟨Z2666,Z7572,Z2666,Z2666⟩,Z3729⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5059 u20 20) u86 86) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,Z6731,Z1925,Z1925⟩,Z2879,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4396 u93 93),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,(R (R (R Z5256 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨Z2212,Z7037,Z2212,Z2212⟩,Z3325⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4756 u20 20) u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5550 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3570⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4904 u20 20) u78 78) u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1700 65),(R Z5760 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u100 100),Z7674,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3780⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z5103 u20 20) u36 36) u93 93) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2925 u118 118) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4142 u20 20) u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5146 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u36 36),Z6888,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z261,(R Z4520 u107 107),Z261,Z261⟩,⟨(R Z1098 u30 30),(R Z5289 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2292 u100 100) u107 107),Z7084,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R Z4782 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R (R Z5666 u36 36) u100 100),Z1386,Z1386⟩,⟨(R Z2584 u58 58),(R Z7385 u111 111),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3635⟩,⟨⟨(R Z593 u92 92),(R (R Z4930 u78 78) u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1776,Z5836,Z1776,Z1776⟩,⟨(R u62 Z2787 62),(R Z7843 u111 111),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4220 u86 86) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z5175 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5421 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2403,(R Z7155 u111 111),Z2403,Z2403⟩,Z3470⟩,⟨⟨Z481,(R (R Z4845 u36 36) u100 100),Z481,Z481⟩,⟨Z1553,(R (R Z5685 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u115 Z2652 115),Z7508,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3694⟩,⟨⟨Z653,(R (R (R Z5000 u36 36) u78 78) u100 100),Z653,Z653⟩,⟨Z1900,Z6155,Z1900,Z1900⟩,Z2855,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4348,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R (R Z5229 u86 86) u93 93),Z1002,Z1002⟩,⟨Z2171,Z6955,Z2171,Z2171⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z332 71),Z4724,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1217 96),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2461,Z7221,Z2461,Z2461⟩,Z3531⟩,⟨⟨Z531,Z4876,Z531,Z531⟩,⟨(R u96 Z1640 96),Z5711,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u51 51),Z7599,(R (R (R Z2691 u20 20) u36 36) u51 51),(R (R (R Z2691 u20 20) u36 36) u51 51)⟩,Z3738⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5064 u20 20) u86 86) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1945 u46 46),Z6742,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2888,Z3990⟩⟩,⟨⟨⟨Z184,(R (R Z4472 u36 36) u100 100),Z184,Z184⟩,⟨Z1044,(R Z5260 u86 86),Z1044,Z1044⟩,⟨Z2245,Z7042,Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u71 Z365 71),(R Z4760 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5571 u93 93),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7299,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3585⟩,⟨⟨(R u28 Z558 28),(R (R Z4910 u20 20) u78 78),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨Z2741,Z7699,Z2741,Z2741⟩,Z3795⟩,⟨⟨(R u96 Z794 96),(R (R Z5113 u20 20) u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2930 u118 118) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4064 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z5130 u20 20) u36 36) u100 100),Z811,Z811⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z192 u100 100),(R (R Z4486 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1072 u86 86),(R Z5267 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2254,Z7054,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R Z4766 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1346 28),(R Z5586 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7317 u111 111),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3595⟩,⟨⟨(R u28 Z566 28),(R (R Z4915 u20 20) u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1746,(R Z5800 u107 107),Z1746,Z1746⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7720 u111 111),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4177 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z884 26),(R Z5155 u20 20),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2059,Z6894,Z2059,Z2059⟩,(R u57 Z3030 57)⟩,⟨⟨Z270,Z4544,Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5299 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,Z7091,Z2313,Z2313⟩,Z3428⟩,⟨⟨Z436,Z4807,Z436,Z436⟩,⟨(R Z1391 u92 92),(R (R (R Z5672 u36 36) u100 100) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7428,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3649⟩,⟨⟨Z599,(R Z4962 u78 78),Z599,Z599⟩,⟨(R Z1791 u51 51),Z5852,(R Z1791 u51 51),(R Z1791 u51 51)⟩,Z2827,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R Z5182 u20 20),Z945,Z945⟩,⟨(R u121 Z2117 121),Z6918,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4636,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5446 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2409,Z7176,Z2409,Z2409⟩,Z3498⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4858,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1578 u32 32),(R (R Z5691 u36 36) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u115 Z2659 115),Z7544,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3712⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5027 u78 78) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1914,Z6713,Z1914,Z1914⟩,(R u115 Z2863 115),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4366,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,(R (R (R Z5247 u36 36) u86 86) u100 100),Z1012,Z1012⟩,⟨(R (R Z2188 u110 110) u122 122),Z6986,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4739 u36 36) u78 78) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u86 86),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7235 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3548⟩,⟨⟨(R Z545 u107 107),Z4891,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1666 1),Z5742,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u115 Z2697 115),(R Z7624 u111 111),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3759⟩,⟨⟨(R u71 Z739 71),(R (R Z5070 u20 20) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,(R Z2902 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4086 u78 78) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2016 71),(R Z6871 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4500 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5276 u86 86),Z1079,Z1079⟩,⟨Z2280,(R Z7065 u111 111),Z2280,Z2280⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R Z4773 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5657 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2560,Z7334,Z2560,Z2560⟩,Z3609⟩,⟨⟨Z577,(R (R Z4920 u20 20) u78 78),Z577,Z577⟩,⟨Z1758,(R Z5814 u107 107),Z1758,Z1758⟩,⟨(R Z2771 u125 125),Z7782,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4183 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z5161 u20 20) u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2072,(R Z6898 u111 111),Z2072,Z2072⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4560,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1143 7),(R Z5307 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,Z7107,Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u26 Z452 26),(R Z4820 u93 93),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7468,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3666⟩,⟨⟨Z620,(R (R (R Z4991 u36 36) u78 78) u100 100),Z620,Z620⟩,⟨Z1876,Z5862,Z1876,Z1876⟩,(R Z2846 u51 51),Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4324 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u115 Z952 115),(R Z5192 u20 20),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z2145,Z6924,Z2145,Z2145⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z325 71),Z4668,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5451 u36 36) u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2415,Z7195,Z2415,Z2415⟩,Z3505⟩,⟨⟨Z514,Z4867,Z514,Z514⟩,⟨(R u96 Z1586 96),(R (R Z5696 u36 36) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u115 Z2663 115),(R Z7561 u111 111),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3718⟩,⟨⟨(R u7 Z707 7),(R Z5054 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1922,Z6723,Z1922,Z1922⟩,(R u115 Z2869 115),Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4386 u93 93) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1020 u92 92),(R (R (R Z5252 u36 36) u86 86) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2198,Z7023,Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u7 Z342 7),(R (R Z4751 u20 20) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5531 u36 36) u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z7262 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3566⟩,⟨⟨(R u28 Z549 28),Z4901,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1694 65),(R Z5755 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2705,Z7654,Z2705,Z2705⟩,Z3775⟩,⟨⟨Z758,(R (R (R Z5090 u20 20) u36 36) u100 100),Z758,Z758⟩,⟨(R (R Z1975 u110 110) u118 118),Z6787,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2911,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4116 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5141 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2033,Z6885,Z2033,Z2033⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4506 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R (R Z5283 u86 86) u107 107),Z1086,Z1086⟩,⟨(R (R Z2289 u100 100) u107 107),Z7078,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z4778 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R (R (R Z5663 u36 36) u100 100) u107 107),Z1381,Z1381⟩,⟨Z2576,Z7364,Z2576,Z2576⟩,Z3613⟩,⟨⟨Z585,(R (R Z4926 u78 78) u86 86),Z585,Z585⟩,⟨(R Z1762 u100 100),Z5821,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2781 62),(R Z7812 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3826⟩⟩,⟨⟨⟨Z35,(R (R Z4200 u86 86) u93 93),Z35,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5165 u20 20),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2079 u100 100),Z6902,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u7 Z305 7),(R Z4592 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5311 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7124,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3456⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R (R Z5681 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u115 Z2646 115),Z7495,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3677⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4996 u36 36) u78 78) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1895,Z6007,Z1895,Z1895⟩,(R u115 Z2852 115),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R Z5215 u86 86),Z997,Z997⟩,⟨(R (R Z2161 u46 46) u58 58),Z6938,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u71 Z329 71),Z4712,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5466,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2427,Z7204,Z2427,Z2427⟩,Z3521⟩,⟨⟨Z519,(R Z4873 u107 107),Z519,Z519⟩,⟨(R Z1605 u93 93),(R (R Z5705 u36 36) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2677,(R Z7575 u111 111),Z2677,Z2677⟩,Z3733⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5061 u20 20) u36 36) u86 86) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,Z2881,(R Z3978 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4408 u93 93),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1025,(R (R (R Z5257 u36 36) u86 86) u100 100),Z1025,Z1025⟩,⟨Z2213,Z7038,Z2213,Z2213⟩,Z3326⟩,⟨⟨(R u71 Z362 71),(R Z4757 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R Z5553 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),(R Z7287 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨Z555,(R (R Z4906 u20 20) u78 78),Z555,Z555⟩,⟨(R u65 Z1701 65),Z5766,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R Z7675 u111 111),Z2719,Z2719⟩,Z3782⟩,⟨⟨Z780,(R (R (R Z5106 u20 20) u93 93) u107 107),Z780,Z780⟩,⟨(R u7 Z1984 7),Z6800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2926 u118 118) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4144 u20 20) u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5147 u20 20),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u36 36),Z6889,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3018⟩,⟨⟨Z264,Z4524,Z264,Z264⟩,⟨(R Z1101 u30 30),(R Z5290 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2293 u100 100) u107 107),Z7086,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R Z4783 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R (R Z5668 u36 36) u100 100),Z1387,Z1387⟩,⟨(R Z2585 u58 58),(R Z7392 u111 111),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3642⟩,⟨⟨(R Z595 u92 92),(R (R Z4934 u78 78) u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1787 u36 36),Z5837,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 Z2789 62),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z5177 u20 20),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u57 Z2086 57),Z6909,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z316 7),(R Z4616 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5427 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2404,Z7158,Z2404,Z2404⟩,Z3471⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4846 u36 36) u100 100),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1566,(R (R Z5686 u36 36) u100 100),Z1566,Z1566⟩,⟨(R u115 Z2655 115),Z7516,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3696⟩,⟨⟨Z654,(R (R (R Z5001 u36 36) u78 78) u100 100),Z654,Z654⟩,⟨Z1902,Z6271,Z1902,Z1902⟩,(R u115 Z2856 115),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R (R Z5231 u86 86) u93 93),Z1003,Z1003⟩,⟨Z2177,Z6965,Z2177,Z2177⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z333 71),Z4730,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1225 96),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2463,(R Z7224 u111 111),Z2463,Z2463⟩,Z3534⟩,⟨⟨Z540,Z4877,Z540,Z540⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5715,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7602 u111 111),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u20 20) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1948 u46 46),Z6744,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2890,Z3992⟩⟩,⟨⟨⟨Z188,(R (R (R Z4478 u36 36) u100 100) u107 107),Z188,Z188⟩,⟨Z1046,(R Z5262 u86 86),Z1046,Z1046⟩,⟨Z2246,Z7044,Z2246,Z2246⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z4761 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5574 u93 93),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u121 Z2538 121),Z7301,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨(R u28 Z560 28),(R (R Z4911 u20 20) u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1735 u36 36),Z5784,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2744,Z7706,Z2744,Z2744⟩,Z3799⟩,⟨⟨(R u96 Z801 96),(R (R Z5114 u20 20) u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u7 Z1992 7),Z6823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2938 57),(R (R Z4052 u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4068 u78 78) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5131 u20 20) u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),(R Z6866 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z194,(R (R Z4487 u36 36) u100 100),Z194,Z194⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5271 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2258,Z7055,Z2258,Z2258⟩,Z3359⟩,⟨⟨Z386,(R Z4767 u20 20),Z386,Z386⟩,⟨(R u28 Z1347 28),(R (R Z5653 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7320,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3596⟩,⟨⟨Z573,(R (R Z4917 u20 20) u78 78),Z573,Z573⟩,⟨Z1755,(R Z5805 u107 107),Z1755,Z1755⟩,⟨(R (R Z2767 u118 118) u125 125),Z7721,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4179 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5156 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2064,Z6895,Z2064,Z2064⟩,(R u57 Z3031 57)⟩,⟨⟨Z286,Z4548,Z286,Z286⟩,⟨(R u7 Z1137 7),(R Z5300 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2316 u46 46),(R Z7092 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3430⟩,⟨⟨Z440,Z4810,Z440,Z440⟩,⟨(R Z1392 u92 92),(R (R (R Z5673 u36 36) u100 100) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7438,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3651⟩,⟨⟨Z605,(R Z4965 u78 78),Z605,Z605⟩,⟨(R u115 Z1803 115),Z5857,(R u115 Z1803 115),(R u115 Z1803 115)⟩,Z2829,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u115 Z947 115),(R Z5188 u20 20),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u121 Z2119 121),Z6919,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u71 Z321 71),Z4644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5447 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2411,Z7182,Z2411,Z2411⟩,Z3500⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4862,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1579,(R (R Z5692 u36 36) u100 100),Z1579,Z1579⟩,⟨(R u115 Z2660 115),Z7550,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3713⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5040 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1919,Z6717,Z1919,Z1919⟩,(R u115 Z2864 115),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4368,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1015,(R (R (R Z5248 u36 36) u86 86) u100 100),Z1015,Z1015⟩,⟨Z2193,Z6988,Z2193,Z2193⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4745 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R (R Z5528 u36 36) u93 93) u100 100),Z1235,Z1235⟩,⟨Z2498,Z7242,Z2498,Z2498⟩,Z3550⟩,⟨⟨Z546,Z4892,Z546,Z546⟩,⟨(R u1 Z1672 1),Z5747,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2699 115),(R Z7627 u111 111),(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z3760⟩,⟨⟨(R u71 Z742 71),(R (R Z5071 u20 20) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6761 u111 111),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2903 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5136 u20 20) u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R Z6875 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4501 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R (R Z5277 u86 86) u107 107),Z1080,Z1080⟩,⟨Z2281,Z7068,Z2281,Z2281⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z4774 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R (R Z5659 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2561,Z7337,Z2561,Z2561⟩,Z3610⟩,⟨⟨Z579,(R (R Z4922 u78 78) u86 86),Z579,Z579⟩,⟨(R Z1759 u100 100),(R Z5815 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 Z2774 62),(R Z7784 u111 111),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5162 u20 20) u107 107),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2076,Z6899,Z2076,Z2076⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4564,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),(R Z5308 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7112,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3446⟩,⟨⟨Z453,(R Z4824 u93 93),Z453,Z453⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R (R Z5678 u36 36) u100 100) u107 107),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u115 Z2642 115),Z7474,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3670⟩,⟨⟨Z621,(R (R (R Z4992 u36 36) u78 78) u100 100),Z621,Z621⟩,⟨Z1879,Z5869,Z1879,Z1879⟩,(R Z2848 u51 51),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u115 Z958 115),(R (R Z5208 u86 86) u93 93),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2151,Z6926,Z2151,Z2151⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4670,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5452 u36 36) u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2423,Z7196,Z2423,Z2423⟩,Z3506⟩,⟨⟨Z515,(R Z4868 u107 107),Z515,Z515⟩,⟨(R u96 Z1588 96),(R (R Z5697 u36 36) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u115 Z2664 115),Z7563,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3719⟩,⟨⟨(R u7 Z710 7),(R Z5056 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,Z6725,Z1923,Z1923⟩,Z2875,Z3914⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4388 u93 93) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1021 u92 92),(R (R (R Z5254 u36 36) u86 86) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2204,(R Z7024 u111 111),Z2204,Z2204⟩,Z3322⟩,⟨⟨(R u7 Z343 7),(R Z4753 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1253 57),(R Z5541 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7266,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3568⟩,⟨⟨Z551,Z4902,Z551,Z551⟩,⟨(R u65 Z1695 65),(R Z5758 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2707,Z7667,Z2707,Z2707⟩,Z3776⟩,⟨⟨Z771,(R Z5098 u20 20),Z771,Z771⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6790 u111 111),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2914,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4118 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5142 u20 20),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2038,Z6886,Z2038,Z2038⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4508 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5284 u86 86) u107 107),Z1088,Z1088⟩,⟨(R (R Z2290 u100 100) u107 107),Z7082,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R Z4780 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R (R Z5664 u36 36) u100 100),Z1384,Z1384⟩,⟨(R Z2581 u58 58),Z7383,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3620⟩,⟨⟨Z587,(R (R Z4927 u78 78) u86 86),Z587,Z587⟩,⟨(R Z1764 u100 100),Z5833,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 Z2783 62),Z7814,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4208 u36 36) u86 86) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5172 u20 20),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2081 u100 100),Z6903,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3071⟩,⟨⟨(R u7 Z306 7),(R Z4596 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5312 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7139,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3458⟩,⟨⟨Z462,(R (R Z4842 u36 36) u100 100),Z462,Z462⟩,⟨(R Z1470 u30 30),(R (R Z5683 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u115 Z2649 115),(R Z7498 u111 111),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3689⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4998 u36 36) u78 78) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1897,Z6031,Z1897,Z1897⟩,Z2853,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R (R (R Z5223 u36 36) u86 86) u93 93) u100 100),Z999,Z999⟩,⟨(R (R Z2162 u46 46) u58 58),Z6940,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R u71 Z330 71),Z4716,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1213 96),Z5486,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2454,Z7209,Z2454,Z2454⟩,Z3522⟩,⟨⟨Z522,(R Z4874 u107 107),Z522,Z522⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5706 u36 36) u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u51 51),Z7582,(R (R (R Z2689 u20 20) u36 36) u51 51),(R (R (R Z2689 u20 20) u36 36) u51 51)⟩,Z3735⟩,⟨⟨(R u7 Z719 7),(R (R Z5062 u20 20) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,Z2884,(R Z3980 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4416 u93 93),Z179,Z179⟩,⟨Z1028,(R Z5258 u86 86),Z1028,Z1028⟩,⟨Z2242,Z7040,Z2242,Z2242⟩,Z3328⟩,⟨⟨(R u71 Z363 71),(R Z4758 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5564 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2515 57),Z7293,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3581⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4907 u20 20) u78 78) u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z7679 u111 111),Z2735,Z2735⟩,Z3783⟩,⟨⟨(R Z783 u32 32),(R (R Z5108 u20 20) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1986 7),(R Z6803 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2927 u118 118),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u20 20) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5150 u20 20),Z859,Z859⟩,⟨Z2054,Z6890,Z2054,Z2054⟩,(R u57 Z3019 57)⟩,⟨⟨Z267,Z4532,Z267,Z267⟩,⟨(R Z1102 u30 30),(R Z5295 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2294 u100 100),Z7088,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R (R Z4801 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),(R (R Z5669 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2586 u58 58),Z7405,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3644⟩,⟨⟨(R Z596 u92 92),(R (R Z4935 u78 78) u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1788 u36 36) u51 51),Z5842,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u62 Z2790 62),Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z5179 u20 20),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u57 Z2089 57),Z6911,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z317 7),(R Z4618 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5443 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2405,Z7163,Z2405,Z2405⟩,Z3472⟩,⟨⟨(R Z488 u78 78),(R (R Z4847 u36 36) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1568,(R (R Z5687 u36 36) u100 100),Z1568,Z1568⟩,⟨(R u115 Z2656 115),Z7518,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3707⟩,⟨⟨Z657,(R Z5015 u78 78),Z657,Z657⟩,⟨Z1903,Z6395,Z1903,Z1903⟩,(R u115 Z2857 115),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4360,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R (R Z5232 u86 86) u93 93),Z1006,Z1006⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6968 u111 111),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3255⟩,⟨⟨Z334,Z4732,Z334,Z334⟩,⟨(R u96 Z1226 96),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2472,Z7227,Z2472,Z2472⟩,Z3545⟩,⟨⟨(R Z541 u107 107),Z4881,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5723 u107 107),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u115 Z2693 115),Z7618,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3741⟩,⟨⟨(R u7 Z725 7),(R (R Z5066 u20 20) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1949 u46 46),Z6748,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2897,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z4480 u36 36) u100 100) u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1047,(R Z5264 u86 86),Z1047,Z1047⟩,⟨Z2248,Z7047,Z2248,Z2248⟩,Z3352⟩,⟨⟨(R u71 Z367 71),(R Z4762 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5576 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2541 121),Z7308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4912 u20 20) u78 78) u107 107),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1736 u36 36),(R Z5793 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2757,Z7712,Z2757,Z2757⟩,Z3800⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5127 u20 20) u36 36) u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1993 7),Z6833,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),(R (R Z4053 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4076 u36 36) u78 78) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5132 u20 20) u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),Z6869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4488 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5274 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2261,Z7060,Z2261,Z2261⟩,Z3373⟩,⟨⟨Z387,(R (R Z4770 u86 86) u93 93),Z387,Z387⟩,⟨(R u28 Z1349 28),(R (R (R Z5654 u36 36) u100 100) u107 107),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2550 121),Z7326,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩,⟨⟨Z574,(R (R Z4918 u20 20) u78 78),Z574,Z574⟩,⟨Z1756,(R Z5806 u107 107),Z1756,Z1756⟩,⟨(R (R Z2769 u118 118) u125 125),Z7722,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4181 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R (R Z5158 u20 20) u107 107),Z894,Z894⟩,⟨Z2070,Z6896,Z2070,Z2070⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4554 u107 107),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),(R Z5301 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2318 u46 46),Z7101,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3441⟩,⟨⟨(R u26 Z446 26),Z4812,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R Z2610 u122 122),Z7455,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3663⟩,⟨⟨Z609,(R (R Z4977 u78 78) u93 93),Z609,Z609⟩,⟨(R (R Z1813 u100 100) u107 107),Z5858,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2833,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4321 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R Z5190 u20 20),Z948,Z948⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4646,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5448 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2412,(R Z7185 u111 111),Z2412,Z2412⟩,Z3501⟩,⟨⟨Z493,Z4865,Z493,Z493⟩,⟨(R u96 Z1584 96),(R (R Z5694 u36 36) u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u115 Z2661 115),Z7552,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3715⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1920,Z6719,Z1920,Z1920⟩,Z2865,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),(R (R (R (R Z5249 u36 36) u86 86) u100 100) u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2194,Z7003,Z2194,Z2194⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4749 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z7245 u111 111),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3551⟩,⟨⟨Z547,Z4893,Z547,Z547⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2701 115),Z7637,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R (R Z5072 u20 20) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1973 u118 118),Z6773,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2904 u64 64),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4096 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5137 u20 20) u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),(R Z6878 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4503 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5278 u86 86) u107 107),Z1082,Z1082⟩,⟨Z2284,Z7074,Z2284,Z2284⟩,Z3384⟩,⟨⟨(R u1 Z405 1),(R (R Z4775 u86 86) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1378,(R (R Z5660 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2563,(R Z7340 u111 111),Z2563,Z2563⟩,Z3611⟩,⟨⟨Z581,(R (R (R Z4923 u78 78) u86 86) u93 93),Z581,Z581⟩,⟨(R Z1760 u100 100),(R Z5816 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2777 62),(R Z7788 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4188 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u86 86),(R (R Z5163 u20 20) u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2077 u100 100),Z6900,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 (R u115 Z3055 115) 121)⟩,⟨⟨(R u7 Z302 7),Z4584,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5309 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7114,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3447⟩,⟨⟨(R u26 Z456 26),(R (R Z4838 u36 36) u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1461,(R (R (R Z5679 u36 36) u100 100) u107 107),Z1461,Z1461⟩,⟨(R u115 Z2643 115),(R Z7476 u111 111),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3671⟩,⟨⟨Z623,(R (R (R (R Z4993 u36 36) u78 78) u100 100) u107 107),Z623,Z623⟩,⟨Z1888,Z5871,Z1888,Z1888⟩,(R Z2850 u51 51),Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u115 Z961 115),(R (R (R Z5210 u36 36) u86 86) u100 100),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6929 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4672,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R (R Z5453 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2425,(R Z7199 u111 111),Z2425,Z2425⟩,Z3517⟩,⟨⟨Z517,(R Z4869 u107 107),Z517,Z517⟩,⟨(R u96 Z1589 96),(R (R Z5702 u36 36) u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u115 Z2665 115),Z7569,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3722⟩,⟨⟨(R u7 Z713 7),(R (R Z5058 u20 20) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,Z2878,Z3942⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4392 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1022 u92 92),(R (R (R Z5255 u36 36) u86 86) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2207,(R Z7031 u111 111),Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u7 Z344 7),(R (R Z4754 u20 20) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1254 57),(R Z5549 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7267,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3569⟩,⟨⟨(R u28 Z552 28),Z4903,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1698 65),(R Z5759 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,Z7673,Z2710,Z2710⟩,Z3778⟩,⟨⟨Z773,(R Z5100 u20 20),Z773,Z773⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,Z2923,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4136 u20 20) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5145 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2044,Z6887,Z2044,Z2044⟩,(R u121 Z2963 121)⟩,⟨⟨Z247,(R (R Z4510 u36 36) u100 100),Z247,Z247⟩,⟨Z1092,(R Z5285 u86 86),Z1092,Z1092⟩,⟨(R Z2291 u107 107),Z7083,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R Z4781 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,(R (R Z5665 u36 36) u100 100),Z1385,Z1385⟩,⟨(R Z2582 u58 58),Z7384,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3633⟩,⟨⟨Z590,(R (R (R Z4928 u78 78) u86 86) u107 107),Z590,Z590⟩,⟨Z1765,Z5835,Z1765,Z1765⟩,⟨(R u62 Z2786 62),(R Z7827 u111 111),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4216 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5174 u20 20),Z917,Z917⟩,⟨(R Z2082 u100 100),Z6905,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3079⟩,⟨⟨(R u7 Z314 7),(R Z4608 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2402,Z7148,Z2402,Z2402⟩,Z3469⟩,⟨⟨Z470,(R (R Z4843 u36 36) u100 100),Z470,Z470⟩,⟨(R Z1472 u30 30),(R (R Z5684 u36 36) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u115 Z2651 115),Z7506,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3691⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4999 u36 36) u78 78) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1899,Z6115,Z1899,Z1899⟩,Z2854,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4344,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R (R Z5228 u86 86) u93 93),Z1000,Z1000⟩,⟨Z2164,Z6953,Z2164,Z2164⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z331 71),Z4720,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1215,Z5504,Z1215,Z1215⟩,⟨Z2459,(R Z7212 u111 111),Z2459,Z2459⟩,Z3524⟩,⟨⟨Z525,(R Z4875 u107 107),Z525,Z525⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5707 u36 36) u100 100),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u51 51),(R Z7585 u111 111),(R (R (R Z2690 u20 20) u36 36) u51 51),(R (R (R Z2690 u20 20) u36 36) u51 51)⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R (R Z5063 u20 20) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,Z2885,(R Z3984 u86 86)⟩⟩,⟨⟨⟨Z181,(R Z4418 u93 93),Z181,Z181⟩,⟨Z1032,(R (R Z5259 u86 86) u107 107),Z1032,Z1032⟩,⟨Z2243,Z7041,Z2243,Z2243⟩,Z3335⟩,⟨⟨(R u71 Z364 71),(R (R Z4759 u20 20) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5565 u93 93),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u57 Z2516 57),Z7294,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3582⟩,⟨⟨Z557,(R (R (R (R Z4909 u20 20) u36 36) u78 78) u100 100),Z557,Z557⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨Z2740,(R Z7682 u111 111),Z2740,Z2740⟩,Z3793⟩,⟨⟨(R u96 Z790 96),(R (R Z5111 u20 20) u93 93),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u7 Z1987 7),Z6812,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2928 u118 118) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5151 u20 20),Z864,Z864⟩,⟨(R Z2055 u36 36),Z6892,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z268,Z4540,Z268,Z268⟩,⟨Z1129,(R Z5296 u86 86),Z1129,Z1129⟩,⟨Z2295,Z7089,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z4803,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),(R (R Z5670 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2590,(R Z7408 u111 111),Z2590,Z2590⟩,Z3645⟩,⟨⟨(R Z597 u92 92),(R (R Z4952 u78 78) u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1789 u36 36) u51 51),Z5848,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R u62 Z2792 62),Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z5180 u20 20),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u57 Z2095 57),Z6912,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4620 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5444 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2406,(R Z7167 u111 111),Z2406,Z2406⟩,Z3473⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4848 u36 36) u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1574 u32 32),(R (R Z5689 u36 36) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u115 Z2657 115),Z7533,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3708⟩,⟨⟨Z663,(R Z5019 u78 78),Z663,Z663⟩,⟨Z1905,Z6427,Z1905,Z1905⟩,(R u115 Z2858 115),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R (R Z5233 u86 86) u93 93),Z1008,Z1008⟩,⟨(R (R Z2185 u110 110) u122 122),Z6976,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R Z4733 u20 20) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1227,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1227,Z1227⟩,⟨(R (R Z2475 u46 46) u64 64),Z7229,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R Z543 u107 107),Z4882,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R u115 Z2694 115),Z7619,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3754⟩,⟨⟨(R u71 Z733 71),(R (R Z5067 u20 20) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1950 u46 46),Z6749,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2899 u64 64),(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4484 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5265 u86 86),Z1049,Z1049⟩,⟨Z2249,Z7049,Z2249,Z2249⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z4764 u20 20),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1343 28),(R Z5582 u93 93),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u121 Z2542 121),Z7314,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨(R u28 Z563 28),(R (R Z4913 u20 20) u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1743,(R Z5794 u107 107),Z1743,Z1743⟩,⟨Z2761,Z7718,Z2761,Z2761⟩,Z3801⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1995 7),Z6850,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57),(R (R Z4055 u78 78) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28905 ok28905)
