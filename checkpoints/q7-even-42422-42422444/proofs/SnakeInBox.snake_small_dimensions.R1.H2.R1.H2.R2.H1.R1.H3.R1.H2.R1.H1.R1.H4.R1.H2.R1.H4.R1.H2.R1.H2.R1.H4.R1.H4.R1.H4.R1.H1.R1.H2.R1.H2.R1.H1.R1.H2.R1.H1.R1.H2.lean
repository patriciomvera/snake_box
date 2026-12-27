import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s34329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 1053967664244621336) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 8855355991966666555450) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323))) (node (node (lf 756683911430455428) (lf 3539315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875298467) (lf 774711499716657192) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 126458870415456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 7305631306099873546252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715081) (lf 12080701492) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8043699245025388494892) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1026932873280389196) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 7010501420816051503126) (lf 958517) (lf 958517))) (node (node (lf 2214797321) (lf 1144006672784883736) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 8412697181293080428596) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034163412) (lf 1035953266674679908) (lf 15034163412) (lf 15034163412)) (node (lf 3162391) (lf 7231979452087373643814) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8855211860285916020764) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 8634112156672061128762) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604253569890156580) (lf 7674611221371986198536) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 139649252048936) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 16107110512) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734823) (lf 972886380558991372) (lf 17114734823) (lf 17114734823))) (node (node (lf 10403111059) (lf 1144016569262653498) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 8412724198492798189612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7231844337501482516506) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 981883680853491736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120606745) (lf 117659958689846) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034775) (lf 720652914447876108) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 972881984928333872) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 112160655638556) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 983112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 5534689831825006821388) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 102263909990424) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 810742498980167724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1144031961552699464) (lf 14027448523) (lf 14027448523)) (node (lf 1144042963649282222) (lf 972862191839690772) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 117108525670533) (lf 1138808) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1008923972329013334) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783935) (lf 972888580521803802) (lf 17114783935) (lf 17114783935))) (node (node (lf 10537361557) (lf 15033171992) (lf 10537361557) (lf 10537361557)) (node (lf 105015911211163) (lf 8412670160794827784246) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 936856482887630916) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 972891882009526342) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 8043735265026314502172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1477224663142137864) (lf 139652204838996) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175128745) (lf 7453160222693544607756) (lf 16175128745) (lf 16175128745))) (node (node (lf 1695919) (lf 954848891969896476) (lf 1695919) (lf 1695919)) (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 139646433427528) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007715) (lf 7674701299961603538964) (lf 1007715) (lf 1007715))) (node (node (lf 84023517546408279848181766) (lf 128652189565034) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170901) (lf 954862082686779444) (lf 12148170901) (lf 12148170901)) (node (lf 135804653068487) (lf 1026940569861783642) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 972886381901168672) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1026937269984591896) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 1080963974181027894) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 7010429355525432049672) (lf 53332689952801) (lf 53332689952801)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 126451891093528) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 8634031091878768312378) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 8486322024707362447494) (lf 9371720700947792756776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7674584201973245181964) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 954862086377865268) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 8855355984270085161004) (lf 1450159) (lf 1450159)) (node (lf 6107586627) (lf 9371981929517390020684) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 7674701301061115166742) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 94562832187416) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161174) (lf 8634103146174271488052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696389844703002698) (lf 9371999957110039068772) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293463) (lf 7674728331454972461094) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8043591149838238384156) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 9371999934020294885434) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789605) (lf 972874285662470152) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 9371900844932887904296) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260804) (lf 1026932871938015304) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114685671) (lf 5903633724897170210836) (lf 17114685671) (lf 17114685671))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 8855464070661142249516) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308434414017740820) (lf 8855473099850629562452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 972865490777276442) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 1026920777309929496) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 909809595953266710) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 999917876343980080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 123155772080156) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 126457528238156) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892519) (lf 6124985642184786214924) (lf 1892519) (lf 1892519))) (node (node (lf 1187975) (lf 112159514787864) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 8043600165833586163756) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 1144034160575987784) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 7231844334202947633172) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 954848892909928580) (lf 1053954472319729740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 9371972927815693402198) (lf 122610110882003) (lf 122610110882003)) (node (lf 3187075) (lf 972868789714862112) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 16107044888) (lf 10537312397) (lf 10537312397)) (node (lf 1532061) (lf 9371900852629469298742) (lf 1532061) (lf 1532061)) (node (lf 140202833862815) (lf 5903588682303826657288) (lf 140202833862815) (lf 140202833862815)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 8855419025868775440412) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 128657222615126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15436906664) (lf 6272586616372495335436) (lf 15436906664) (lf 15436906664))) (node (node (lf 2214731789) (lf 1080949681804935196) (lf 2214731789) (lf 2214731789)) (node (lf 11879686315) (lf 126455380754476) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298454544) (lf 8855392030659290234956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 972886381095862292) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 10469212184) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309031) (lf 98964100153396) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 8855491117547673960538) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1026938369496236056) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833775) (lf 112162668904506) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025179345) (lf 7010438362724686807048) (lf 123710025179345) (lf 123710025179345)) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 123156108132508) (lf 131949449314328) (lf 123156108132508) (lf 123156108132508)) (node (lf 8338874188302428700867) (lf 8412697184591615311930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7674584199774221926408) (lf 15772442819) (lf 15772442819))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 11274879016) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 139653278580836) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 972870987395973132) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 12214919222) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8634031084182186917932) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1144026463994839116) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 7674728322658879438870) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194837147) (lf 1026915279751708696) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421737) (lf 8855491096656953032756) (lf 3691421737) (lf 3691421737)) (node (lf 122610245066907) (lf 1053968764695822438) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7231979454286396899370) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 14227767368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 972881982243979272) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 9060286475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653541) (lf 9371927866530652176424) (lf 11879653541) (lf 11879653541)) (node (lf 114362968211596) (lf 963886874261880904) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114685615) (lf 7674521155976508391444) (lf 17114685615) (lf 17114685615))) (node (node (lf 29139004497941) (lf 15301959780) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328744) (lf 1035922480349102124) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 1053958869091172436) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 972868789312208922) (lf 1007725) (lf 1007725))) (node (node (lf 18143888187405) (lf 12482723864) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 139650191573046) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105784551419033653416149022) (lf 118757994225696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7674737351848366751806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 131951865233436) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 139651667968076) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007367) (lf 7231790286609372577804) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302667) (lf 123154631229464) (lf 1302667) (lf 1302667)) (node (lf 8633913990596238000266) (lf 102266124582956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695943) (lf 125352379449416) (lf 1695943) (lf 1695943)) (node (lf 16174948529) (lf 972865490374623252) (lf 16174948529) (lf 16174948529))) (node (node (lf 954862087519248516) (lf 116557561659476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824099) (lf 123157382692916) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 1053959968602800214) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260675) (lf 7231979448788838760480) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 8053653528) (lf 2214846487) (lf 2214846487)) (node (lf 102266662387868) (lf 9371954895824997842998) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202699579551) (lf 7231754255613330292744) (lf 140202699579551) (lf 140202699579551)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 8855473069064303984668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 123159932829786) (lf 129206509478091) (lf 129206509478091)) (node (lf 59930564976683) (lf 7305604284502109274124) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5435957257) (lf 1026913083346157608) (lf 5435957257) (lf 5435957257)) (node (lf 11611185293) (lf 139649520484396) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353741) (lf 963882478497087564) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 999917874464931860) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 1080949679992307736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 918833288083767348) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 9372026973210245202010) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 972870989006585892) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1008926169741606936) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196298398) (lf 125356808634426) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123709958062288) (lf 972859992011096072) (lf 123709958062288) (lf 123709958062288)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 8634103149472806371386) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 7305658325498614562824) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782921) (lf 125355600674856) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 139653412798566) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175161575) (lf 7674701295563557027852) (lf 16175161575) (lf 16175161575))) (node (node (lf 10134659219) (lf 981886982677020730) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 963864886311043116) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 981901275053113428) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 999917874599149590) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 1144008871808172056) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623145) (lf 9371783759039157452854) (lf 8120623145) (lf 8120623145)) (node (lf 122060489179290) (lf 1144046255204139120) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391773) (lf 7674728333653995716650) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 7822257242551085383708) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 15301640264) (lf 56630687899719) (lf 56630687899719)) (node (lf 1612353544697692198) (lf 972886380290555912) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 253963) (lf 94567328481304) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 9371999924124690235432) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 116556286296136) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262452797614) (lf 7010456383720266088468) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 83417800140907063963435012) (lf 16107266160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 1080958476622889004) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761551593620) (lf 8855419057754612645974) (lf 118761551593620) (lf 118761551593620)) (node (lf 1720444884832141374) (lf 7231979445490303877146) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1279039888305586188) (lf 13690830872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325107) (lf 100063611781174) (lf 12819325107) (lf 12819325107)) (node (lf 123710025195735) (lf 936853183950094398) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 999917877283504190) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 1026906483658915868) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 126458065109076) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 972858892767887372) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433735) (lf 774704907143184412) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 8855274919476792344620) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1080992560946430024) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007735) (lf 972870987932844052) (lf 1007735) (lf 1007735))) (node (node (lf 47832447000599) (lf 1080990363466727526) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 131953475846196) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415255) (lf 8412724223781565628506) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1026932871938015256) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 9371981917422762115126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371954918371161129118) (lf 5534689829625983565832) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522869))) (node (node (node (lf 79791760605869320014209030) (lf 3391859) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127004935774371) (lf 1053928082765594652) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410416439491) (lf 131956025983066) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 6125039685380314759180) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9731940489) (lf 1053936880133685292) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1080958476085690412) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 1008918474770874444) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 135255098540210) (lf 7010483406417541988374) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214797335) (lf 92363808899096) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 8043744285419708792884) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687700) (lf 1053965466160939104) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326223) (lf 7231979450987862016036) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1080987063388209176) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 12483231802) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 6051252706886319079432) (lf 123709555343520) (lf 123709555343520)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 1080989262411497496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 9371864826031473524794) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 972865489569316872) (lf 15504023779) (lf 15504023779))) (node (node (lf 92368171745412) (lf 3252619) (lf 92368171745412) (lf 92368171745412)) (node (lf 127005875364007) (lf 7822194198753371848744) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456714) (lf 128657893703776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 7453205258689818394636) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456905) (lf 12080734260) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 9371972922318135263308) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 972868789043773462) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 819749693805658136) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 8634058110177997701172) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9371981942711529554020) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7305766428382346068006) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 774704905868115996) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1035930176930496570) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 7231916385199915925512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824421) (lf 92367030386728) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 139654083887216) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175128751) (lf 972891878117212172) (lf 16175128751) (lf 16175128751))) (node (node (lf 12013723795) (lf 589835) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795094032) (lf 8855446056262632734764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 1026937271326900308) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 7305631313796454940698) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539944263818) (lf 1026919677798285336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120508441) (lf 119858981978166) (lf 8120508441) (lf 8120508441)) (node (lf 53332690034767) (lf 855760903269236748) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7305793455477668479024) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 17046683720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 5682263784414951669772) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 196615) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1008926169741606984) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 6125039689778361270292) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 17046757502) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 7822257255745224917044) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 8486529212276024311894) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114587327) (lf 999917874867585050) (lf 17114587327) (lf 17114587327))) (node (node (lf 10537361549) (lf 15301640216) (lf 10537361549) (lf 10537361549)) (node (lf 855786745484361882) (lf 8486457137089800208438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862871) (lf 118761215451216) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522861) (lf 999917877820375110) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8412670146501176623132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 16175112361) (lf 7674521151578461880332) (lf 16175112361) (lf 16175112361))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532859376786292772) (lf 119858310889516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843385361) (lf 8412670172889455689804) (lf 62127843385361) (lf 62127843385361)) (node (lf 1007699) (lf 972881983049285652) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546408279781031942) (lf 774704900767711256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148056213) (lf 963869282075738164) (lf 12148056213) (lf 12148056213)) (node (lf 122609976533143) (lf 8855473103149164445786) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 972888580924456992) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 116556286296088) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 9372026953419035902006) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556818512) (lf 7674512142180183867400) (lf 193520556818512) (lf 193520556818512)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 1144040757645852696) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 954865383637680186) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 6493992579054663139336) (lf 15772475619) (lf 15772475619))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 128658162139236) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 972867688861040652) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 981883684142137396) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 918828890037256236) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 8855491109851092566092) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 972881983183503382) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 918828887084204056) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107986125593821334) (lf 1026919679140855860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844703002650) (lf 1080989262948466788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326231) (lf 7674737338654227218470) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 1080966173204283450) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 7231979435594699227144) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879653543) (lf 963862687287787560) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 1035940071326974024) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772475599) (lf 6272568606372032331796) (lf 15772475599) (lf 15772475599))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 1026915281094344748) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685190164) (lf 1035944470581657684) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007723) (lf 6272631660065350516762) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236565) (lf 1080963973643681816) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115755) (lf 128655075131446) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 855771897982861344) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 7305793463174249873470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130211) (lf 125354795368476) (lf 125905424130211) (lf 125905424130211)) (node (lf 963883583311200390) (lf 128656551526476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 6272559594774731063308) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302673) (lf 116557292929048) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 8264961094718503436332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 123153356161096) (lf 14966972619) (lf 14966972619)) (node (lf 1974481) (lf 7305631310497920057364) (lf 1974481) (lf 1974481))) (node (node (lf 954862087519248530) (lf 1080976070084001868) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 8634112172065223917654) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 972870988738150432) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 983064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482925) (lf 8486466144289054965814) (lf 1482925) (lf 1482925)) (node (lf 122610245099727) (lf 6051162634893771505672) (lf 122610245099727) (lf 122610245099727)) (lf 3260721))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 981870488727535644) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108011688) (lf 6493947545257412608012) (lf 16108011688) (lf 16108011688))) (node (node (lf 3288473613) (lf 85771236081692) (lf 3288473613) (lf 3288473613)) (node (lf 11611234469) (lf 128654404042796) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573325) (lf 954875279242330188) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 7674755343157132083220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963857191810515078) (lf 963856087935844376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309015) (lf 7822338320538517733428) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 1053962167626055770) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 7010510435711887654948) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1053959967663112216) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 116560715481146) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025179297) (lf 7231799291609604079624) (lf 123710025179297) (lf 123710025179297)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 139646433427480) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 8634058113476532584506) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 972867688592605192) (lf 15772442787) (lf 15772442787))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 112161460944936) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 128658296356966) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 12214951990) (lf 1812111379) (lf 1812111379)) (node (lf 1433767) (lf 8855392013067104190508) (lf 1433767) (lf 1433767)) (node (lf 14295916691) (lf 8486466160781729382484) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7674737329858134196246) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 1053936877918584856) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421721) (lf 1053941276905127988) (lf 3691421721) (lf 3691421721)) (node (lf 122610245001371) (lf 1144040757646000230) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 7674701312056231444522) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 14362001480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 7453367386077380771848) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 85770966892568) (lf 253969) (lf 253969)) (node (lf 11342749833) (lf 1035920281325846568) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 981901273039798344) (lf 1695823) (lf 1695823)) (node (lf 17114652879) (lf 972859992816402452) (lf 17114652879) (lf 17114652879))) (node (node (lf 46731190542357) (lf 15704580202) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 8855491092258906521644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551708356) (lf 1080980466855444564) (lf 118761551708356) (lf 118761551708356)) (node (lf 208915397509228) (lf 7453250302382673575962) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1279039888305635348) (lf 954865381221548056) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957909018) (lf 954863182198407222) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 855777395541000234) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 972886383914434622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 10469965852) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 117661971955796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433739) (lf 128652189450264) (lf 1433739) (lf 1433739)) (node (lf 8633913991695749628042) (lf 8043618180232095678508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827023) (lf 1144039658134208584) (lf 1827023) (lf 1827023)) (node (lf 974965) (lf 972867689397911572) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 1080983766665396314) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 125356405981236) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1080981566367072342) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293443) (lf 7305766425083811184672) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 954875276826345496) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1026920778652483638) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 7453115184498247565320) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424565))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553286) (lf 1035913684256079900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 125358956118106) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 7453178237092054122508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 1035920282600914984) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 918828887084433452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 8634058123372137234508) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 85769960259608) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 8043735278220454035508) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1144034160576233562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1080983764853276696) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196232862) (lf 126456320278586) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709958062240) (lf 8191029983444245594120) (lf 123709958062240) (lf 123709958062240)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8855464078357723643962) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 7674593206973476683784) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 128654135607336) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 131957099724906) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734827) (lf 972881982512414732) (lf 17114734827) (lf 17114734827))) (node (node (lf 10403094675) (lf 1008908580441292858) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 8412697176895033917484) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 17114783959) (lf 6125039693076896153626) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073901723) (lf 837768490630152216) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623129) (lf 12214403126) (lf 8120623129) (lf 8120623129)) (node (lf 120410617757850) (lf 666609718516678668) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 7674737340853250474026) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 837755300651417628) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 15435874376) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 7674755336560062316552) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385035) (lf 98965106622488) (lf 385035) (lf 385035)) (node (lf 58827026571307) (lf 98967589650476) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 981902372551442504) (lf 5302214727) (lf 5302214727)) (node (lf 1080992568866095278) (lf 7231817312605183361044) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 83418980840616371656237060) (lf 983047) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 9372026947921477763116) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 981902374564741206) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902398014) (lf 972881983451938842) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223397525) (lf 14227767320) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325099) (lf 7822338321638029361206) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195727) (lf 118760007442494) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 972886384317087812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 1035913683047874588) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 128657088397396) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 8191020978444014092300) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 810733703893778460) (lf 1695879) (lf 1695879)) (node (lf 59926672416811) (lf 9371783753541599313964) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 128650914381896) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 972874286467776532) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1080990363735162982) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 12080578612) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 8855446081551400173658) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1080976068271767576) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070832541742) (lf 8855491097756464660534) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9371954918370892693662) (lf 5682263782215928414216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309881))) (node (node (node (lf 92918464454789) (lf 3424627) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 1080949680529866780) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 14630715482) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772442827) (lf 6272613637970259607564) (lf 15772442827) (lf 15772442827))) (node (node (lf 10805715085) (lf 1080958477629521964) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 94566053642284) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 8486529206778466173004) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991349) (lf 972865490508840982) (lf 991349) (lf 991349))) (node (node (lf 1677910025) (lf 963862685005709336) (lf 1677910025) (lf 1677910025)) (node (lf 100617327796375) (lf 8265105214304626065460) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 1080987063925211232) (lf 123159866687700) (lf 123159866687700)) (node (lf 3522835) (lf 972881984123027492) (lf 3522835) (lf 3522835))) (node (node (lf 18144022470681) (lf 123153356161048) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033730115) (lf 139650460008506) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7010483398720960593928) (lf 1859683) (lf 1859683)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 125352379449368) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 8043735281518988918842) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235))) (node (node (lf 92368641532038) (lf 3375481) (lf 92368641532038) (lf 92368641532038)) (node (lf 6715398561535624495238) (lf 7895981175048344272936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058123378647646346) (lf 15033368672) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194667) (lf 7674566187574735667212) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026940553) (lf 918833289358835764) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8855473095452583051340) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7231979443291280621590) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437673631771) (lf 837764092583575576) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 9371927873127721943092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 8855491123045232099428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 972881984257245222) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 98966515908636) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 8855491099955487916090) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382180388) (lf 7305703361494888349704) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 92919941079177) (lf 918826691014000680) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 17046683768) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 999917873928060940) (lf 17114734799) (lf 17114734799))) (node (node (lf 14161207443) (lf 1138760) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 1008900882584829996) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531287650685304900) (lf 9371972926716181774420) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1144050110474928310) (lf 7453205266386399789082) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8043618171440365453450) (lf 12214255640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405152774043533336) (lf 123157516910646) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 69825498701915) (lf 118757188919316) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7674728336952530599984) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 117658213859356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 119860458373196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023655) (lf 5903624713299868942348) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723245044590002182) (lf 1105944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 7527091331768779194412) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 1026940568519524424) (lf 14966989007) (lf 14966989007)) (node (lf 202317723697232) (lf 6272613642368306118676) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 117110136283269) (lf 17046790270) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 8043618184630142189620) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 8855464093750886432854) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204243140798) (lf 6493992592248802672672) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223348365) (lf 15435874328) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 8855392018564662329398) (lf 1532085) (lf 1532085)) (node (lf 123710025162911) (lf 5460866824533992112136) (lf 123710025162911) (lf 123710025162911)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 954848890963263516) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 125358687682646) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108011748) (lf 6051225687487578062860) (lf 16108011748) (lf 16108011748))) (node (node (lf 1187857) (lf 1035913685531148316) (lf 1187857) (lf 1187857)) (node (lf 11068532857727317475340) (lf 123156845821996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 8486457149184428113996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007667) (lf 8191210134026410508308) (lf 1007667) (lf 1007667))) (node (node (lf 118209782145171) (lf 819740897712504856) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517749035156) (lf 1035926877187407924) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804653068439) (lf 1035947769116541018) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 972891879459389472) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 981902372551442456) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 1144014369366933558) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556818464) (lf 972858892499451912) (lf 193520556818464) (lf 193520556818464)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 1080992560946429976) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161633475) (lf 9371900854828492554298) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7231862342004387381256) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 131956697071716) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7305676342096147333132) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252833928) (lf 1026919680415924276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 9371864818334892130348) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1053954471044661324) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 7305793441184017317910) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 981879282806915096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220062870) (lf 8634112153373526245428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696388194831515674) (lf 1144039658134372452) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 999917875672891430) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 1144016568390189114) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 7305766411889671651336) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11342766217) (lf 9371909852132142661672) (lf 11342766217) (lf 11342766217)) (node (lf 114362968260748) (lf 1053954470104891464) (lf 114362968260748) (lf 114362968260748)) (node (lf 15772475567) (lf 7010438369321756573716) (lf 15772475567) (lf 15772475567))) (node (node (lf 1220629) (lf 14630871130) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 9371972904725949218860) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530389) (lf 9371981933915436531796) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 6493992588950267789338) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 100063611633688) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 131953610063926) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 855771898385514528) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 7674728344649111994430) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 131955086458956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 116557561364504) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695947) (lf 1144037459110920264) (lf 1695947) (lf 1695947)) (node (lf 1974449) (lf 7453205263087864905748) (lf 1974449) (lf 1974449))) (node (node (lf 954862087049461892) (lf 112159515148364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388643) (lf 117659824472116) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 1035945570093285462) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7231916398394055458848) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (node (lf 1482909) (lf 963870383869182006) (lf 1482909) (lf 1482909)) (node (lf 140202699612375) (lf 6272523563778688778248) (lf 140202699612375) (lf 140202699612375)) (lf 3309873))) (node (node (node (lf 22541666164741) (lf 3375473) (lf 22541666164741) (lf 22541666164741)) (node (lf 88858040197222780681601030) (lf 8855464061865049227292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 14362280022) (lf 113813212455107) (lf 113813212455107)) (node (lf 16107995304) (lf 7010456379322219577356) (lf 16107995304) (lf 16107995304))) (node (node (lf 2214731785) (lf 810740301231980584) (lf 2214731785) (lf 2214731785)) (node (lf 11611234445) (lf 131952938975276) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595533) (lf 9371900864724097204300) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 972888580119150612) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 1026906483658555416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691307031) (lf 8412634130898297126964) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 9371999951612480929882) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 972868789983297572) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 117655797940248) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 117660227125306) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025113761) (lf 7305586267904576503816) (lf 123710025113761) (lf 123710025113761)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132496) (lf 92369446043676) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412161093) (lf 981886981401952314) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 6494001586253917896712) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 116559507521576) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 131956831289446) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 972874285930905612) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 100064887242806) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 954857687056285740) (lf 1564847) (lf 1564847)) (node (lf 14698602707) (lf 963886876543598676) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 972886381230080022) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1080958476085461016) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120623157) (lf 9371999930721760002100) (lf 8120623157) (lf 8120623157)) (node (lf 122060489244874) (lf 1080992561483350122) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 972881984525680682) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 14630469704) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 65427854647335) (lf 7674728314962298044424) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 85771235328024) (lf 385041) (lf 385041)) (node (lf 11879653513) (lf 9371981909726180720680) (lf 11879653513) (lf 11879653513)) (node (lf 5436465227) (lf 1026937269984591944) (lf 5436465227) (lf 5436465227)) (node (lf 17114652847) (lf 6125012668180596998164) (lf 17114652847) (lf 17114652847))) (node (node (lf 46732801155093) (lf 15704612970) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 1053936878858616876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 1144030862041350228) (lf 118761551708308) (lf 118761551708308)) (node (lf 2089087) (lf 972870988335497242) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305635340) (lf 102262634922008) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957843482) (lf 963870381587365942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424395685918) (lf 118758665265194) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 972888582937722942) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 139648446742556) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 119860995244116) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 9329115160) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1080990361923141704) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 972868788909555732) (lf 958563) (lf 958563))) (node (node (lf 30238650343447) (lf 119856096542810) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9372026971011221946454) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 7674701306558673305632) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 963882476215304216) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 9371972910223507357750) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 7674476113383164837896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473717))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 9371981903129110954012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 126458467762266) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355992207901063921738) (lf 7674539165976971395084) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 5436088337) (lf 11543863340) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 1026915279751938092) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 981896877006602316) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 6272586621870053474326) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 837761893560287256) (lf 1677910037) (lf 1677910037)) (node (lf 65425170161703) (lf 8412670159695316156468) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509781) (lf 8855464099248444571744) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 7674638258362913259556) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 119854821228568) (lf 14966841503) (lf 14966841503)) (node (lf 1144019320927797406) (lf 128655343566906) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709957996704) (lf 5903651732698609958920) (lf 123709957996704) (lf 123709957996704)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 774704902646890524) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1026922977675739194) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 972868788104249352) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124496039062568972) (lf 15704457322) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175161551) (lf 8191210129628363997196) (lf 16175161551) (lf 16175161551))) (node (node (lf 12013707411) (lf 1053944576715079738) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8634058105779951190060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 1008922872817385556) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 6272613645666841002010) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 12080021528) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557105689) (lf 112162400469046) (lf 3557105689) (lf 3557105689)) (node (lf 999919527894007962) (lf 666609718919331852) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 999917875941326890) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 9371783744745506291740) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 15704342600) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400238163494748198) (lf 972891877848776712) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 98965375057944) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 8412526040109193527340) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1008923970718318664) (lf 6375989323) (lf 6375989323)) (node (lf 1144046262452601006) (lf 7305604288900155785236) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 117108525670547) (lf 1106040) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1144008871808794668) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 8412724221582542372950) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884831944766) (lf 8191210137324945391642) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 88521223397517) (lf 14362001432) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 8412634131997808754742) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 118760007491646) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 972891881875308612) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 85769960620060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1477224663142154308) (lf 131955623329876) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175128805) (lf 5682272791614206427148) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433759) (lf 810733704162213916) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 11543314476) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1144042956669141064) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 7231979442191768993812) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 1080992562489983082) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716796102272647188) (lf 139650057355316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976631447) (lf 1008926171352268890) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211529) (lf 972885282389524512) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 112158239719448) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832541726) (lf 1053942376416755766) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9371950412022486253726) (lf 5903624711100845686792) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359035))) (node (node (node (lf 756683911430455428) (lf 3473779) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 1144000075715772444) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314768067) (lf 139652607492186) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442795) (lf 7010483400919983849484) (lf 15772442795) (lf 15772442795))) (node (node (lf 11879456909) (lf 1080958477897957420) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1144008871808401452) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 8634103159368411021388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958565) (lf 8191075027137100775446) (lf 958565) (lf 958565))) (node (node (lf 2214797333) (lf 1008898681950502936) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 9371909858729212428340) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376788) (lf 9372026976508780085344) (lf 14564376788) (lf 14564376788)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157))) (node (node (lf 18143888220177) (lf 1144037459110920216) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033746499) (lf 918836583665827898) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7231844327605877866504) (lf 6913040483) (lf 6913040483)) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 1144039658134208536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 8412670162993851039802) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 8486285992611741450374) (lf 774711502937882664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 139653010145376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 972865489837752332) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8633995055385167888428) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1035940072535146572) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 11543085080) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 9371954894725486215220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 1053967665184194660) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7305793449980110340134) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 7527082315773431414812) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1053944575440011322) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 7674638242969750470664) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342766245) (lf 954855488033030184) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 981896874993221704) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 5682272796012252938260) (lf 17114734767) (lf 17114734767))) (node (node (lf 12013756563) (lf 13691347020) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 8634103141776224976940) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287650685304852) (lf 8634112170965712289876) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 206716307161204) (lf 7674566195271317061658) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 918834384642424856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405189058061467672) (lf 125356540198966) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690034719) (lf 720658412006014998) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 119857237147676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 125358016593996) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892551) (lf 6051198665889813790732) (lf 1892551) (lf 1892551))) (node (node (lf 1187979) (lf 1138712) (lf 1187979) (lf 1187979)) (node (lf 129204361715875) (lf 7822239236948668891180) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712335) (lf 119854821228616) (lf 1712335) (lf 1712335)) (node (lf 202317723697200) (lf 7010483405318030360596) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 810733704834072708) (lf 1026932874555457612) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 12080185396) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 1026938370838528086) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162371) (lf 972867690203217952) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 15704342552) (lf 10805813389) (lf 10805813389)) (node (lf 1532077) (lf 954863184614424630) (lf 1532077) (lf 1532077)) (node (lf 140202833862863) (lf 5682227753418909384712) (lf 140202833862863) (lf 140202833862863)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 963856090218020892) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 126458199326806) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131956832239784) (lf 6125012663782550487052) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1140957193) (lf 1053928084040663068) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 8634031101774372962380) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 972885281584218132) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 837755296490422296) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1053941275965325364) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9371981937213971415130) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 999917875270238240) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1008923970718318616) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 12482838586) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556703776) (lf 5903633718300100444168) (lf 193520556703776) (lf 193520556703776)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 128650914381848) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 963872582892437562) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 837761897721184296) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 15301804132) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 7453250294686092181516) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 1053941278180196404) (lf 1204243) (lf 1204243)) (node (lf 1433771) (lf 8412670155297269645356) (lf 1433771) (lf 1433771)) (node (lf 14698586323) (lf 1080976068808933452) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 7453367393773962166294) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 1035926878395613236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 8855491124144743727206) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 972874287944171562) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 9371756723147742019612) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 13690830920) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909249589412) (lf 7674701293364533772296) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121808009) (lf 981877085797302312) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713499443340) (lf 112158239719496) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114685647) (lf 7305586274501646270484) (lf 17114685647) (lf 17114685647))) (node (node (lf 15944596496403) (lf 15033491552) (lf 15944596496403) (lf 15944596496403)) (node (lf 797232803100295312) (lf 8855473077860397006892) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112149942421) (lf 8855491114249139077204) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 972867689800564762) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 1144014369366392856) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 12214796342) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451359) (lf 118757994176544) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 972885284402790462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 128653330300956) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 13691191372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7010429357724455305228) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 119856096296984) (lf 1695889) (lf 1695889)) (node (lf 8633913991695816810634) (lf 819749698234925100) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 1053967664244621384) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 7674566191972782178324) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230220957683957892) (lf 1080980468130512980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 119858847760436) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 9371981935014948159574) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 972874287273082912) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 112155286896664) (lf 2214846491) (lf 2214846491)) (node (lf 1417373) (lf 9371909859828724056118) (lf 1417373) (lf 1417373)) (node (lf 122610245099679) (lf 6493884492663606050824) (lf 122610245099679) (lf 122610245099679)) (lf 3375413))) (node (node (node (lf 40133852209157) (lf 3408241) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811084653856798556166) (lf 1026906485001322524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 139652339056726) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 7231817308207136849932) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 11275427880) (lf 3288473609) (lf 3288473609)) (node (lf 11879686285) (lf 11543707692) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353743) (lf 8043744298613848326220) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 972891878654083092) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851398) (lf 1053928081825431576) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638307680295) (lf 8633995059783214399540) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 1080983765390327898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7674611236765148987428) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1144031961552699416) (lf 14966579355) (lf 14966579355)) (node (lf 1144019321196298414) (lf 119859250413626) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709622460577) (lf 7674521149379438624776) (lf 123709622460577) (lf 123709622460577)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 123156108116112) (lf 756690507358601244) (lf 123156108116112) (lf 123156108116112)) (node (lf 55530505183301) (lf 9371927876426256826426) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 15436021862) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 7231979437793722482700) (lf 7315497005) (lf 7315497005))) (node (node (lf 82814444134824463330082835) (lf 12483387450) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8855419056655101018196) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7674755344256643710998) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 94566053412888) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691323417) (lf 1144013269855305780) (lf 3691323417) (lf 3691323417)) (node (lf 122060489244826) (lf 1144042956669255786) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375389) (lf 7305793452179133595690) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 102265050841116) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 15033172040) (lf 1630279) (lf 1630279)) (node (lf 1612353544697692230) (lf 972885280778911752) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 647185) (lf 92361661284363) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 1053934679835361320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 1053958868151468104) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262452797646) (lf 6272586620770541846548) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 9371999926323713490988) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 117112082825364) (lf 8412697199984778100822) (lf 117112082825364) (lf 117112082825364)) (node (lf 1720444884832141406) (lf 972874286870429722) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1279038238836817932) (lf 589848) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 1035927976699035702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658223678075989245982) (lf 118759067918384) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 972891881472655422) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 963856087936204828) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 125358553464916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7674512144379207122956) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302663) (lf 139647305891864) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 8633913990591875072044) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 126451891093576) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 7674611227969055965204) (lf 958547) (lf 958547))) (node (node (lf 47830836387863) (lf 123154631426144) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187621) (lf 128654940913716) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 1144031961552978006) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 972881983854592032) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1008918473160097816) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 8855473083357955145782) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161194654) (lf 972854494452875272) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 8855491083462813499420) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314784459) (lf 128657491050586) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355992207901063921706) (lf 972862191302819852) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 1053936877918814252) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 8412724216084984234060) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 972862191973908502) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 11274616856) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 954862085102796852) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866687700) (lf 9371972933313251541088) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293455) (lf 972874287541518372) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 1144034160575987736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371806279240076607646) (lf 131953878499386) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1013431976446263456) (lf 972862191034384392) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426148) (lf 6494019600652427411464) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751766537) (lf 11275272232) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531337228) (lf 139653681234026) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175161519) (lf 972885281047347212) (lf 16175161519) (lf 16175161519))) (node (node (lf 14161191059) (lf 102263910498362) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126824) (lf 8855419034664868462636) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8043744303020015894674) (lf 8634103163766457532500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 7010483408616565243930) (lf 16577781975) (lf 16577781975))) (node (node (lf 6862900449933387776138) (lf 963869282075574296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606761) (lf 116560447045686) (lf 8120606761) (lf 8120606761)) (node (lf 1826911) (lf 720652914045222924) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7231979457584931782704) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 10469572636) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 16107044936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 999917873659625480) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 100064886702104) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 8633886968994110799916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 117655797940296) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262184165550) (lf 7453178241490100633620) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 117110136283283) (lf 983051) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 8855446079352376918102) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783967) (lf 972886381498515482) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805813403) (lf 14630469656) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 7896161326730020814902) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 999903578733396030) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 999917877686157380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 8855355975473992138780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477224663142154248) (lf 14228062292) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15504023721) (lf 7231799293808627335180) (lf 15504023721) (lf 15504023721))) (node (node (lf 1695903) (lf 10470121500) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 131949449314376) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 7305766418486741418004) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1080992562758418538) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170917) (lf 918833285130944564) (lf 12148170917) (lf 12148170917)) (node (lf 118211661586583) (lf 8855464095949909688410) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 981901273039798296) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 9371999931821271629878) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 6272559592575707807752) (lf 1843297) (lf 1843297)) (lf 3391803))) (node (node (node (lf 79174032212100) (lf 3506547) (lf 79174032212100) (lf 79174032212100)) (node (lf 127005875314855) (lf 94569274638376) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043708269824413548682) (lf 125359358771296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 7231844329804901122060) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940557) (lf 94567329103916) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 7822338316140471222316) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 8855464088253328293964) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958549) (lf 6125057705276382412822) (lf 958549) (lf 958549))) (node (node (lf 1677893641) (lf 92367030124568) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 8265123228703135580212) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034163414) (lf 1144037459111116896) (lf 15034163414) (lf 15034163414)) (node (lf 3227925) (lf 972874287675736102) (lf 3227925) (lf 3227925))) (node (node (lf 53328528777241) (lf 1035953265466703896) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 1080966172667084858) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7305631303900850290696) (lf 7181475939) (lf 7181475939)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p34329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424c062506b85fa41aa88ec10b2235202e44a880aa237024c18180e28907025424151198532016c062876f11261d6c03b800520dd4256062909502b91fe6062876f0ee6224c441875b0ff201d4003843e890f0254243511780ce0c14071511383b2022488944e98bbe13a288ac37320f5444e08a8373216d00960128486a22300dc04e501d852e0c8c80e906aa21b12d402d83fd2219443e02d910d88b21102885d10b0189009601280e2a0eb41d4062510b8ee61d7c03b47798ef20312884c05b02ee05727fac5e11fe9441e3af881aa20b0b5c18e50db82ee436a881c76f018941be837826ea20305ec83d4879913621e437550ff8da20cda87ec05b052600e403950fb8ebe1f22832d06500f143e60bb80ed052e0be483d50f78bc213a283dc05b213e21043da826d001e001483d509f80b61d8c3c4909ea127424c13947ed90d61fb287ac6d1066543ce84b878ea103005406290810e951efe42087bea1e307c41c350ef80ca07cc2a9816a8fff1fc43ff50ed8d9a0cda3d6c7ad01891dc63b880c49feb03142748ff50edd43ae85d8202a1d3032c19750e78ebe1daa872c11502b50afe1d682bea1c7141c2d0858aa0bf019c82f50e1860e0fca86fc08b057d43760f6838e8fbf226c3ef50db80b603b40e8820302b6436684b87a28edb1efc420876ca1af193c22850d5826e316a3a9c8410ea5434e1828284a1a31ccc443889b113101f606580d700f91d663ac8826a0bf0c1482f501b915220d644d88349113222c44447778eee0312410c89b10411ee63dc901b0639433e13d83868e771c3c2d4873aa0c70d041ea83b2a09303ec83148a5914e229482450cd898e038a865c4d30bb1432602380828eab03e43aa50c782020832862c2c12187031484087baa183224c3dc50238092408a85fc5e90add42f644187b0a1771e8c3afc8830ebd42e60bb8202a16f0174062909502c51f7645387dca0cf04242f782149fbb419c19048778dd61ccc7ee8876a16b1cec859c7331fba2292858cfcf109d429e045805f043e429c16087af215f22543dd5093a1261ec2847c05f214d1eb63b788930ecd1d56047804501551d263d687b50e921d543ad87fd211d42b63b980c4a11f423c03b50ab91061fe2854c4cb0bb9429e10f826ea14b0ff42a08444a14705ec84550a1808e20f23a7c05d01de0a840bd80c50ede1dcc3a4874f0eb61e1484fc0730006056a7fcc0491ff11da604d831d0ed2427644a87c680fb011c03e509b812a13040715099a12a0312848d0910189425e4418784a12b1e14849c8830ee542463ba901502b51f363aa87cca11f001c2205063811e0714831478191261e02846c05d007203b40bb908b80e6419606290650eb51e464358790a0ef41dc3d6508983ae056a843c8930f594216031807c8f1b22543c647f591261fd2841c0c50f1a420644a8770a0eb41d43bb507f8406031483287a0834702440d1507d823205a23c3c78710d61eca83dc15b00e641e63c0907791261d6a3bec8950ef941b6049906ca00b0254802507584da41ce3aa87b4a0e30c441c548639152226c431506f8f6a03143aa8776a0db0c34167506b843e09b2834c31d20cf03143e2906591261dba831c04d01554186033831120bf0884142408380c6020a82ec0670622088414348738d8e1d5e3ab8872a0b71c1439c90599fa21c9a7f6c04b1fd9415e26a84a8834f02440d343f1899e17c21f7c3f101ba0fba82ac22b045a1be23acc759111d414e0ff85e4a0a30284258504f882612c2826c7070e4d412e0c481b2a0931c1481f47d191361f42823c7130872150a822c2250065410e388873aa083050c29a503f8e521cea43dc87b0dd540f63cd88239116208a81dc83b10961f9281cc81f1067229c41950378a86207c415c8a7105540d681986f88fa7222c3e95033805a00bc30a503184620c3c166502f861a0b2a816c30b059940ae21184a8908f11dc25444ff8bc62224445884689f313e406784fea0531bfc2818524a04f006c017842c85d7088c17582caa04b158c2ad812aa047018c15980829fe7101c7f95021812a13242038486a03f04640a3501d8f5a406e44987c48fd3224c3f4420f819e037c107501980d2113438f844aa02f1fec80ac86b0f0d404e03484c920231134325c6410c961be2807c0d501b600ca806c68d20171bf431290098e66214c445889c844b089411386f88ad71c7c2b5806909921132803c0690992112a802c4cb090d400e08081e50419400626980e29fff047c28f4ffd8dda1bcc2b64ffb83d2175241ec10100ff018c03f4217912620f2108c21701960842157caef078e2fe2040c06302060abc0404ff980c60acc0404ff7820e0cd27fac893102d3fce04a84c908fd15c62b886ef0ad53fc62b6856b0e3e3fba7f3c09508023f9a7f7c4c30baf01a41ff844c8ba7175c06f85d29fdb018c08280809fd707a42f684c50bb13fa6031810500fd3f9e25084c108fd3f96261844a9fc7096c12780329fc316247efc73310663f7645388969fb70c3c1674fd984520b2a7ebc88710a3226c42847c18e661f0443a889e8b5b1cb42d687369fab1cb4232858c9fa719647e44fd1910a3f3e45388a49f9b04a40d04fcb8a22144c0194fc984520c2c1454fc78e5a168428385889f8b136c7e247278df61c9a67cc4dd09c233e27e2c43908b9) (ReplayFast.packedGroup 6 0x1be28d0c7ff087d467e1e68148a187022c17f83ad2185467685782c2a3370dcc872878704d946661b9811120d61e1c0ad5197853241aa8cad0a50859464e261844ca3231434299518f843643f483b826ca31b134422650ff821643fa85ac2fd2169462e2678452a31301940f880e2a30f1c6c2e18744a30b07cc0b4518386da056a8c0c019210945fe15a9084a2fb0da4835512b80ca44aa8bdc5ed042545e61d681d9031940060fa90008f7b087416087bd048945de3058682a2eb0fe421f51738d3a038a8a2c1f100ca45128b8c049210945be8528430a2db006c03f516ba2c60ec28b3c4d322cd45a61ff844aa20f0de437c5001862a40023bfc6050d0504e604d81390efe1daa85dd10709c9081685d8204a2cf1d0c8aa516586da42228b1c7dd110145861ff915f8a9e112a8aec031085d456640487790eb61ffc8ac515b844a097a8acc077000e10fa8abc54102c5455618a86bea2a714ec2ea515186ce0fb28a7c3ff08a542d610f90b4a29b157c80850b5a10e430413690b50585452e3a185dc84c70894131513d8ebe01da889c4d10bad444618a83eca21f13440715109838e02aa881c743062a0fd287cd06b0f0e422287bc8310ef542d61b390a787520fb23b6c76d05811da604582d7043a1da2852c40508061be2849c07320f242223dec7a90f7942368598736810f0be414780eb007e0b7c043506f89ba126c40a8898a0c742f4835505b82ee42223dcc04f038e44f20e2c1c5227d0e360b58723070d0e161c286f107191dbe033876e8ed30bdc3dc4087810e1da23b9c0870ee5410e02f906ea03b017c84950138e5242d2808c0692021229e023807e91470be480e474980c21d22450c1d1211915ae2b5856c913f101c80942bf81160afa44ec4b921ed226e1809112912f12f4852489583a24422449c1d121f1222e25b910e9107021c888487b85fa429a43ac72f20c521ae394905a90cf1ca4821407780b601da039c05b00e501d602d807480f3016c03c46798e5619e233bc72b0ced19d639586748b131cb42c446218dfa1882311c6fd0c450636044818c84db017c136409d810e0272160c08b0581063e044818e88830184220409b810e026a234c08d08d110fe030843e888b0184222444380c2110a138c05f04e109d602f827484df017c137427380be09ca0b1c05d02c5057602e815c82bf01740af416180ba05820adc05d02b5119e046846686bb1c041ae452b8dfe14aa294c6ff0a51149e37f85268587022c161446b811a11aa39bc7290e6d0ec639783b08b1b1cb42c6458b8e5a162a1dbc72f076d0ed639783b487671cbc1d945258dfe149239cc7290e711cf6394873c8c4b1bf4312461d8dfa187230fc6fd0c3d2186445887a90bb222c42e482f911620ba401c88b1005214e44588529097226c44b480f9136203a3ccc89b0f311d36441874c8f53220c3d4477f91061dfa404c89322051d1e44987468fe7224c40441178fe6045a3f3c7f30fcd1f663f987d88f871fcc3e1479f8fe61e7a424c84b109120ee425883a9063212c41848279096209a40ac84b1029201e42588068f3b212c3ce485f90ea219a42cc87510bd204e43a8812900b21d4402485590ea2152421c8a710c1210645388588fe31fc4421481d8fe220723edc8410fb51eae42087aa907f21ac41f47a590d61e923a5c8950e951e9e44a87a68e67228c399489991421cca44bc8990e65220644b873290ff227c399487d913a1cca375c8810dd51dee43f86ea8ea321f437541178ef6045a00ac75100291d363a680148e971d2c00a47478e8e0052875c0ed00b643aa8a4c3ad03b20bfc1ec506b80be41aa844c11500ba422286bc4c321ad434e03390d2a1c71cb4871473b8e521cea818c093206140b6049902ca05f024c81742eb81260baa7f2c0691fc911fe04a847e8163023c0584fd380ce3f4a142c0670509120604a8480890b0254242428b80ce0a2a143c067050d0a26033828885a7024c16942cb81260b2a166c09305990b3e04982ce9fb3024c7ec42d181260b42226c069089905a6032816882df01940b7417180ca05c2042c063010902b604780ac8157023c05540af811e02ba0b6c06502d905ae032816a9f9b02447e641a1812206820cfc091033d069604881a4889f01a4227445180d21142225c0690895401e2039006a28f04147fc4fc9809620f207cc0671f91011602280f900fd451618a90cca1d743ac03947b98f720b028a1c1e520fb019483e51418c2200ca89fc0fb041944f607d808f05e202aa766c06503ca05a2741ce83035a06ac72a4e839d0606bc766513b85f64276079831c8f7742743dd50e583b2017c1b990e4a27317bc27e51378bd60842229c06908a5440614b9100a26b425c3f551338bb2176c898c5150b351fbe42087eea20303bc8804b1786da41ea3d8c7b111061faa406c5a9162d1ed63f8880c8ea700543a987b4a25f00bc219512d812207bc3d6408180920202895c1e501c544a62699116a24b088412f50c3a1860b0a7edc0931fb51dd60258fe88b0f161c43b40c58eea03123d6c10b0f0b131407147738f5a02723b7c05b018a016c3b787731126220c3ad878500e644940ad51278bd615ba892c28d06ce0a12891c08b216d448629f853d10ed447e3fa875a8fef1e343fb501d80b6407286bc06721ad436686c8206a127)) (q (ReplayFast.packedGroup 6 0x32545d686a907ca326c5fb83b107660af40c48aed079e2942465c8cb11c323844b6813514c52386098813713c1232e4d18a2d02662dd2459c8b3119604dc45d48db920e236c09a88e0920f04cc0988906a5a701940b5802701c54b4603382870052038a967c98301322592966c88710a21872965c50d25931c8c37c52c18d264b02963c419258b17fc30e52c38a2a16549158572a583105c30e52bf8a1e17b42f78597235e488a95ec7050e4d148e37385230c454aee23b84aea57321fc409849ea56f1c8c2b452298d1a17fc9148674a56b16942c452b38c0219d2897c01b225d4ac602880b0a2ef02540499176a55f1ca439589210d3624727b5c36b1ed53bd615e81591de94ab637f834107aa4a7a795c6891e554aae26e86c49cc717f437e88769cbf4aac731848b1cbd4aae24684911e214aa61fe9080a54f491c2f252a58a1a170c38d856ca4273f3c39c51fd8ef63cb641385249cbb209c3bd49098d2e242247cc189076523de04a80930d261a2447b877f11f123b64a28e7d075a23b2486c575242523c68fe873291db023c0488e5d1cf908e64768239047e23c2476c8ed04762432753c095011e13c42564e7b8bfe187a735c2bd1289399604a80910b7a16624a2c093128a39940d681af1d8939964a2808f0126392c0d58e7a928f023c0498091031202647328e6b05ae39a2484c09501261a2c34a894691c7141429348cd812a024475348bd91c6242445e81371199242609981311211238e45a88dd026a238a795c5ff057a119433c4ef38fb220a2732c08f012602447328f2b05b23cb2753c50f0b35397695283731d4e3bcc0d88e5c8c7f18fc37c52a5811e024478d8eb50362399a951c87f25431d5c36247e390be1f8a439c87310fd3c7643f8eb790aa18724a2c08f012602447348f1d03623ada489c91307aa25128f2c6030df142ce8f28676929342cc39c494792921dfc4a3459d812a024428a85cd0b394a7e39782309cfb023c0488e6d9cfa39b2945c02701a205a278fcee3035e3a6a73ed28b1d8e06bc73e4e6d9cda3c7a94ec7e707654a6e27e84aca5333cec7ab81ad1d354a5e04a809122614a563ac85269ceb06c40d58e74a52714149045291a40e1492947c5c30be54a3637d8727110e3ae6428884b0dc2187a736ceb9036239b2945c1ab035a393a743c1af1d0d24662d28918a5130c2c1148286a50f41e40ad5285860a08841518286a2d71ca4345884b115249b2118c68b057a45aa117c22f04621be2941c835108a1792940c08b05ee1dda93fc221054e0a1a93ec5eb0bb51d1e02f821b0e8d49ee08a9094a4f33d440d68f38a4ef48bc2435275811a12f440452738602078485652718526086c121526f83da0f040cf526d8e1a1ce2935c10724d3079c0715267884a48bc23f5265820e07a4071526389a21142930c6d1098613ea92fc30305ce497611182caa4b700bc9218fcb029149663469236a4af1a5480548a5914a221292ac5170ac2102c37c524b80ca492a820c5750a1a4102929c5ff0c454946246848b1ca1493e3ab888ca49b208c43251c7a38e10fa80dd01b0b15492e0348570a493042407d8e569f9b12dc22c8fcd0885439e20586510899026e873809aa48f212444c430d81260c34071411182220454721509580ba4252922c0570065490e30692418e421be291fc0cf019a1d0c35e47bb85ee0c743dd90de85830bdc10e82d7058148f60f5812102e148ee2a79239899e1142915c4c9245542660e8909902c10ce60f683c1061a0fb2198c339019a0cc27e8cfd1207d3c0e1b58f02a46f17f430f52358a06149a919c841109d48c62d4873b0bca22be42488aea45f14542cb41518236067a0a5c1510036052a916c50f0a6548ae203844ca453187421ac85310c910ae215801f0869489e02884a5080210b2912c5a50bc9488e2878534a44311dc8d8521f9042214430e86e70a4948762878536a437143c90cc4230a6d485e39185728f831c8c1c442e58f820b9290ac87f10be19e2909c50d0a6948461a18364a41f11dc2cd520d884618ba905c4f10bf148262939207904e2262902c8230fc1480e23b8594a4031e7444c51ff908a178a8fec79f036d47ee28288371046149a8fcc30d07e547de0a08536a3eb18243038032a3e7143c2ca51f1841617d28f7c6a70d4a038c10584f70be947b635380e28417082c10480e2a3d707e42fa51e9862a1aea8f3c137036d479642f887ea3c7220419f87dd076d43468688726a3c30cfc1db51df898a13dc07151dd899a1aea8edc5050b19476604780fb01c5475e31c88590ea1475602880ac87c30eb41f051d38906121c20084b0a2f704248bd4e9381e2039c0778e92a23f11047e6d11f00ed164626781e30ab63f342c8820b0ba947460f481090f09473e02e8541112e405c0b151cd85f60f628e5c2fb0eee1fbc1ec51c98076115c22091c7a23e01d2367c3090d9e471626386baa387048476651c18b9646fe28a8594a37b07ac090819e9f9b16447e650f5856243d28ddc36b02b546e63668334a36f049c1a2819ea2ff040c025917ea36b07741b9815aa36718b421751b18a2a16e42ca51af8236078c0dd819ea35b067c0d181290b2946ae3ad8076a0eb022402f830103b241d28a0c613228143de28390f70a8946a630a86f8a34f0dcc8a451a5820e08328d1c40b0812) (ReplayFast.packedGroup 6 0x4aca881c1f5220545ee0f4917a9107039c44150318c864b9247bc69711ed3f6639792ae9f3719f48184f9986163f62710cf9b1f32115c71053298cc21132993c4830902143c2008536a64b1b9c2c6532389a64c8618780e2a2c3133c8b0531f832e4bda98ec34b070d4c6e95b9142a6330c1414447f98ff2000400691c6a21303ec8844d179a2e09c298bc0ef0e914c5683c8074a6271bdc1c5505f8546417a988c0ff015d4c3e16b913aa61b1334187867f0d751d2668b8748a617086c148826ca613134c0fa87430bb123ee10f88faa60f17349174f1f8836494a697cb110d2234ba743cf1f1e7539de73b8e871e514c165eb8df102ea3792981c7130e121c3c6c95301968e0e844db52ff9a56106c683409b806e026a97ec21b060209b297dc0470232052297cc2b105ce18b4111825ea5ef143c2cb52f583de0542979c6f9214a4bc63078032a0b31c1482c87369fcb0ffc7f252ef87f6122c23352ed8c8e4632816c2292059026e073809b00e54bae0808084a5d306040768072a5cf132c2c985d89347007c20089070686268a35cc22105151ade35b80e10d714b9637686f3055641541828286a1e743cc0c74247843609b412387a70f5d4b8e02880aaa5c337940bd8eb2a5bf012c03f4b1782062c5a96ec01f08954b6e349861ca5b30cf443b52d78a0a149290cc8870a0a48627acc21b1eb1491e92385e6a5ab06a493752a58b260682947c1d101e64252940d0df0f7e4a0293dc367067148664108524a40b147c37c4e77836206ac73b51cd83be47262a0815c837f035c01081bf077a067a8c7c6f30a6d380628685369bff37f470084551bfd44f606c80c905d20cd288fc4551bdd44561b98892a20f03bc14b82f9101242543ad800300e5005e010801707960f3c0a3508f843e410a83fc2fd211d413e149918e8f8f1e9c3e34f5b807e1dca7acc28f14d138ee40284609bab38ec2488dd49e473d6422c8f5a840b081487e4ea9910e208429547fb8ff642ac80a90ad00120572740c5ff0d0e187a738c6f30dda15ba6fac66d0cd6379e301862e9bbb17f430e4ddb860244526eccdd91e4606bc7404dd9836206ac7384dc98f02056a6e3c50d2431363e38287369ad3075c93d4d639ac637746e281ad1bb5358e6b18dc9035e37d26b1c1b10356371a694c23f0d2a18925fbc0d7019208545fb4d178026001488f4bf780ca018c5fb4ce9826a14aa66ac3f9239131e614782931c51036e06d80d700d201942ed85d90a2a15ba5fbcbd717ee05f4626c1791bb12fde0328bd700c62f6e6f381751bb92f5e0c0817f02f63aa246dc2750f0e058a459c8db11652cbe033806506860e2a130c2610796097a58bc2b5010929de3b087fb08b210fc003807494e3074c8e64a6985f2410a531c17b162d1d263a4826e94bf1bcc37b823293e70b4c1e382cc934714cc0a6481ba27a206a4afc04b01052576807844c92b7193c93f4959819e03343a186c092a7100423f494f83a641fa4a5c585031d24de0eb811502c5241e28b88fd881e1be247dc2fd04e923e602a842e91d307740b1448f88de47021bcc42900a618ba0e0c1c102a108c61188bf713461c2c8c383e5175908c64d19187062a170c383870b0e061b7436c86fb04622f5c1f588f912b625646c786af01c60de4538820b0ca217d469484f3079e335468288e9165d0de64d19187062a1c1c47c895b0e1608c45eb83eb12b2363c35780e306f2358c1e985c30dbe1c0c36e86d90df606241d987e10fca1f9c411883b0e66163423186511a52123c47d8d0491f3268c8c3870b0e0e08c45eb83eb06f20f4c36f86dd0db21bec35986a91ad223e453b818907661f843f287e7104620ec399858d08c6461c18a895d12be038c2e187030dba1944697848f1a1623ee27985f523b212b2247c48f0a4923e68c383150d661aa44ae895f01c6170c38186dd0db2082c32885f51a5e13cc1e78cd91a162ccc474c4150d2e4a42118c70b175a268c8c383eb0dbe1bec36c83d304620de42e1870711d2033c26386b3099a17d45978d6314c6083468280a9815212b2474c703134619448c386df0df61b641e982310cde0de418a85c30dba1aec5ed88fb011e23f44a9894f14c6252c25784130a4a0f3c40f88e90fba23e247dc7031346461c2e1831506f219bc1f586bb17b61b7c37d86d907a608c447d89f313461bec3818651126e0f3c48349f3963e298c58449379a2e298c67449078df6268c4f987070e161b7c36e89370266149c902890693e727cc53189da926f29a45318a5e91f723ec279893701c523ee2fa84ad23b203ec47d83cf04192f6e24390210c1a145c883857286f30ea44d19187062a0f4c2e186df0e061b7436c86fb252e48bc8d88651030607b426683b30fc21f9c411873317b608c434483ed06f224dc62e8aed189a038c29280a3209d2f6e3838c7897af2f5c3548bda98f332543548c9a86f3268c3818e650a2a170c91791b1099a461c0f6831506f215cc9618069080e1aa407184f309010de64d184cd230e0c543818379231213cc37c8c6b899a19ec20784808ca3170c8c38575121a4a3c95285f122860de428685690a663fbc32886f894c71b6436d84650d12278643f885f0ce9268e3848c6a9073217c41c496da3a612b2483c907230e0f4c2e18c79175a48bc1f2818307662fda483d18707a6))) (q (q (ReplayFast.packedGroup 6 0x1a549a6449d878e1f5c1e4849d0dfe118c5278a1b0e561a2c43f885f256619745264543909220c4413870f0a0616a42a1449d893a290427885f50be21f5c0d4846f267a15f4917819b04194cf6066933ca66f0d2c997c721071529063eb8a41194a118c8f287290dfe3274345887f10be4acc32e8c96a3cb0f1c5774a41878e1f5c997813723ca4cdc1cf8a410d16198c54d5337873e198c53f51e58dfe327c578872b0d1622641ca8827176248d41a58c6f0b024792997c3c70dfe2d7455d8b5725231a2c9a651e58a2a4adc39191e52455315e06e820c98971bfc9484b7587922dd437f8acd14352dd61e48a4a8faf0f1c3eb8c9d16d7322c57586951482327a3ebc3c70fae2dac5ba4b7789e217d25bac72b0dfe2d9c6474b6fa58e2bea5b5c3c70fae1cac37f8b67078e2d843eb4b678d0e21f442992c7278e2b725b0c3a113851f5e3eb8ac5957e2e2434a8ac517252d7e2fd861c958b2e54520c6ff26991f5e99787d716a523c627885f0902b0cb419380e28faf1a1c37f86e590fa214c9638b46893b0f1c3eb93cb093a1b94408d3a3173e0e5462f46e5878e4f2c5a5849d878e0f2424e8a4f07924ee452593c3148112763eb83c71022127467e813708c6312c5758c8b01321b9224ec3c70fae20449d1846311e24ee439586ff1132205424e93c3189d12766238ae70132127420a8c3891e30e5456293c726812046350846311e22dbc55f8cfd17122e3420d80990bfa12749df881091e34ee45af47d78fae316c1e393cb0fae0f1c4784a2d809e02c2478c8f116ee1c045168b1491e323c457086fb145b2b3462b48f18df64ee43958b6b16ea17fc5b0887c8faf0f243eb8a4f078e0f243eb88f10cba1cac37f846314361a2c43f885f25662932478c3c70fae118c1e48a2d0e5629044788a4a945b0f2450d4a27944e28b4478c41b0d121bfc44c887d266e2054429849d05ba3c7a3ebc3c727960f1c4788b6708c64f32372c6ff047e106c3eb849d06ba204c372887e91fb103447e53cd99fa1bfc9e68c4b0132327c3948899102a127420d8c8aa79b33f409b86ff160e2c9c59b841b0e52481a5b3c6ff08c64cbc5b78abf0d2e026444c8815093a10545b348f1878e4f2c4784b6d90fe217c95948f196da0f1c4784ac5a7721bfc56248f1a7724f3409b86ff0e56226441393c7188e026447881830b2e140429353c78dfe2b3611f939a958b2b349e38ac4a79b1bfc9dc8adf278e2b9a9dcc68727714f1e20d93c696db0f1c5b693cba76a4f262668480a76b00c400f93b4a78f17fc39593c0a5b7106c96d53c590c619d25b6cb6d16bf2d4c5af93c3883617fc39586ff278321f49dfc85325b52d7e3958b6d16a61bfc43e8853258e2d7a5b0c85316c14ef64298f1ea7771c8498e4cfd99fa1a543498b0699fb2c9c34b8cfca7731a2c3448b04a76f026444c881509394ed620784010c5e198c12e53b3a7660d725b6c6890d0e2db29d9c6e90a514ec6413852aa75f1c2463753ad881e18529d5c39915154ea62c092b6a74f14740ce859696c34b045b053a5898212023ebc7d70fb2209c39986e30a514e8e1f2871d0e89481e903852aa743106c81452a78b524a9a9cfc407099212029cecfb71f6611547d7539798ae31849cb8c5ea7371cac2ff86872733402430f53978d0e4d324f0c72b0bfe1a1c4f0531ba63615c29cac71b0df14e4e1d089c0a0271c3c2d59012a723121c26084b0a71f07fc9235347a68e292a9a5d34b193934de2d48d36a3ef10948fb538d90ca214c9624b8b8df61bf45c5538ba35e17ca81dc93d072a24421dbd03b076d4e2624380df02d14e1e0f683f2a3ff20d48ff5385874226ea9c1c3a1137d4e061d089c6a6ff145c019537d8c5e4dee128866aa6f31b6c3935377881e121a992c71f0ad1485629486d7904e215a36ac4cd061e4dda33cd2150daa1b5c33c88390b194856440921510664c929bbc2d30062121a9bac1eb0242068281cc4130c5d3f1e7e3903924694dce20c8cdca49b49342935371920e121a96cc5fd25b106e690081b8a6df17f43468f1ca56b13849234fdf9fbe4ad29b6c70d0e6d4dae1808a62a56b141495a45438a4a150c22a85e2a6d33ffc37c53678a321be29b2c11907154d8e28c8165242d4d8609b813512d14d7e02b8430a6bb10e431b535b90c2219433c5359883240a29abc82726ab223c95e425984b218ba9a9c86110c94d4637d86ff16ed4d3e0f1820ca133017484c52158e5648529a6c72910962fde44392bc91772fdc45d534b873e2a6a9a4c8870e4d4d1e0ff89c2a68b1bf499b5343991e4d061ca8ba6a67f08a418582d2a67b1974360533b8d0a1a1c53653378e561a1c99b53398e564cde2ff9214a3c71cbc8f148f18dfe04dc4785335993a4cce1ca8baaa6632d5c3438b52a65f1ca43958b94a367015c8d950c383b2430a996c70d0c6d29de0788a7694c70a64531527380be49ca7e6c0f11f99473e0ef91ce87c30bfc1f0519983ba46628cdc3012335440617c9100a657041445348a381de228a78fc6871e3d252e0ed894aa58f1a1c9635271807249c2930c10b24c149ae183926aa4fb07a493e50f5821643d28ddc1dd23750afe17f82be913b03d444e489780c2225a97cc05725f14bbe25a92eea5cf07bc97352a583de4a92972c1e502d5494e34392528ca31c6c32852af8d0a) (ReplayFast.packedGroup 6 0x4c7e9808c4087232ebc1c88a9ea5b30e7c1ca8a8ca5370e7c4bb51ff872626727efc39f1529361626585da9adb023c04a80c701aa4a6a5ecc7050e161c1c5ec4d0ba1c616848ff4b858c0219da5bec70b1a792de65bc8b850b422df25bcc5a90b4a2de21a9c50d27290d461a88353006527ae385870917410e4e99e8393175d27564f5846513a92f7e396872b1ad52e56396872b18ed0e4e1c989ca97274e442574b8d910220cc7ea4b8b8802120250dca1b0d121a2c3428b0895d72bac345868516712e265c486890d162c2a5c4cb350d2e34325c1c5a918c52dbe2d58d8e966713442254b278e521cb46b64b078a4a208c4384abd8e5a2af2575cd950d222cd2562c23f2015286e50d8d0b0d2e2cca55fc4010909286e3478691160d20be41788368faf1f5c348868d164d24ce382870b17bd1f5e6c2869516650ee63838d3c86e30dc450d87d707722e0c5c98b89171624cc1e38abe92671cb434a884b110e41349a68b8d0d422e521dcc7d714360dc438089330d424e8c1e383b9266635446b58b351b0e36445ee85070e2e1cb434a92d887731c6c35283b892670f1c3eb8a1b1fbd1f5e562837194362d5c50d9335078e286c64e8a1b06e22dbc3eb8c9e86e3286c1b8893314360cf498f93a715d64eca7efcfdf193d1f5e64587010fad2bae28784230a6e12c402681469267286c19e850f0b2e24cc237819b012a13d407186a727611f5e3eb8aeaa763286c9d893b3a766327a193c327056d4ece1e38b571fbf1c046458a191fbd4ec6331934ba6962d5a7efd34d193934de2d28d36976740249624acd94aa07fc4e64a1b959a2d6c50d8acd078e2ecc647870107523f7a9b9c7212687183c37c5341809a03f40554d418b5616946a04acd959a1bec50d8463078e2ecc4f08b52814b029421284b0a67b0e541d089a4a5e73f5c39350d186964b2a69ec6fb21a12b369a18a1b078e2b325b6c5ab1a792b3656693a317664d021dcc4870e8a0ee44834acd976632445c0939690c71f4c429835d10c6188a47cc50f11f1286e50d8b5b14362b341e384630e0219745778c970d161cac5b64a1b959a0cf49798a1b263e1cac32e86fb10fa222499e904d14994cf604a872b08de4cf437d88990f3a21f444484230cba143c29b812d0b2e066c0c181b7012e12c427a939726e64e8c353903b01c54e5e37d934ca67b197437d933c94372b3419e92f3084619742878537025a4c7c2cb81830d160f1c50d939715d22b9482688870f3206cc0ff8986a72f13c42fa904909614dce8268c989a131c143838d08a5e72dbc566c3c725e62d6c9b98701159a2bba9b9d2f3191d4d4e38f86f8a5e70f1c5c092f326871bec23189e0a5e71cac37d887d1112413464486a1269a32425c0c687170123e62999223080223e2959c39b167d2d9e10685f490c7104c09685368dcb1c84979433d8dca0cf462d4811a566218c936433d8dca2d9c408833d158a1b945b38701272d13fe27f92bca6630d2c1e14b6796961b963728b6706e14a4e34a884aa49b10649638f2d9e5a215a7efcacd055d2efe2828b758a0634ea5b3cb67067a2b125b7c3c727952dae11f823d14fd2d9e5b386e527461bfc231934296cf1b943509330966f106c20c8cac8dcb0cf456286e5067a327c1e38c770a0a1ca437f8a2717262cd46c386951132283c4138a2b826a149a513d38116ad286634a8aea9197106429246e5867a2b1437283c716ea0f1c515833d143213c42fa84cd090e232c8e94a19878e1b9423183c90e56289c50c4a2b867a28ac562c3c717652af62828c4a945f09fc9dd4a2b878e1b9419e8463145e28ac55e8b6715890d661ac8876958b1cac37f8c7f249a2b9a55ecb6718e528ae5a78abd0e562b141e48a2a945f1bfc5178af1159a3242517c3c9145d2b1637f8fde8dcb0cf41e38bb30dca0cf41e38ac5026e2cdc39486ff16d62cd46c38d6b0d2a4a4a59bc6ff1ada362459b872d047e1a5443e87d310464dcc9d946e5878e0cf45d98bbf078e1b9409b872b0dfe0cf45b7872b0dfe2cac6b0868b25252dbe343887d10a62b345b7524d8d163f7a5e1c0fb01552efe19e86e5078e2d9c5d98bbe96cf1cac37f8b66977f1bfc648934d17031a2c57348cb803e4422372c72b0dfe232c34386e491971cac37f833d078e2efc43e8823176606a45c085051196149a5dfcabd17674ed4266848695c3150472d48659eb2392224ed3b110ad0ef600e90d2867b0f1c24e833d077a316c9d186a108c62ecc5708c591862314c34586010e2a21925d9c463158e2f0c5df8bb30d1618043898865887219d4432885d0c6d18f63778744867b12741e3833d06e34cd45ab433d877a1bfc1e493a30d42118c3958371067a291450d8a4d1462140c38b868b0c024d4a19ec3bd27461a8409b863d0d16493419e8395192d0cf619e872b0dfe180438a867510ca21841ca850318d949365d48ba10c02140c926463d95de0e545614371877a4e8c35084630e561bfc55d8b55167e2d345a3868b0c021c5428184390cea2194417885d10c215141b8863ca6bb223442c8636877b1c6c98383bd0e894cd69d19334a6a70cf49a98674a49b493433a534393c24d0a55ec6870d162af2998c72b0dfe2d6c998933d96aa4a46425888720992906300935c893b12741e38c5f18c2316c57086fb252120c63808acc8faf)) (q (ReplayFast.packedGroup 6 0x38aa45c4bb07fa10fa8abc121254940ee0ef9156815b03fc26084a3015a007c23f4801904220027e8c0ef00ed24be073803721252406480893c9253522c462490192023f44497948d125216a44a1871d20755236391903a9fa3019c0328901072a244438e83851fa2250aa45c3a1120152260cf8596a1c706248715487867e0eca7c1c36b1f05521609b852aa3571bd4376838a8e8f00e43a391aaa52b4a5439354838a8229daa40d18f0c5d51fe187947d845e27caa3dc659281d1d4e10d875325f90f860ec83e0a2030db488053ef8d0e4fba9eec68727b91b5633f86d4a58b1a1c9624c178e52305a614c72918514b9608c92e4a4b700c492d49a3881a268a2c3c72d0b0d424602e9090a4cf100493351cb83a6472a8dcc3092371081607682048ff701743fd547986d24bf2a3bc45b007601d28e3c7b30ec201cc002826e94ef05dc53b8459202a22540088003238d51d60448d68a8e71bf49494eb98dfa3ae2a38c5c30be951be02a9027029151b621c80711c7151ae1e58392a8d31c24393546782f61512a32c0550859518e08490cca3db1a948f6503d8a0a04cc293903d209549961849264a8c316f42fa545fa8be36543478d0ca8bf1a143448d0e914b229495e48678b4a219aa2ec0cd019e1af2a2dc08f012a12baa2cc091012a166aa2bd22b232612a2a2ac1651ce1514e0b2856f1f5215b2a28c3a116a9513e99e9418a89b1c8c1c9544b8dde1bc40954393a3fe0e4aa24c6f50dda0e229f9c27b07e5357638293f28caf195c37c4d4183ea0fca0a6c055029934ee6a08d3b1ab94f2e39193ca967f4c0c59f5447a79e51165469443873625da9e7c3a3279d490e1a1924285c70af4171542f8b7248ba614c72f0e5630a260bc72d0e5e305a9b3c4210a2214da7c7c6df07653dc638f93669d230254a174e8b9d163e3c74a82dd1eed3a2e74582d705be3a42745ce8b05b23dc2a20d33d259150fe26285daa87b1b2c256432f818e034c19752c98a2a4b22a19c0e1286550ee18182caa87307ac0b5543797360e6c4db50e981ba43a2a1ad41b060e0cbaa19c0cf065d4b86970817f02ea37c2a18c1eb024205a2a17c401006550b6206847ea85714dc48686ef0dee144c7e5822128530e2c1c381f102d54f4e7ce941927a54fae06593eaa6a31c049a853f3a6064fcaa13c311050d5006a009425a53626741d18a8a9b0b36142cd4fd5862a1b027d4c4cf08993e9e2a08d689f3b0d0c9644f8d9c7e3e747d488a31f190e361c683849f4b2e8c2d28ba49c4f389c7d284571f4d2dd67ea8b751a3106460c88596a8471c8499e86f8a8430ffca084fdf9fbe2d2aa0fc38b283b049437c541b819a032c1f952078dfe481aa0cc72326cd505e341869f059550461a3834900653f4638292bd07a63f4299ec34d2821036603380d9267950562ac854d0df1504e06680cf0d8150461a78032a81f0c4c143540d8e6e1c3464b510780be441aa05cbf907aa2ebaa04c4db0bcd34ee2d48d3aa80f1c8c28c834f0df1411e28385ab208d50167e58033027a14d295bd2b70e46478e37b838693ef273465283a116b927c638091e293cf2f6439349e593ca27c42d589e693df27dc2d089ee8ff301843fc54038e4a1be2a00cb5b27ff2a7c1ce89ca872f2ebc54f839713954ff65f583d5173d4fee0b39216a7f331ec2d28c84a7ef047408f86f88e231c1438853f583ce0fca94dc3a125352a761cf8a9ca75f087c86152d989b64b6299ec06501ae0fcc1c24d4f8b8a059c2b94b3f8e0e353a1c8cb3f07214b6620a8fbc87230e445ad4b3fa5b22cfa788c51b090111b625691d308da4012786c419176537ae7888deb08b23c322b4c56f230a15a2959d2bd275e1c9a5f1c7050e162f8a8ffd33d256647fa9f9c70d1a994fc61ff844ea7df17fc33a4025899a00929f6c7091a794fa6282850318c54f0e20d93e8979b4f0c44047118e1e1c445e6501b8e1e16ac283901b0e6d4fae06785dca7d310646574ca7883610646534fd58a0a141c68a44eb89e613ac071483990723f525c6c72b17194f9e38f86f925e3183497853e5883a14da9dec50d0a6e015c217803104bd1ba6374858aa737054c1c2439387262d6a73dc6871cf54e36124825300654a0628b9242a4271a543438b34a0af1a5437e884b11024e6c43788430d8e0b5c9ee4fd7a71a4f72685c2f7250120de2d08d0b20ae20da78fc6fd0e564ef273dc7271fae39ea36bc6d71e3d21b6909886c8b63031441f85b0a7c713542564025812a00929f0c85324b1201e4038856a7bf1b742c547d78fae1a143458687165134e62d285a91a7120362d2880c93cb16942d489e4970716945c153dd8bfe19da5d9c72b17654f6e29486d7258920de41b93a6a77b4ef443e53b99056220267ed3b919f94f668d18452a7af1bf49cd449b89ba126a9eac0cf0bb5415e2099056a7a7145c7f153d1874626e29e7c39913494f362658482a797145c37c53c78982120a9e1c8330b1520de41b882325ad4efe20a8c4aa55f119495753bb8c724ed6420886ca7671ca43958d96a763132c24053ab882a40a2588d3ab0d2e1a2458853ab99ce1a2c57f53a78a0a162a9d1c01d006210b2622cc35082a31129c8c6dd189549063019240964f1cac5934d2f9a5e1a143458b12967f4eac59f534d8d2234f299ac609049618ba999d1431fe1) (q (ReplayFast.packedGroup 6 0xc3c1898fe9210a39347278e4b1c92395c14680f7043e41d2a91c53b01be134c72d85411c8205ac00d883c95c30404031912b01c639040f48ae0aa4303c403b551f85f6393a130c22104c1547622c84551b8a3f2472854a98cfe52a21dec2a9077a4212a8dc4cb0b1d52a681683c7267d423e045908ea91306048e387a514c6080c72081a904e60da472791d5011602247258e43024249ba8eac80920861d6c00292e884e709cc80e908700024752a3dd0231b8901260248082971712845c5519d851e0b5c43d4785897612dc72a8e57012a1e128abc36707e944068808e40903307340e881cf103102ce24481cd0166393c0ec81dd1033390c720859322ae0484273c3c9034d02ce26580b3017e07343a191671faa0fcc361866f0cfe0ea42738e4b233a2062a05c29d1c8d4d4e0f8816f25ff154c72c52a98aae3962893c3bb079e40ba322d1270ae518fe322863e9c7b3fb46fa4e379c7a38dc22c8fbc9c7b115422b8e3c98271cac6094e8f9d1e196418984d124561134018840b05161a0c1f586c0a17326e45a483a1189d2c3634a8693161942066308bfb18fa40f452a501b86824a7a747c65924563a3a568cba707aa2fc22a5c5550a961be22b0cac315a20f54578455b8ab6158482a4f259c0605ec77d4eeba8163292762c0ed21713b0e62f8a53026e2d6a75fc5670df13af699e87c09d57059c391856c9d1f3a3c32c926298271cb43978c1289233aac77584911cad3aae24a848b1ca939ce17d910a903703c440d8e729d1f196418984d10ba21b0434186f5045a0a2c0b387c09d0705dc0b04e7989a251ec32c803108a539de97f8d80867b12049d8848501be0cf4a44414f80aa053a739c48b295139a602590849bbf10042184c4da12a1fec008843e952f25dc54b81ff14292dae093819e95172a2c5b58a9897b7062480d4bd78d262bca5c6cbd7189a2f6a4a2c431080212b249ac36b1349249e3448b8c923b14349a9490b921623d2109c0d1018e084a48bc4df0bcd243e28281330a4d242e46f8935125a249c48b8905857a02540478093012202647478e6908ca062448e48dd92162374482890f08ca25126ecce771d85251604a808f01223a0c4a28f25036239ca4a2c095011e02447418ebe9213108ca2d4903918e0e8448148f7921223dc56f41cb811e02440e58093128a377a4f0c6fd13c1251604989451d8a3aac0bb88b4830f12ec9544185830a061c8404dcf835e39e26e6cdd91d79372e6e6951b1b960b5c6e7551b85b20b74705551981a603441f65517818e46024a3c94712a9545604a80930d05387e28685750add38262988430912f1f74a4347f7912e1fdc4a54dcd9b9a382416f8e1ea32748ac8c984aca31f108c8c7920caa271cac344884aa6871c649a15511805e146ca60c59b298216522ddd2f3258911be23785bb0b29543e04980950efd09662148258849b1824126920ca1b30db486c550d8bc20754103550b84ca0adaa84c419263d541e2c98ffaaa0b086c1498270aa07128c07f84c109f547563ad8072894f129c8ea4f1d85160ada5d9c5fd1e3927f63438bb293df05a4016828a93cb27944f789fcaa03153c80354ff87d605aa2c7c40d0b1e121aa7ed3f7006553ee1c3838b03e2507c965816aa9f30f9451754f78a1e14d49a4c59b25eb4bd42ca521fa43e4d22a7ac70925e5457600e915ca9e7013405854f1884614caa27d44f0065499626992648ba31c6c2e88744a85b1454a1647c781de0bdc10e803905ae0a7418e87c7048543eea63829d21f553be486857529db01542995037a052140c81b54eb865a1a6414354e98d9a4c32a73c11b023e165aa72c4f10951538e049830f28c5399e0d881ab1ccd478e37791e297e732645f983d51751039e0738076a9c31adc35d84d30e89537e18782d2a9bb130c22853df8b4a3f3c41993df0e6d19e639586789e4317c408485f29cff1bfc4254e6f9cde06bc0d58e7e9cdf39bc0d88f209d7b3af47294eb59d6a3922761ce591d8206b47684ebd9d9606b475e4eb59d6a06b476154c78072531aa6dc03900e937c60bc81811be1536614b91c6a9af00ac21754d5822a0572a69d3f7028d534611782caa99f07b41e091aca99b192414354cb845e40ba87dd0fb063953266fb81771ded531e14e8072a98b032c06f84fa971713045c54eaf88b23abaa61c19f297b006ca5e54c183de067aa5fc1f302dd31360be81f917ae31323ddc21d05ae1eea3b4ce4d1c8e1da472554bd805e10ba86cc1d121b2056aa5dc08b05ee0b5c83454b985ee0c8a77fc3691dfd3e0e1b68f82a96f08a41858284a8730484a1c4215820208528b6c16f02da032c8b654b58992101c2294a45937a07fc5224acd959a321aa59d031250a18baa58c401276152be2de8596a95b04640b654ab83e205baa54c4b509cd529e34694a58dfa4a3436d86d92731103e37985970b36103c9d854a3899611faa50c6f70de215b2a4fd2f30c49527625884fd08e212ba456c8591159526e23e8594a9331cac37d88730e0a180439586fb052a18e4425885aa92f03dc25c9068a92b1f741d9549380ae3a428dfc5cd237d4e3e397938ea62f0be498b549183c6067a0dec1bd03c6067c01091d8802b0fec0218014a217016c885548f8c9e175a12ec25d078a40ba8cbc36d232d1e16082806303ea1e12a46c0930616) (ReplayFast.packedGroup 6 0x421400e94cc8407018407b8e4503a205e425b80f5077a39241b58a8b1fda1e2484b87ef0fb61e8ca9483a7074a081c1018e4b0bc208a41ee8089018a0bec72682a90c92503a1eec1b70f2e3f3c3ee91e11b1e0f727f6c0f71c8a0744030816102b6150400481111cb6031404881ef05f639340819128951703dc72280f502f2074480a87a502c2056c1018541021e04440d48e5b254a219472a43bd86d6086c148830104da1ecc85e9015215a00240ad415386d603dc722817903a2054c724821b05220c04136919b0f66390c80a87ed02c20f7c29d85410e6a396c0f785e9287d054e7f6810506d60f4c11a815308260ef49089449055a3fec3178e4d053608d454582f32a8319249444ffb855a0c1487f43bd877a393414d82ad15192b861b58e4081ef3fec7298ae101ee393a975c30921d93fee976801f107903de7fd8e4901ee4baa570cae11c924bac15982b51c8e3934aa584c70af2395aa71d30b1c8d2b860808ae1055a4212570c2ad003a0c44a66431fa456395207bc1011ff2391c1469479217a1f243d990150f5e42bc15a8e4d06d20c0407b8e4b01260c3c18f80df03c6079457095411c850c7e18780930202018ca718e570af2038a07bc1011ff2391c6cd8d9d05ae0b0418f831d0d0a03dc951554b8202018c0f3831501c6006403f5549875a063a8b8c1dd00ba0dcc46d90ad216e42f4007827491b7002400588da94d3022c10f8f5914d2391c146829722e23712aa3c21f06e609d43c38936aa47396ca75c54f1cb1536e0e881d329733904a0ec37d1c9d4d8e091941ca21f087417e829304dd2cce0858e57096a12dc25c8e551ca6396c2038563166541de83b807689d3040c6e28039020e39140858e5701ca03340e88177221e392427484b5096e470c72a8e53050e0a2ca5a828d06ce14ec03990791d0513a607281031b8a041c722910f1c9205dc0e880390116033c06684e91ca64d8c143828b051a0d9c03988a10eb60bfc3c08e4f02c20ddc1bf853b27b113a60838e45020637140bb81d100b6042c72b80e5019e032c22c8a770a82536c29d8e5b0eca1d7c40e95291c9e459c3a186c309d2176a9b1c031019e11328e1c4b5096e12e472a8e531cb6156ca5a510f83a20bf453150df82ee05a472050a785ee0b5c85390de842b14ec2a09522834f077c0ed81d51c82390c8e18e4482bf0c44016812702be1be4a0c871f0515057e087802f005a054c0f680910a760c4403386ed0ca60a1c145828d06ce069c725821502be1e243e6918d26c640048b3895901ca1b0ca7594b91c990856720817902f639647228dc5042a04048878572834f07b41bb831104520f04169867d259250640d355458f02550c1b3837d1c8205ec0b055438c9203e2aa0c9371c813fd625c8ff4aa7f07d43a1867f0b361772a9eca631c9154ee33782d2aa7348ec72c5537801e09ba68bc4591a2e18c436686beaa6b018c08180e2aa671cd41b383a907ca0f7472755318bd23962a97c3a92a5b06a40cf552b8cfe27caa94c08b05fe42b2977c66f0ed1447617c82fd1c9a44747255245898e1d0c2f485daa2ff4294922489d80ce531c0398e47006a088401d8033214a394210ac5eb03d20852432c061096a023407a889d08aa45547288e591cb645fc7269527162e42b44048771215642f44058864962f07340e881cf1c82390c2a9812102d5227607a8061096a023458b8e4d2a4e227485681d503a2073c72d8e411c8648f60909153a1de3962739c1f302d5227625a83fd21561104318948b0a7603d4030808d2a4e454c72d81d50bc2150440480c51c82205c41f889d1ce650e436180cd019e390c35f85850e6a16ca8a9d0ab291614ec85e806322a6074c0e881cf1c9e39047218091247a0d9c1be8e49052a41ac725874320020f04a0d5153a2a649468118e46a2a7549c030808d096a03d440487c5217a54a414d8a9090cb12d404687c52046391c4328e5324a254a42ef895f010a394406580cf08aa4bbca45858322a5219691d86310c9e2192928d0231c8e12d404688170f8a54a44af8e5124a211542725529aa4e0a341568e4928f23d641918e4f0c621b0c8b35155811a1154728917f1c9a549ca8e8e4501ea12dc03081d50eee20248399155019e4b7aa93c2f505ee0be47258e4904520ab4a665155aa3a39142f081d5011a1154728917f1c9a012c07a84b700c21f140419023051a0ab47238e49043651e417c8a690646393c062863108721b0c8aa883f0e6a16d22bcc28f04360be425b806101ee033c26984cd1cb6395404685791c8a07542f08809102e39cc22a92df1ca139ce25b84e525be49422bcc08d096e0184a8e85790ffa42ac83990ad04da077c0ed83671c82470c72149efaa3a018472680f7053a00e403b875b0fea421c4f78e4905f2086c136836709a6133472d8e5524ea522c0ef81db0a76390491e8e4293df547472680f7053a00e403b875b0fea12cca93863109a6133472d8e55011a522c29d85411c8227bca1c837d1c86393c0ec8e72aa4f44342668e54aa4b04049248dc52a3a0a7401c9520aa4705c47204785897e1e1472d4fed9ca20ab47f652d3962e39322bcc4bb0af2522a7fdc2ad25d515e629d95230af239040f292d28af314ec2a08e591cb63f242f58ffb243a15e2969c10102d650e40b792d30036390c1b38309062a))))) (q (q (q (ReplayFast.packedGroup 6 0xa64885415380463924180826b04d2393c1ee84691ad102060118e49010239040f88e4f060203bc72b81e51c8a03d40a98dc508b212dc18f83a585321d2218fc0ef1cae020472081e51c8a03d425b81eb1c8602240e680231c92017c0f88e4f0602202440b81f31cb617840a98dc508b213942448ff50d86031441f80df01ba18c435f87350b6619ac2c18585051a39548858953007639420a9c0231c92017c0778e57010239040f28e4501ea12dc0f58e43011207340f88e4f060242b485e90ab0196054c03f8367009645b4728853b08aa45d2040c0ef1cae12dc0118e4900be073418f8e4501ea02042a08e5b03ea07bc7278e4302220c041b98089215a424485e81771b8a054e0118e4901963fe40428e47051a4bf2040c0ef1cae0c7c72280f5096e054c72781ed1c8602040bc94748103008c72482f91c9a054c72780ef1cae0c7c72284b701ea29dc6e280231c920204723829106da0e920a9c0ef1cae0c7c72284b701ea29dc6e28e5901963fe40a98e46863f03bc72b84b70046392407b81e303d2079c6e28e431cb6393c07885411135080e00f807e81df03bc6e280f71c8a008c72482031c9a0be4079831e84070374101431f81de37148a38e4701ee39140118e49063e05e472081f103d607cc7d38e4f1c86396c85e808921ea49ca18fc0231c92439472d90f5077a02240048e4303d607b47208e4f063e0dcc3c350e5a1ca07cc72050e583de390c0fa8e4f004639241b990e50f0f1e1c87c50f5897e43d472950f9804639240778dc5228e538a1dec0ef1b8a451c72380231c92017c0e680c50eee40548398fa7077a39027d3c0231c9207c4727836926150ef60778dc5228e391c0118e4900be073418f811103da0ef4727431f804639240e6918281df008c72480ef1c9e07c40f683dd1c82390c18f901522c90c7e0778e4f03ea396c1ee81ed03ce3914076831f1ca643d472180890046392402f81cd0ec243f47238fa7018943d625e8ffba1fe39527d3c0231c92037417e82f921f10c7e0778e4f03da390c04481e71c8a03b40fa8e5b03e2390408883dd004639240e680dd097e15048e691071f4e405472682fd0ec2392c87e90f51c8d03be0118e49039a037c065830101de39040f581f303ca390c72d8e45011203b47fd831f1c9a1b448e387a1040e177c27e51c78046392402f81cd24ea202472a84bf1ca643fe20392ec863f3fec0778e4103ca391407680231c92073406f80cb052e0c7c10385df0d9613f218fcffb01de39040f28e4501da07ac721808903e6396c0118e490602017c0e687a10f4a20248e384bf0c620c7c7294ffb9ff603be87f80231c920dcc18081cd01de4c3472280ed14c503be0118e490f1241cc14c80231c920dcc0e680dd1bb64bf483580ef1c8e43e67258e4d21eb0b9c87a4469a0f201e21eec1e703e239140bb8e40863f12f418f402387ba008c72280f703ca43e46e24023804644140c083dd80460f7423491c981e603bc895ce4501ee3712234c02308d21f243af950d220b0ab46e24469a5ba008c234912b1ca60a9c723864f01f2392c17b9104a25744ac3c0802308d2472472782fb063a0a9c96e8e4705ae550c72551c9839a07c40f681f51c8204448e48e5aa2571d6ca86912b1b89427617b82d72139543601182ab054e393472380ef298d4b7601182a70046391c96e83dca61b07940f18e412112390a96ed12b1b8a00e41b38469039a03bc039875b0fd21e046b491291c9d35a60f381f103da39146b48e40a25303bc17d90fb07b20b5416b9128a2570ab401151299c960ea47cc497788a2394a011c02322563712011c02303ca39140c0846912ed008e89580229d27256c723497582f637120aec1791c89008e7208dc502ba008c720415d82f644a472281e71c9e078c7218469045608a472583c3075a25d2011cdc508d203b40bb9129044208a47238e4b007201cc3ad87630f021f340118e931c9d008e0e681ed004604440ae519b81be032c96e908488d311a4146912b81960212234c0dd1b8a192493f8468a2530374a664e93a61e3a4c72650ff830239140f290f982f639027fdce4103ca06047224fed8eb61e048dd4e93819603748764d69a0b6390a199c2e7066524d649a8e4e951745a472847dba10a3712011c6490452392c1108e470a7600c40148023089e394c2a08e5b1cb2134c800874303ea13a493e924502191e8e17b8e4d0c9213a2234c29f1c8d0f6e083912a874f0a3418984d5055a0aac15386491b8a39347498e4700720e9c7298459096e54843ad87610ec643043f487f50f021fcc3d287cd07b6037c4f784d31c8a396c0c0950c87b737147498e4d06261afc35d87350cde0b0472580f9261a0d9c72a83fd291611ac2c184691c820df472782fb07b60c741d482d51f3111a629d8dc500ce05ec2a090891cb2396c72181ef291a17542f5810c874f00e432484d509a2175c1d38e510cde116ca90875b21821fcc1608e4b261a395424884b507f611a21eec2ab1c990e9e18984d10d750e9607b8e4501ea05e403183a70c62219472a83dd0206393417c83a526150f762668095062a40040718e5b03da1504721808921f235a472582f929d239321d3c21b04e20e9654587b284070ad487f415381ee39140bc81d100c2054c72b84b701ea0ef47248203051a0a6c7268103060a) (ReplayFast.packedGroup 6 0x39e602f866f0cfe38f69d78e4a98d731ac72d84bf097a394c72a8787889e1e1c75f4c6b804635a472984b71cae31ac25d8e5498d739e427a84f7276231ac34d86f90aca176a6b4c563089d1f2e3ca81211c86076421e8e4900be02240928123016a00bc0628e3d1cb61f2c25b84b51ca639542b1864b29691f2e0178123024a048472181d9011202d421e8e4900be1e5406280270042008c25980e31c7a396c3e587b3005a395c3d681051c9a371414b83230d8635a472984bb1caa39e4318907f2a56392a73cc6bb0d7e19ec39f86f89c7b12fc7298d698c9646323cac021004e008c3ca47f78cde27cc725443d824a048c2d98021004e008c21e879581ca03c407184c71cad10f63fb8e5300c20484721879506fa393c0ec8123024a0e0c37c8367011202d421e8e57096e1ddc3f781d9016a00b48a483d91c960ea433e94de887b0484721879506fa393c3fb8e53005a0a1c146806103b2059404480b50042009c0119463098e391407181051b8a06044e289bd087a10e483247f78f2a048c09283830df205940178655089d196e32a865b0df11fc623583a92a751e560928123005a0a2c011816f0e3e02ee32186f8816b0bd401680bb016a19241454269804640ec0ad81631cb614ec2ed8e590bd6057205ac0bb0c920d3c1b38269017602d417a802d050e0a341558e4d05ee0bec7258e4f0cfa0df41bf86f91c8204a4721910502f6424c01c878fa4fe391a3a6c2ab050d194e1e08e4288d31964226426981760bd4087802d04d2131c26884d3099a395c7298e5b1caa194c14583670cae11a472085412076405ca454469805a02ec17a8653051604941c1837d1c9e51fc234465788b245546e246538c9202ea134c0bb05ea0084013802d0046038c13482d31c960bdc72686490d760cb41434269804e0bd4010802301c602ec017801b005a0d4413485b305161aec14386c1065a0f94a8f8e4c8b67194c32b4269805e009c010801b06a20ea405d82f5021e00b401181250a3a04a428c8e41090e390c72a82690c62196472982cd0fee452c72d42cd878e40b41e1426985161b041f289f3266102ee724830105fa393c72583bb017502f63a1953f0a3a177205dce4905f23934011802705ea02eca9a8dc50602393c010926b1c8a2c5c72b82fd1c96030c05a802f005a0b4c33e83ed23f20d3ca0c8743102e1aa472d8125089e3904a418e52817739241808e4f05ea008c05d83f305fa392c18083bb1c9d02ee2668e5509a2394c1fe84d31cb6008458b8e5705fa392c17c8e4d0602393c06180bf017a02ec17a810f005a1cd435782cd05a60b9c1d483c11c8e390c10d858512961e3c3ca874d0fe200e42d98dc50bc209a258bc023098e447240bc7410cfa1be23c3c4cd0cf649da2c7c58f045608b42a58e588b1f00c422744919c8a0394726817703a20d9c18980230542427c3f795330922056c80a8761298e391c324927e892305dc0e8810f00060444a9690ea88d30bfc725426b83ba1d7c02e80f12a52392c3ad87f500120044404830105f6392472684691b8a09ac155928888d30aa4aa043dd83ba01740788177063e0ef43ad875f0fea1e04741815b0a76004473c8e53096e222ca9486312512392a1dec0f128ee3944852807508b2394c72c90310c9e152c227431f83ba001c001803902b6391c3c592850ffe09ae318888b0cb2394a101c05f043e022c078829906d241d48358e43217a49cca948e5b03ba48f472041eb852e3f420e6c2b5228e1b4471e41538612433207ac0230c6203d472483050556134c96840f581ea371431884b701e2018401184d306121aec8b3866f1c9e054c88d80e31c96024410f90c31c85054e18080651c82077453140f5804603dc15a8e452a2e219472a84cb061254d2077c0ef0d9a3932077c63101de03d414d8e4681eb3fe4066927f052a3922077c0f71c8a2c5c92895270d8618c407b8e4510ca395425b80f100c2018c07a80ef1c960334265867f2826163c39f947c81eb132c04a84b701e2018401180e3061e52ec72540ef81160b5c7ee40818ff610fa011c0231cb603d46e280811ca6037c065807f1cb2007c8af402381ea37140778e5701e2020472980231c92073406f80cb09723fe403f8e47003e113431881eb1eb24b4a07ac0f501de395c0408e5301be116c72886470bad03d60778e5701ea12d472a84b91cb6020472995011cb103d60778e5701e203d472281531c9e07c4720817903ea396c2f081ed0222008c86c8e4882a703bc72b80f102a609ac6e280811ca6037c065831f1c8239642ab820308950c7e0118e4901de395c07881eb039a0c040408e5306e645c480e853b051a466a0f5c0ef1cae03c40408e530046392406f808d011202ec72a8e43080e07ac0f68e411c9e45c429d844a84d703d472280ef1cae03c40118e4904d6022400080091c8607ac0f68e411c9e05dc98a91b484d703d472280ef1cae03c40408e530046392406f86470bae3944135830105fa0be47278e4b1c9a07d41ee94e91cb651dc24885e1217509ae0778e5701e2054c0118e49039a446207ac0ef1cae03c40118e49039a03dc0f281e71b8a39049b58e4e81e303c407a912a84d303dc72241538c62054c6e280811ca6037c06582030899054e31880811ca6008c72481cd01be054c226922b07fe3954728808d0076)) (q (ReplayFast.packedGroup 6 0x159c3b8877711360eec0c6878d10161fbc29d85411c960ea472d836f05a6038c337867f1caa0ff4235858327d61cd41ef456782c6394c0908e410042009c01184b3096e038c72b81052492371488a8e44824747242298e490242060ca258e4103ae058c729810f005e008c0708315061e393c7258373075a048c1dd818f097e12ec25b85831cb6395472b84870d6217748658519217d15960b18e53024239040878021004e008c07280f101c6395c26284c11cb6473c72a4453805a192422991c91c9a0c143a644538112048472081d7016a01740c1864908a6031480a944b02c6394c087802d06260a2c1b3834f2076396c26982690e860e22229c1631ca604847208021004e00b401184b3097e12dc72d8e570626518c3d6828b01c60d3c082812b1b8a147428c849127d510f60908e4103ae022405a810f21221d3c0bc912a831b058c72981211c8202240eb810f016a42dc72c85411cb601743b8878d2396063472281a9226d0eee0b18e530242390404481d7021e02d485b8e590a82396c02e87710f1a45e41d681a9239644dc722416382c6048472083810c9e0eea1fac2991c910eee01783bb08990f861e08e4a8777058c1b381211c8200b4070828b07030db4724416382c6133c72d81211c8212cc0ef84c31cae03c408780b5099239540469091019e006c03f897482c7006c1c08e5702c63fa46e2416387763934017844b0a7611340908e41021e0f842a78e5b03be058c80a817b239218c405a94d90cb239221f0c02f0896146480c812129d615b21ddc3811cae0084013802302a7042c0a94381805e112ca9180f1005e1134318844b0a3214ec0908e41016a043c0ef84b9216e022446d8e431c92049c32d4077870201da1d7c29703d60e06002826c8587048457042bf8cb611320c5c3130cb20a2c22983670a7624da091c7930fde469a090c0b5021e00bc0908123024a390c044818b057e0c2418a830f062639347278e4b1c9247241d6805f075e0b0c7298d691cb61e1c72a894b097a420a161c18b061239341898e49052a0c54727830f1c9645f40c583131c92017c0908e43062a393c1878e4b075a087c1848e4d23920afc0708089016a043c01787af217a42bc3c690ad0586063c25d866f07010ebe09281230c7d0e062c184871ca90dd614682970fb50afe0c580cd0242390c010802703b6076472d90011c9d062e1d780270042008c1ba80e301ca0afc727843d1c92017c0908e430112049409180b5005e0f842b3866f0b6e39542b2838118d61be433e83f51c960d9c0b2821f20d61ebc85e90af101642b4161818b07750e0601182bf0702393a2b2c0230246049415f8e4f0ace16dc72a83e10c62192c2b28e528b6f19ec1c086f88acf0f841ba82bf1c9e0494091863f1fa915961d780270042008c1ba80e301ca0afc727843d1c92048472180b5021e12ec2b28e5b0ace073c72280f7249254743a48dc48acf022480e836726a5159602f808903b6407406283670f220fdc1d4894a87c30ebc013802100460dd407180e5057e393c21e8e4900be04847218089024a048c05a810f005e00b439a87410e861be472d81db0aca395425e8585018a1ddc3bc8791107e41cc3da894b0b6e0ea429d83bb05a6392c8a8906a877719bc305846b089e0ff472943af86ea0494091802f075e404472943af887a39241ba82bf1c9e0494091863f075e392c1dd86bf0d821b34365867f1c9a395c72a82971b8a03dc4328e448777048c092802d102e0eea1d7c02f0242048c0928375004e008401180e3087a392431f8c6b01ca0afc727805f1c86022405a810f07021be41f087431cb6076c06287790f2220fc3da83af1caa159633d8ebe87c31afc36682951c990e063a0838107e90ebe0ed8d9b1b3a0ff42c2894b08d60ebc33786730ce23f5439a91210b6d0dd615f8e4f087a392402f81211c86022405a810f0036009c6cd8d9d019e12cc2b283e11c961344729914509a6133472b8e5b1caa076c2c2865707fa031485687790f2242ac3da894b06ea522c23583af0c6618d42b347cb853237122c3c4d11ca5159e29e867110ed159601180f11cae15946e280ed1c8a419c72c456581e2395c07b8e4501e6073472643e18242390c1f081db09a6396a1f0c4b3087a392402f81211c86022405a80c50ef21e443da836e87770eec1694375819e222c03f8dc486df12cc087802d09a2134c2668e531cb639542c2894b07fa1fc215fc43d1c92017c0908e43011202d4087802d03b21e543e58791057e12cc26884d3099a1de47298e5b1caa1ed42c2894b07fa0eb43fb846a857f0494091863f004e008401180e30f961e443ca81211c86076421e8e49024a048c087802f005a31ac2b382bf1caa39e44f990051c96160caa442bf805e159c6b48e530f2a04847218089016a076421e8e4900be048c09280270042008c0718c6b0ef21ed43bb87bf0f961fb43c8810f005a366c1fe856513e61b0472587350e7e087c1d683e1057e1be4861818f06ea0dbc2fd868b0b0d159602f80230cde11ac2c185650df219f471e45658e7e15942ee45678f2a04847218089016a076421e8e4900be00bc0918125004e008401180e318d61de43da87cb0f22043c0168e5b1eb239542c2894b075a392c4f9867d0cde1be423583fd1ca6159c2274f599c8639e475fc597090d) (q (ReplayFast.packedGroup 6 0x8c05e85da80e339146e280b31c9212cc011806d0e8602d42ed8071017b4b9c72a84bb29d6394a038c02309661d0c2ed853b00da05dc05b80210222390c03883a9112a0fdc80a837706fe1d84150889c816b008c8ef864922cd02ce05b80c10186298a038c743018212cc2ed93090a76160c879889480db0c4c18a8e49222a393a010c02f02c6394c05e8e43024e04a401084b3097e12ec25b8e5b1caa395c2c984870cf61be439f953125cd008605e8e430242390405a810f0042009c01180ef1cb601b4038812309a6038c0598e57249244b40828e451c9a37140bb928e816701c40778e5b0246063403681211c8202d408780b31c8a07441b740b382ba01c409180ef1cb6063403680c51c92058c72981211c82017405a8021004e03dc932951d1b8a39348ac80b30ffa1ffc8398765075e055403c40b382c6394c0628e492a3a009c01080ef1cb64994726815d01ee371498b86310242390405a805d00da01c40c6812322b2134c05e8e43005e522c21f8e550026164c059847e82bb031472480ef1cb60084013828d02ba391407b92651b8a0a5c726415d80e203bc72d818d00da058c72981211c82006c53b815e80e301c403680c51c92048472080b5021e0c541878e4f1c9607741b9912280e34724038406d81de396c03691c9031a01c61848e4c80db04847208e590a7603bc72d8453024239040628e4906da01b472781211c82396429d80ef1cb602d4087819302460f7c0ae909080db058c72981211c820314724805d016a043c1b98193024642b43b890910ebe42f40388439087601b497e807728f6391a036c0c51c920484720805d021e006c14682670e9601b40af40718242390405a810f2122017485690bd2156031472481631ca6407413a801304361104723807128f5064e0c9808b061e392a0c9c3091c9a03340628e490242390402e80b5003642b485e830f1c960dd483540c5862603120afc0831b8903160778e5b017a390c09481270242390405a810f0042009c0168023031a03142d9812309a60a2c0718367216e0774727874302be10f49f5415782f601e2062c1211c82064c0ab815901de396c0c680bd1c8604a409381631ca6017405a810f005a16cc09184d30516031480a82690e861c741c441938326371405e8e43025200bc00d8021004e00b41568285050e190ca11419382c6394c0908e411cb214ec0c980ef1cb6063405a810f005a0c2c161845383a2077472283df1c9d10f60ce83f287bf134c3a1927c8777132ca83430b82c6394c22c80ef1cb602f4721802f004602340008e5500ea132c2c9847f0eca1754244881d0bbe1392161c05d21221de43b783670ffe001c14586311115064e0778e5b031a02f472181631ca60484720805d016a043c0178021004e00b40118e5723a2131472280e303a204146e28177032614ec72c85e90baa160c2c98e55011a0ff43b8876f101600ec01c84671ca2391c24491b2832703bc72d80bd1c86058c72981211c8202d408790950ff2023422b8e551ca2164c7f3418d8042009c01180e501e2038c2628e5681df02f4721818d03260d9c01680ef1c920c441458129024e16ca0c9c0ef1c92063418881211c82077c0b18e530a8202f47218129024e02d4087802d20761e2c3ff8193216e022c046800d1c96395422283c10c624cfc145868106fe1be20c9c02d239215940c98e4c831b03bc724802d1c9e0b0c0c691c91c9a0c142b281938c621d320c6ce4f02c6394c08781211c820b0c81d909701de39240ef854100ba02d485b95291c960c2c09140ef81de39340908e4103be058c7298541017a390c05a810f00460c243ca8123216e06341b383731c8a393c08383ed03260832091c0bd1c8600bc016808b011a392c0918e54831b03bc72683090f2a048472081df02c6394c2a080b5021e0dba077c1211c82077c0b18e530a8202d408791c901de371407b8e45031a0dbe0bc9094831b00b4045808d1c9639540c683518cfe537a0c6c0bd1c86058c72981211c82043c1d483c11c9e0dcc81d913514e103be8e480ee8247133433f82d3033a121a077c1211c8202d40ef8a62817b058c72981211c82017405a808903ae114c724836f1c9a02f48e4863101de396c2a084bf0ef21ffc222801307f2410c728828d052e257c6e240ef831a393c013836f1c9a048c0108023239203bc07184531c9204840b18e531c821d0c1a884b70f0a49246e28e4522ae224a1a8c18d1c9e1d0c013836f1c9a048c0108023239203bc07181211c82075c044818300ba02d4087802f00361dc43c683bb06ce0fdc1d48351031e04ac2c1851927d50eee1b78e4d239210f20c6c36f1c9a114c72481211c820dcc0c6436f88a639240908e4103ae02d4013802306121e54077953514c63712077c1211c82075c04481631ca6017405a84b3099a134c26387791caa396c72b87ff07fa150432b843e817b048472084531c920db4726812308a639240b18e530242390401080270046063472780bd096612dc3c280e3249237144498e44817b39340c68e4f2392114c72481211c82075c044818302c6394c02e80b5021e008401380230eee42dc839853b0a82396c72c84d32002459c3a18959248a49f405e8e57021a392c07788fa831b048c8e484531c92048472081d70112058c729805d016a0084013802d0046) (ReplayFast.packedGroup 6 0x1d743fa90870fe61e9ca3c92711c9e0d5c13984cd1caa02341fe948b0e8e14f42a082150ea21bac1b3885f022e41ac1334273861218c401186bb0cde42d41748e4a84d318c41348e5724c23fbc91584ae84d313440088dc525d60ac4723803902c6392414686310046175c728845b2a421d6c84394791c9e0c1c0e54267a7ba161423540818102390210dd0df1c89074e149821b0072548412287ab0ec5072e03480e3005611320b1c2ab060a43b2090d505007241da07bd055050d02f616b8320810b04840cf40818aae05aa008c0f71c8a058c720805d03a2017c72b80f100220a3415a82ad056639347248e4702f2549c1b6930b0f6642f483990150f4a1f240ad81cb0646002426c87768023004472992ed003e020a008c0f71c8a058c720817900be395c07b8e4510ca39540b18e410042008c00885411cb602040448e43254a164c273408181ee39140b18e4100be395c07880851c9a549c25b81d100ba42b4855808112f202f48118e49051e391a040c05f03a6395a008c0f71c8a058c720805f1cae03c40428e4d2a4e12dc0e887fb01023134947909908aa00441b38e51088a39a431880cd05120e02040c0851c9a549c0b18e4100be395c25b80f71c8a0744078800d0102074e22a895f1ca10216081808482c7058c0e6c05f1cad072e8e4820682c7063c07b8e4502c6075472d85631ca6219440c8e54834f4bfc72d4193a552394a0b1c16325a5063e010802302d5058e0b18e530042008c954816a82c703dc72288651caa00840b18e5100c6012c74884b700c203c40118e592046257c0b58e47051a15642a694bb045e392a0c6d1531cb5058e25b80612a4e03c4010802308aa0fe40b5853b087e42ac49190ac817b12dc042895f01060334728801d08aa0fe41438631088101de7298e4900ee058c723407785f2018407884b3019e008401184cd09a6395472d808d07fa195c05e8777101242b4839875b215610fc10a836700ee3fe46e240bd8042008c0ea81df1c8a390407b80bd1b8a522c3fe87ff20e61d94087807682c70be418b84cd1caa134c72d8657011a03c425980e1004615e46e2803913de442c0afc1d51c8905762668e5509a6396c32b83fd011a086403080f1096600840118d9b1b3a099411082291c8e392c17b82d702ba1ddc8568d0b0f7e42ac160843f088219cc10a853f0a7a15048eb8e41075650720aec1a702ab077c0f094b882a712dc25a84b91cb2394c72a8e5b0cb2153ca5a41239c8e19249424121875229c2035c27f1c9a01ac0c089c480d7024c13b827b04fe0a840c091c900d6393c17d812105960b5487d878e82430604a6d8367239200841d4834b14e21fac3f7875f213e22741c18e4080d70a840c094db03f20d9c8e4806b00420df41bf83771c82427c3e681211c96072c44e875b0ec21e043d290891d8a4b5472141218c6242743c74111820e39140c0811105564c62088d2851c8e00e40838e450216395c02d80e5019a536c14f807305561d7c14392892386392ca9484e92971043e1b38168820b181431740ef8c8e175c9768665081618ba076c3130c924b4202fc0ed1c9a1b2c26384d50046017c06380c9019a49240828e451b8a03bc7248e59021e39040888e4b0242048c0ea81d31cb6393c2a9924482470be415091c91b3636740918e5100764ba43b187cd063a0c8c34892a282470be40c091c906ce413c72382230542016c01080571d2200cc72a83ff011a394c25d827320d21ddc31882d50fde1afca9982ca824339347228dc51c92043c72082f90542016c0c091c90042008c8c281711cb614ec2ab90f503aa394ca4487f90c62115c33586651ca218b415b411181da393426a805f249239140828dc5098e1b2c0778e49021e390417c82a100b606048e48021011604441b391851cb643d40ea94bb21165224723803b0c6239443168664822303b472682f90542472426a8d9b1b3a41ac45190bd0f920c7416d92a2821f0db444940ef9c9a0a847228181019a4724324927f0d7e1aec723866f298e1da43ad80f90fd20d9ca6d8491225252e202fce590d96131c27e8e4d2392008c2f485ef1cb6391487a81d50222392402f8295021e18c409080ef062a0c3c7278e4b06d2418ca9440ef8d7603bc071412180c601948808dc4822339348e4802300ce0c4c32492d1291a0a9c35d828d25dd043e8e4802300be0be414a8a692912392c6e28093061e018c07140ed8d96131c011810b021e18c40e686490c8e37147248e5300b613ec27e82991cb217a42f78e5b1c8a43d40ea80ed0302335472884a11caa04440468e4123aa019488e410f8046131c08583090246392436786cb1cb213f42f485ef1cb639140ea81211b8a04447208065021d048e15592d0824354d415a91808223008c0768a63223a0bf489e8e4a821f054c077d50f0cc902f601080230a7605aa05bc305299902d6155858f050d02ce893926e80e3371405b80c1018602cc05a802300e20c243d640b5804200a400c802b012a395425d8e530c8e2572059c0672a7901c67228dc51c9a01b4259802301c602cc72480711c9e02f424880b523be031632486be816b0d9c7228dc500da030425980230bb6176405a853b0e46160c28a81111c863a0c3c187890f1a1fbc3e6818f22920ea472594d105aa0a8489d40bd9b8a05dc49a40b58966)))) (q (q (ReplayFast.packedGroup 6 0x394422c86310bae394a006c06b0216395c0038e4101ca00446e2808b0012392c0ad92f9202a39443b094768017001c1328384800f01ac0088dc5000e041c722818101ea0034843806b000e042c72b818f01ca033c06680111b8a004c1b3872300ee3924078828d065241ac0408e4b0696002c1808e4f1f360f9437c8d170abe394a005c0771c920034843801306ce03c4146906b1c9601ac0038081031e1c8c07a81071c8a03940088dc500b609b40058809263a073c32940f180ee39240088dc5053203c207ac06b1666001a078c081078a5002040c0771c920034843801306ce41ac725821700d6001c0838e450216395c0c7853b01ca00446e2925f1c8e413c97e8b33017e393ca0d87430e6a396c2f085b480ef01ac00380111b8a19240884013804600840b4400d80d6001c0838e450216395c0c780e50022371401080230eb6003472481110e3e39642ab854d1ca6415422c801321a6437c1468078802701ac003810b1cae041c722818f1cb2154c72d85e1001a39243d080e5002237140c094db040d00363ad80111b8a0a640358007020e39140858e57031e03940088dc51cb2155c7298459030201e2003c18f0326396403b80070eb6421c3fa8e4d001a392417c80111b8a0a5c0c7853b0042008c2a98e5b097e10fc009810f04d901de0088dc508b20732003c021004605a4726800d1c92063c29d8367034e0be40088dc5052e01ac25f807703aa3914924951d02c60ebc00391a10f6d01de03580e50022371402d805f1cae1164040400d9c9a063c29d806b01ca031c0088dc500b6008401181690e460df41bd8e4f05f60a8403b8e53001a1d6c44e91530302396c72284bf02aa4924a8e8081a2b200040b1400d80ee394c7268023004205a41be8e4f05f60dec0c787230a7602043188643001a1be42ae8e5a810300446e28023004205a4150837d1c9e0bec03580e5019a016c93f8e471cb243bc72d84bf02aa52ec93a8e4b2952395203bc023004205a41bd818f0e4601ac067855f23460afa036c2a70509003625f87f500d603940088dc500b6110c2228459001a49240af880880d7008401180771ca601b403584cf1cb6077c72080f102d501ae03b8e53002237140358e4900da020472081dd1c9e008c034830d1c9603d43ad9087232d020607880771ca601a4040806b1c9200446e282970042008c0b8836701ea1d6c843906b1c96024c99040f581e2017c72b80771ca600446e2808100d6392414b80ed151503c603680771ca603c472081df2a4503c603b819280db01b4725809300ee394c0348023264201dc2c3406d80be395c03680771ca602040358e4905f200446e282972392016c045908f215a18c43af80ed22263942076c03b08b6548205ac1d11c8901b672c80b51c8212cc03b8e5300d202040088dc5004603b472d84b9097a395c72a909b245601b435191391c8903b603b8e530a9e191c93140b580ee394c010802302d6158c87a8e5a80ef073421b808100d6392417c80111b8a0a5c8e4802300ee116425b80b51c96024c18780e300ca390407688b100b62024856910b22b21d6c85e800500f2056413640ed83ba03c472740b580d639240088dc501020a5c21b8077004202d4727831501da03c472091890122390c0ed818c81e30c5401181d703a2390c7228091037e038a076c06b1c92087c04584b70022371422c808105f20a5c8e4805b0042008c40490ad22b21d6c85e853b00f209b40ac80ec816b01ac724821f011612dc0088dc508b2020417c82972392016c0108023016a42b48ac90bd0a7609b41b980ed82d6390205ac4b70022371422c808100d6392417c82970042008c0ee8e41016a09b43db90870eb607ac003816b0a76468205ac06b06d23922035c313039a192405a8e530102008c035828702ba4b42035c0b51ca6020493f8e470022371414e803902c61d8c3e691c9074e1b0c05e8e4b00d603e205ec2f7017901ae0338081062e00446e28023291a01ac4f78e44816b193c01184d10395020672680ed01023924182864f016902060088dc5053239340768069004604840408e55012a0c2407140818102391c08b8e4b1c9a03d409080f100be395c07680690022371401184b50406393c18380e30c8e23ca090ce4d09a203b208bc0f100be395c72680ed00d200446e280232236085497c84c90d86394472a803b08b6206a040c05f1cae3934076806901ea00446e28023010103c602f8e571c9a03b403480f50022371401182b10556391c724808181021d6c843910f1c96134488d4081802237140788021004643f40bd80811cb103b602f81171ca600446e280231cae03c422c80ed1c96024c88b8e490d9a0482076c2671caa394c72b8117004609a472482ab01d909a607a80111b8a44343fe9073053241fa133ce531cae12dc0088dc508b203c408b80f50046025488b8e490d9a04841338e4a824303d40088dc500460c0c88d8335066e0194173828d1c82391c1b6812084cf0bf41d2421586060cca0e9c0110f95045e72980f525d60a3415882ab1c8e045c724416388b2548208bc0111b8a00e4010802300be134c72b8e5b01e23f3422c821506ce048207ac0111b8a00840118d9b1b3a058c72492eb051a0ac4723803904d2394c31a863300be1b348dc8e5705aa03c422c84b701ea074ca908e5b0eb6) (ReplayFast.packedGroup 6 0x391a002c0111b8a0fd400880091b89000e000806b002237140838e4d05f23924002800100d6041c72682fb1c9e0bdc72582f91c9202fc0038e41002237140018e5300161d6caa2853b0a8239641ef8e5a801701ac92480111b8a041c72680031ca611640038e4101ca055a001c00105f6393c17b8e4b05f2392405f80071c8201ac07280cf018e00446e280210cb23f4c1bb837f27b205ec29d889d2a8a1d6a000c0071c8201ac07280111b8a0004060800b0006016c924400b80de39340088dc5052e01c4724400380020044037806b021a002c72a8e45001a394c0038e411b8a01b472480030eb61e048439007245614ec31895371129002e0038e41002212f400540039c8a01b472480071c8200446e2817700de01ac0868e4d001e00040068e5301ca01cc00980031ca23fbc7f286310a76536480a889480db00040068e5300d6033474980071c8200446e2817700de3934007806b01ca033401194c70eb61d8c86087cd00ea392c987806d1c9d01d60078001001a3f4c729407180de39340088dc5000b0014a05406f800203040038e4100d603940088dc50216395c02dc1532a79003e000800d1ca60d9c0078e4900b612d47fd405b800e390403580111b8a395c924810b1c8a224c726400f86ce003472980c1000e390403580e5002237140078e4702a6395c924810b1c8a39340bb94c70eb61e040b0853b21ad003e03580cd001a256c729400d800e39040358011096e12fc72b9249001701c472d400584420a340088dc5054202dc7264001802237140028e490002002614682a1053e39347238221016d00060038e41002237140bd80071c82016c05a805b00161d8c3e6875b0fea43040038e4103be396c0eb8e4300020014724800f00123934010806f06ee0dfc03a8e5300f2391c040800d1c95020603580e5058202f433786c3247d01e603592490192031c0088dc5004201dc728845b07f210fc72c853b07bd01d603580071c82077c72d81d71c8654e42c8865a80df01ac02d800b0eb643040038e4103ae390c00080051c92003c0048e4d019a008c19c8e4b00da391c153906080db0874853405b80020014724800f000e390403580e50022371402d908b000600e48488e4706ce01b2007c021011602247258e43001b08a40594005802237140038e4102f6074c00080071c8201ac0668023001a00140eb81df1c86396c005875b210e440c3a1836707e641ac1f0400b80d6001c72081d11c8a49240ef8e5b01ca00446e2947700f23944a8e8e5322c23962002c00b1c9a074c0038e4100d6039406780111b8a016c40490ad2116441c3ad90bd000a14ec03c826f087218c44bb400d800e390403580e50022371404580890172392c721927b20f5002e0038e4100d603940088dc5020e39140e88a628013001c720806b020e39140e8810b1cae039406780111b8a016c404908b0eb6000c01d8079212a394422c853b22d2394a000c0071c8201ac07280cf0022371402d8e4f03ba0004726810b020e395c7228177001239241b9904f001a391a004c0071c8200446e2806b000239340838e4502ee002c72780e520be391c01c800f114201cc0048fec801f00446e2905f1c8e00e40358111000e39040838e4502ee042c72b81dd01ca016c14690d3296e08ac725864d2a521d7c1de4001801600446e28001053a0a5c0408e4704423922000c06b01ca00446e2805b000e390472781dd000242b485e909710121e843ad800b019e004c72880751c920dcc6ed901d075e0214078863100de003c0b188e91ca614ec8a74075801600446e280750072391c036c22100d603340364075800e390472781dd0022371402d806b01ca000485140138022371401d80748003002c72780071c8201ac06480111b8a0084045808d000200247258e550026391c11194931ca2020403a875b0f0205ec8dd408586e609b2040c06b019a00446e2828d052e0a14724407580d603940088dc50042008c07680732492086a009ce4f002237140038e4102f600446e28009000e39040ee806b01ca0dac07a400b800e390472781dd00d6039406480111b8a00841b3800b1c92004c045808d0012392c72a822900ea3944a498e470102395c924810b1c8a39340bb80f4810300840458e4b0452023472a806b0192524c72380891c8600241b380071c82033c00884d5010a39340868e5901021d6c3c088e90a7645a4729903b1cb617ac1dd408180d6033ca92808081eb056c83c94c6810b001c720806b0022371408381111c8a09fc0bb829f116d01d6009800900020d9c0038e4103ba01ac07280111b8a0214726810b020e395c722845b02ee4a1c03a408580260224721800906ce001c72081dd00d600446e28021004603d49248e4502ee056c86d878903521fbc04240f586ce001c72080111b8a03d43c0817b02b503d60088dc50eb60a84076401386ce001c72081dd00d603940088dc500b6202485687a1212e004c078c0071c82077403580e50022371402d80210046395c924810b1c8a393482d91cb1c8654bc7624013800e39040ee80111b8a0d9c009874f1c990206a478e5280ef08848bf401380d603940088dc500b6001c72081dd215a425c1b380210046041c0888e450e4209fc0bb905b07ba390c1a5952d129d00360068809215a42443ad90bd0006003ca3b807504ea)) (q (ReplayFast.packedGroup 6 0x159c2738689079e0f2c1e3814f067a125c33185930c52161c1cf8a91082a163a2c9c1052695125e1e586631fbd0cf662f82d5055e053c2b384e70d120f3c1e58ec31882294c64e8415290a041441482350fb20a8a0a7c56709ce122428a83cf07960f1c16a8413204e53040a78401244e0cf434d86630b1e317c15784971d8616462958ef30545125e2b383cb079e163c62f8ec318822a7c2958001104a125c14f8e3a8b1f3f7c1cf8a1515424d5ca4245878a2a1734983871b0e8a4e542c1c1ed16d515e62af92c28acf139c1e5868f2802198c5ac4565a85e16e4a4885f48abf154c8de922e8ab3323c2a0cb6116a514fe5688c9081b7240406d44e78796139a29ed42f0b724e2a274c5150b9a4c1c38d91f3237a15cc96186a9273d139e3498c8f16a61a4c5b044e5824e069226cc70b0e0a2f3a267c7110e2e2f9225fd1f318f5042669d8d72800f042400343038e1a0c0a239c4732a210b8e34582e281cf177c07341d586fa075225cc1e520cd12ce39a8d5c894f1434a77449181fe129a235c02b24b5119e39189a288a7363ca0644458dfe47f2221c34f283d110634393da887f1a4c78f443d8e56415a21dc903128110de3828b3e88131c8c6a743ff8d0e3f5a1fcc34d26e50fde1ff84090a6d0fd665d8cc90b52330a1f0c05320890f7e0a3814b00aa48b20ebc1d729a90f760288401094a10ba1e0c59320090ef6377931280ef38dc03b8fba8777271c0ff8a4e8763106c90f43af8df621f469e88530db64b021d6c855111e4de431043aba72234f21d4c8071f890e9e21b8265256d070e2cd81c309590e9620c903687031c1c34a8d3c86f734f439386e1259902ce0f480b286ef0a0411943758dfe48221b7c27b04fe1aea1b5c189179903c637f80f0800f131c00342c1858214ca1aec6fd0bfa1a4c80492c08673014488443378a2203249f243338bfa18da191c0a308d901de03b8fc086433c8427d85f0863f0d8c0a5431d826e06ca186cb59175a0e54650430b8e3e15ba183c68714310c0e300863886031c741c394ff07150bf637e86ff19690ba634b884a85cf11dc9a4851d0292015402692ba85cb17f49b688ad26590b6e341830f0d7d0b2643686c48117022c86242c580aa3822161c50f119a24342ba85b9285e46c4a77811b249610045c5856b0bee450c8de931b06961b9491542c18be24ccc2f942bf8ade04642b442a3867e0d7207bc38907160c4407b429386220a2a144c465107219d2142c34327a509d62e68515240509ce00886f3241d09be8a0868284db154ca5f426b826204d4521426981921854819801d028d099e2878477269214da12ec6871e1908ae45482238fbe20d437483b2822f132c08b406980d2508210fcee31db63acc6f28ed1222a3b5210dc19f034a07bc2ca42179c6a123471942159cbe3c3a107c01d005a0522103c0cd18ad081602a916e840701448b741eba1624b120efc72f1095077638c874483b744443a241d583e20c441f641d387aa310a0c3c0f3075a1eea046c08d030d074615e8038839b21f4370861c8397047c9bf41bf88724d7482641b98cee1f8c1d841a9a5ea44c20d3d2012095064e08d81a0831f468c227418d8a3a146c7f141778d2e1a4c58d41638b4a4a0c2c541619a7635fa0afc5bf03210576018815b861e0b2a0abc61300210556016801b04bd054e34f917282471bcc12d84290c5d0446212853681eb1b7436c920881db0f141f940e781ce1c1463e40e781da03d435080e7022231c2090c2f3078e1b5425641178802121a088cc770d661ad4385868502222e8c8c386510b861b7436c86fb07d624b44958c55137e045c8f880f1148d045e62a892b125a135427586c5188a2c1a088c70918c5043e26e92a281eb1c1c63a40f182664822076c7070d5231d2073c2311ab50326017801f028d030e0618a6102622dca061c133026a28a2060cb39164a137c58540bf8c9e48aa05ec0bd1d6205fc6f740bd82ea05ec6f140b98b42355205bcd5b1a7235c205ac0b51dfa05ec70240b5830205e46f940b3841e176a042c6ef0dee0e22040cb910742365203cc0dd050d01de71b845b1c7101d630586050cc901c66cf8da1037101be033807680db1d9c3ad87c51106039c26e832080d737c4792405f8a1a53c202dc697276d00ee34b809905c900e63428b84804715fc29a4021858a1a0a009c0330c260b24008c4770d05003e254800d895e002e07f80aa80131bd43768386800f0c549344005934a27341ea89b080071adc35f84cd0d0500060028367001239240038e41000201ac001905f1c8e1e8c72582ab296d000e0088003001601aa002c011000601ac002800b80be0432002c0091c9200040038e4100d6001472587a3024500160058e4f0012392400280071c8200446e280031c8a05dc03580e5004208a40598e43212600d401c8e4705460b9c12e400b80d6042c72b80091c9200140038e41002237140018e4502ee000406180bf01ca0c7c039875b04d63722004c005000e39040088dc5000639140bb8001017e01ac07280cd0192008401182f9162e0c0417e8e4d1cae393c725836d213e41cc0048e43078249bc92f81a91c8e08141e795050bc20b3c3188e5b07e61a6c8b34009800e39041b6800105fa392c03582f91c9a00140088dc5000639140bb80e5212600ec01c8e5125f2) (q (ReplayFast.packedGroup 6 0x52234c3c703fa12f416283cf0be60f5c06f81e503ce0b541e58017094603a47fe94a10ae21cd423444c99ffa52842b887351e7611a60028723071e4f2c23440e98be60f5c0f2814b01d23bdc0ba8ec081d317cc1eb81e50ae2079c2f8814b0a7613240c480e9169d132627e8ee309922fba27ec13102662d0a264cef11d66161477686d51fe6408423a80ad1db2464c17f86310cb2551c76a44bd83fa005c1e783c7097a17c42f983d703f207940f385d1139a0ed484044bd897a128c0fe8017079e0f2c1e385c50b86068c26485f909fa15ac4e6813118fa0624760814b0a1a14cc2538775028e0464a64456b89fa07f426483c7002e0f3c2e281a30b86128c794818918f913f61e385c317f5132600b83c70b860f3c2e284bd094607f41e5820d020213245fd44b5896a1dca264c5c50b8607e40d18c7d139a062409890811bee3b04253901f02f63bda25ec3cb097a170c5ae44bd83fa0f3c1e585f307ae079c2e88b5c89470f3c1e585da87af3c8410685f2876b14347f8853283fb15d400b83cf07960f1c16a81fd0bb615d41da83d7270a04dc4fb83a10e36170c3a289bf13620f4c471833f0312525440f43b58aea2d3c5ae8b4b16b62d044ce872d0a0a1c6c2e187450312243c07883d3103e209c41987dd111e16341da904d0ce22d54249c6a916ad0f5e2ba8c7b18be3b0c65282af11c61c6c2e187450312207c1e9889683fb0f2c1e785db078e0b540748b4f16962d6c4ce9357121d03a62ed872926a203a463d8c5f1d860abc49d89cb03121414487903d2412207c41481fb03fa20cc3ee879f0fb216342c5948723ce0a8c25e83d709263d6a074c5db0e524d4438283a1137e230c4dd89b10312141409b85272412207c4148fcf10661f743cf87d90b1a162c2d694872096479c15185af07ae124c01f80e90ee50b161e78f21269e17ca00bc3cf078e005ca1791bd0b7214541e5839328021c8c90b92c3072209fc25140bf8aea14f44864017802e1c8ca354017802e0f1c1e78127079627da00bc515017e165c1e7801707960b14394859f190a294c5ad87011096211482989ca872b04ac97840bf802e13249cb83cf078e049c5fd84c90df60f1c1e780bf0b9e2dac8de8183024e005c1e5872f11021f745ae948707a60e541c48bb089930f3c1e38127194a0f1c1e780bf0b9e2dac8de8183002e0f2c16a82af0e522d6c38088810fba21d4a438baf07a60e2204ec0e9013902fe28a946b079e0f1c8de85950ae6101c26491bd017e4044251c58307090b1600b9396829f458c43a41278b9a4c1c38d87450ace0b1206dce7f108a1bfc20a84db240e179c0d892b8814f2dac81a819e81034f1439e4017879650041e5814f217215ac2dc83cf04220f2c00b814b078e51ac2b385b701b6173c391851528b211cc251865f07f217542c380a7024e15bc0408431267a00cc25792e72049020632f83cf07960f1c00d94c1254a0202093c65f079e0f2c1e391bd01033764330812726760202053d46b094614541fc865f079e0f1c239856b0b720f2c2b385b701b6172c00b94590146029c33084fd08624cf4a2080330952227ca2a44a3879e0f1c239856b0b720f2ca3585b70b96005c3918515089a15bc8de91310422052c98f84a31bb2176e2ed8a2489470114251922700ed176e4b483a114a5175628a860b241e2dac96445b7802e15ac2dc85808b6b18bc082840e8ad751ac28a83cf078e48bc8de8595242e15ac05f83848b1f196c1c745878d1a1a14645456ba8d60f3c1e3922f237a159c391938703da0c445b5838a8acf14542e693070b0e165426691bd21ce485a2a7c137137513a63318c8e89cf139c51c813512cd139e09b81311365125e28a84970b290f8628a85cd260e1c6c8de856c8723196c1c54127824e280c3438a0c802f0e4400b84e887771d14162c1ed03b5049e34686851401005e1e58393079e0f1c28a83cb0e4650042a7855f002e16542cd94c10b9a173c093940709ce0366321838a802f0f1c1e783cb08e6123c2b3854f0abe15d4391851528b211dc2c786f50b0e005c1a780d9022200ca00bc3c7079e1454391855f08ee163c37a8587091e11cca2c82c5002e0eec2b5803307c2029c2588593070a0adca0d832b09f9164e155933f05e5163e37c838b0c864eb22b5c723023a501c1c586432065153e28a92230a9e0f7c0d4811d113d159e391851507f20d3482a844d0716157c2a74555a97a53022a7d2230a2a1c8c2b7811907bd0e461c8842309d30f2c0a790b8872314541e783cb245a14dc27486ed0aa20e42274c3c7079e145429b922d0abe096430192c30b9a173c2744259879e0f2c12c94d289d30f1c37a860328d6139e1c5838927e603da1ddd32b008a12c2186c3bb1905053e1e383cb079e139c0a7848909d21454a2c830d0a6e4d9c214862707260364a20430d878e0f2c1e784e7029e122428a945903520c342af8531002e03242a783930a2a485c9d8860504b251022a7c51528b2153c9cf855529ce0f84082439184b2539c0a3430d8a2a0f1c1e781a90796139c0a7848909d21a3ca2c85330a7a10a43138421092e036ca20830d0cc60e4224bc515245e46f42b5433d86260a2a0a7c68f029e31740a7868f1942053c2b384e70d1e1a241e783c7153a094464d86050b0e18bc2098a51290a209c9aa8ca2829f) (ReplayFast.packedGroup 6 0x1a340ef41638dfa27f208ac3cb013a2d6a083c09d07962d6c00a809d079e005c083871f07960b541578c7b067e062408a8ec318be073c1d983d302c647ec9d341638b3e4fe43a28ca4823b14143979208822b027416a82af020e005c63d8189002a321438f811d194a06d40b18c9d0d323284346868f191e313c08a8dc6836b0b54157872f0e024f7c440411d813a0b54157872f002a3214380811d0d42328462084e12545058e3438685191e1974650411d8d42328435486851939041e04e83cf14a503ce17682f10c5e489c341409d879e0f2c2ed8017020e058c1d0809d031226fa04ec107002e0e844df810701e6058c0da83a1073e1bec16a811d03b2027444381dc813b0cfc3cc87d10fbe077c82581b705460ecc8f0803f043a0bfc12287bd0f521a243b5809c83b30cfc39786fb02e607641518237048207ec44387990fbe077c82581b707664784343809d05fe1db20fdc3a103bb41344e241d98e5e1bec3ec88910e664af4826868d0d0e326464a869b19250476079810702c607640da83cb05aa07ec08e872f02e60e7c37d89f703ba0f4ca4387e10fca1f9c3e9888910061e7441d873305461c9c82581b70c36090436e809d0b161dac2f0875f25d211820eec72f0df607742cf86a927021a1c1b586dd1a7907ee0fd929b020d07ee083865f16c1076608380152725073e3f0882311c506d61e5931e82c70f1c08383a1136104563018258820f041c1e5801501e6005c1e3816307262d045a88b4f0e4607fc0c4904b0f361e5c3cf88890fba213482992250229058e1e5899c822b167c5ae874507a63e3c393410787960f3c51240f3879e0f2c0798a25020e05f41e580f31339041e07983cb002e2d3c00a8b51022a06240838b4b0a0a058c5ae86fb168e06d48268b55039e1a845ac41cf8e5e0f2c27092470d0a124a0dac887111e1e6441a8849036a476ca0485e7012e118c9f18b488317079c2e8410787960e4c1e383cb079e005c00a812d01e6041c2868537031610740e7872309ca068c9ba80df03de4fec0f6858f0899073e28685371176104c0ec8b57039e2d4a0ecc50d022214dc20e8903267a075c03092ca83af4cf401986132595073e37d89fc831704b41e38017079e0f2c00a811501e6041c3978b53263e42e40b9c693075d04c600c94d6820f084445d850d0a6e4d9c6e384290726062ca8788dc81e7041c0968017079e0f2c1e380f302e6143429b93670852073c494818b146204c44d241cf91be04c4463418b8a1a4cf4965924123ea01840d180df03de061622693fa82e705cc1e780f3022a0cfc39786fb002e04dc5238505073e285432f8251149a1c1c8268887104221e496b85fb207103ce00b83cf01e6148409b88e1148e141409b835b147e232c20c8825104e0eb2079c3cf02e603cc4e18131149503ce1e783cb030a03cc0c3c35b294d06161e78015002e06140c381311492291c08e8a54830f005400b89c1137e04744e64185879e04b437d850d0a6e104c4fe869b138e04c45274173879e04be13589ba823b169482c4115878e0f3c1e58a37168204c44d8410786ce51aa079ca5116b204c44e440e9a7062d3a061c1e703b502362e28eaa8113130c1f840859cfa23aa030c6f50de60594095405d9f5239c2021c08506220ef2020c0d3267a010201bca37006e2952020c72320e23af201bc3d51461005600a890d079e0f2c2538147023a04640fe84bd0e6a005c0208043006e143448e8641061500de2f885c1121a129c0a381192322175c01b40439fd60ed2020c90d094e051c08e91910a1a17e4020864b1fdd010648684a7028e046401bd44d1c3d005625e8735094607f400b83cf07960f1c16a814b002a17142e081a300ba01942b180411d823ba40448061006e17e46ec8ed1015a0bb417882ef0922073c7768ed91da63b6c77384bb07fa0bdc10e804301e60614685403780c20f1c1e781a31d82019416a82070bda083480191d907e63bbc07281071bca3a1c00084b71db600dc0ec82fb022a1dcc0b98eec80830f1c1e781a30796061c06181891e7e01040fc818a808301841e383cb079e061c0618189117a068c0a585f91bb202b417682f105de03fc07182f51e523d0479b8f351e5e03cc020821d01d207ec097808c81d3153c4ce40c38186277c09b89a080bb0f1c00a85c5097a1cd402e806d862a0fca02ec3c7002e0f3c00a85c5034617041e5814b097a1cd425181fd0a760b5407485f903f20834072810101f6041c743818b1d823acc76d8eef1bca000402e82fb006e3b541b98297126e1e04036418b830e062c098854e83172d3c4ce903d1695061e27e84e7133501767608eb31db63bbc6f2800103b2017417d8037022a3bb40b98773110612dc3b58ee9212e156c203818a82e7122424a89531dcd045624684b481d30f1c00b83cf03460f2c0a58feb1bb2023c05682ed05e20bbc24880ff01d2038c1898115030e3ca477b8f3b1e6a3cbc79b8f3102e60a3c8cc4187811206ac0898efb1eae3d8c7a38f4f1eba3d2402e83fb00820dcc1478752822b3b447608ee31da63b6476d8ed5051e061a074c14b00c6019c459821e802b0f2c1e7814b097a128c0fe80170a760f1c16a82c50be217cc1eb80df03ca079c07484c9011211a47858e8700ba04540eb80ad05da0bc424890151f6a3e547bd8faf043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61e61f8c390d1a082417e819d076617340c393ed1961061e2e6868d033a529c69e82350dba1c2c3849209176a04b40c3921116c50ece10482fd17ce30e461885af0dba1c0c36f870b0e121d141e985b70d1a067444094a724121f7411a812d030e0ecc9088183260e2d8a2dbc74503b62ed40f693068b5f1a342d3c19d1a79163e11a84c3825a4842191c0651d4e13c42e4869b064647b2104c20918610eae44384c28413163c10482fd033a30e46208add0d2a21f444484c2841308245f383ab07960f3c61a8015168e30dc51f8c33026e062441b84631f8d130e350904d187508265f3858f07560bf42d3869b0b5e30e41e88c350b82067403285051d4e13c462584130952414423184c30b3e17d410491ec8b5f1a6c0ce83cd0b6e17042d78cc701ce34f22e5c4f111e217e423680fb221207f400f90048b831a543438af68b5f0f340ce85c1031216ba2e0c19d14ba2874a398887209a1a8452d45b7998a2bd452c8189033a16bc345869b199d16be2828881189620cc209858d08c653922d3c3ab0b1e13c45f383cb18720f3c34d8c3d0d0e30d428285a7147e062409b88e3103e20a4419879f0b16412c2cf91ea8b4f06745b48e7f110e41343508b648b1f30c461a8c4117ce0bf42d38c390a0a067461f8c3d0d1a17fc43e858f173616bc5a3833f1062218456e8709002a30ca2d7c68d0b6d169e61a8c390b4e1a3461f45a785fa30e45f385a70b5e17043548cd68b830bf461f85b7033a14149048187168d16de0ce83430a0a4824a53812d046a0d922d7cc41033a4a422d6ca91074626da2d3c19d0b4e212c44385ad18821c2c39345ad8d522eda2d3c505033a17f42d383410e2a21da2d3c19d07722ee21d5c3ab185d163e1a0870b10c10eae2c78cc51966331c3498ca7033a0eaa2d1c4650729163e6188c3908361a4c55e4587813206da2c2c41d00271094009419b80ca483c0cd884709ea054a1bcc42906f214da2c1c0b12562013c082456f8022182c8b3456d88ee0044a6785988ad732e49e18cd08ac70194075949b006513f62de86f30cf616520cec4fd078a4c7a009c065085e483c0ce80128ab71be42a7c0652281142e03285bd1cca001a284c06504924e34308811289fb1cbc5f344e782b2369a26cc5bd0be513262e6856c89871cb47f044bd883a14ca1d6c727249e0eb225dc11902d512de9b1816a842f085c6e844b5828e14d2251c4571f11087610e8eff1e01126e36c86e32529124e2818374891b1414078448988ae3d7a234c6f70a6d0ec634983b088a71a4c2fe93c0886b17f475b440d887238e40bd8f1487fb3e0c78343fb852a382a033c1791bf9019649e83fb00ca24f4597892880cb24f4033806507fa1c741c2894307a621aa1fec93d07f724441cd88c487e31a14362429d853a38721dfc6fd26dd0c3e341830f29a10ed61da8bfd09be2ffa1dac4db09c230021d7c72d20150eb634792aa873b0fac2e84395a58a0df621a93ee86e70dcc0d781ad1d9d0dce00081ab1d0908f65bc823d16fd0dc65a38a91073e3102152c2a5009103b606880ec86671bf437f8d22863b1c2426c43159f9614da188d3cb289d0c2e3848e7a82271be4075c51d0a3600ca01ec0eb007a044a17fc40d24850bee3798394842b397c10a8e61092a3c5a03ec11900fa05aa0f4c5f903d217c217bc52f1ffd001e3a285f3000e17c217ac68f082e126a178c65f0c0a4df2177cca105b327241d08b5885ab1ca43978c2c858b15fc47c42af84ee0ada149c17b02ea3782147cead02fe37a2144cf9920da0e1a135c093264509660f683bf16d509166558ce5083233ea120cf6f1d120b647ba423d970e16ac5bd423796da35da111c5a50b42330210fc37123e508761b68f6a80bb01747fe406380c6011ca7e413986fa0a4a089c113035e04e206bcb6b09ca035c23994108403106c24e92da83fb12b497184a883f707ec6808697165507ee34a86931615073e9098b2b0d16361a0d9c50703120a2208ad02910021172083c5fd2581027638e85bd0e89025ea7886f32419022e21c8713109e210419940178c2608ca00ac09d002a321400b809d18f602740e78ca10116198c04e93ff0229022e04e81cf1942022c62f850d079e294c16a82af031224ec49f8015022a323c04b81070a6e04b410889cb03fe0e740d98a9f0f361e5c3cf832b0fa61f7442682a3290e47842f285e70c360bfc2d394971e99041e04e8c8f020e025c3438c9d039e32841e78a5305aa0abc0c481150826325c2fe869b03f6329411e93df109e18820fdcc970bfa0cfc49d893f0e5a1c0434d8ca50e1a169422993df115222ac42787df10f2088c42e862110ea142c284863904821d4a04bc09d039e32841e7808b14a60b54157818918be1cb4083809d192e17f4286811505aa0abc19f8701113221fc43e89f10f3a215443182b90c3a08d411e8413153e14dc195812d05e6025c0db41cf813a0b5415783cf14a6045438081cf191e1a3462084e1271e272a0e7c09d020e022c62f872d022a1c0462084e125461b0c342868f193a313c302937b2419022e08a809d079e0f2c16a808b055e0624529408b8a0a148438082af14a624ec76181cf11c60474a4391e1103e20a417f88330f3e1f642c591db063a0a8c2d185a70ce2080410e808a83bb07fc81e41d98e5a1cbc5a241b58dfa) (ReplayFast.packedGroup 6 0x1dc640b83430e3209fc1c383eb071620d42e187710a9a18fa41ac81704fe0d0c38c838707ca20d41e68205824e0d0c38c827f070e0f942c0815f25021acc1028d6d121508161a1838b02ca17cc90882050292013497d8b9309f2453403b483584fe0d0c9408719071605941c383e910520064063833500fe0adc11a94a7126120a62f98828902f0f1440b430d84221cac1868db090631bdc9f28834902f205c3eb88308777143c2de83bb295d20c63e2881a902f0f1441887d702be0f3440b47fb88921fea40bc6fb0f8a21f469e88530e16205c5cf92c7175520c61e2815f0fae1f144188b7d175520c63e286510df6212c69e886f0e1620c45d34835868e1d8c088863490631b1421e84e1159520a6286891d26860d943068762903b0e6c4e340f18df6212c44392bd1a7a1b7438589af179203c451a481b93d634f240cc5bd28c2030e0618744902f1c2c36e8bc1135203c45194815873627620ddc1bb0bed202e28885d4901305b4a5685130a69201e017848090031cac2494137826e48d23dbc7290f6d1ffe8f49186846f34dc11b45d19d6a399c6e78f1a87cf0f9c2e847f18e0e1fc23fec27914bd111620d84448ff71bdc1a485688ff30e6c51847f7a59e269a183c3071702322a3fad00924a51fce397872b18411fc6384870b17951f8604c87e08fdf0e6c4e2476b8b3e1daa3f6c7ed15e61a2457b47ed8d161a5c65647eb8fd62eb212cc5bd04b11fae1cd89c88fd34fac2fa425984b21d123f3c421068e1d8a160c5c505811f962cf821e8fc7170401147e1826600023efc72f0e5630923eec7dd19b21a2c57c47dd8d0a1a4457b45258dc614921dbc341076d1f6e07581990b351f661cd89c28fa7105467f47d184420a1a3e6c72f0e562b5a3e5d3f702911f2609283888f8b1cbc3958bf48f7f14643cf47bd8b8214ca125c51304ae092c019414d823e05323ddc6070c121d8a3d0c6ed0dea1bcc07b811902d603740f887a08f6f1cac55c47b5842e17d23d9d38516951eb606f84d316cd0236286857501191ea603589e50f511eae099899e8f533a9471f8f19125e3d0a3d2cea51e8606b47b347a382ca03da3d0c609050e00223cfc72328a51e6e2ea860705091e5e5c18c8080bb181c02e44ed89ea13b40714795a0664fda18ac71d07d60c523c9d45113891e4681994068f1f1de40fe478d8062007c12f478ba8720e123afc72f0ebd1e262868572846f08dc6ac4787a5ee132c3c14785a43a530c97b47838a1e4d223c0c5c10df108f64f283a104791de606593d48eef143c37c47738312249a2ccc51b0a3a1204a48859888d7007c2354763828a1d8a104c34b263a082416642038952080c25646558de619542b94771879a0f5a3b6c4a70ed91dbea7685348edb10bc8c8476b88c647ca3b4c11b03491d9e34a92a68ecb1cbca394763827e00ca3b0c50301e11d7e3958c188887110ca14475b8a2e1a023a9c11b02911d462e084bc8e9f07fc48b422b87aa219c2d2818904551d3634a8ac485831434160474b8aea4642160c90d0aea0b023a4c3f50b4a16ac65e414f8312053a3a3c68d272d1d0e35586ad01c5074e5cd81d317cd0ede15e83b68e7b08bc1684071813201c238bc2bd1e651ba60c485070dd10ede232850703120edc2c646eb8afe488a1d5c67706c9057e620931f02be067461c83cb15ba51cc1d546e990723caa0afd31f136e30fc61c868d124a057c0ce8c41294e34f41cd82350e1219945cd921118660d0c0a2813f0dcb143434045c9a422094c12485798b8214d224ac7190d461be2245d437188104ae095811100650ca62e68578864b0c9419480e2842f033c06f820c842b08540bd82171baa122c24a8dd2862b17243a240fd83e215ca057c0fd015d057e0af931e80cb019418a426b80ca09aa089c065022503ae03280ea85f7019417d400780ca001a188c0650621075e03281d68083019402046df80ca2052137c06504dd0636032818c839701940e546cf80ca47c2351c06525e11a0603293e682a701940a9467d80ca426a33bc06522fd19ce03294928ce3019475e465b80ca508a32cc06523e9195e03291ec8ca70194748464d80ca50aa142c0650509190603294048c6f01948f7463580ca5042275c06509d518ce032933c8be701949c6446b80ca11aa2f8c06523b1082e032820a8bcb01948ef45e180ca1eb22eac0651fc5038e03280e28067019401945c180ca3f2a17ec3e5230d0826a1c8388832316f4901415f878a057a0c3c5bd295e3c442cc415f8412061c0af85f1030e1a6c61c8c41187a1a1c2ea415f84120bf40c383cf02be1a6c61c81910b8231020c8c5150e3617348df81910d4248ac2f945c18b821756619819d27d9057e2de815f0afa23c217ec2fd186116de38e850a85fb082417e85b71872178409385d50bc9184e34a8bd68be3173435085788bab1a4c3438cac8af31c6c2bc83e08b6f08242f085f118720f3c1e685b70a2a1c6c30945b785fa16dc2ea46138b9a46fc0c8939f0be74ea40ed45f18bc2061c10482fd18720f3c0af8cfd0bc917b6032871d0e8a0fac8f7415f80ca39942de851502be47ba2f2c19d10fa208c61793a11865178634d81868bab2b7434a819d10fa312c90388530a06148c11f8b628b6f106c61741b9868217fc15e81b88b5f46b42cc4187830e31021d9c2bd2689)) (q (ReplayFast.packedGroup 6 0x3b2a3e3c60b123909066e5824108b611647d18f970f8e3df2120cdcb1c4e38843e382409187230c59a49598c061e82167c2cf0465137e66f8caf09be332a385c24f0c5a1c2a4a7c0cf03f9252e304862e85eb26444ca82f51315250e71684551c5d0ebe4fa83af140924f632482b69273527c4528a06926f11647504931926227e426e89d6926b1a7423f49339826365c6c38a79184e24cc6b540679bfe019c0bc911f1bd9240606987d0852b0fd414a89011c4a389c22a8e2292671bf40a7493189b613844ed492f820a194c3bf468199f2343c69992d91af50a763408bbc852f0a7463c8e13052e3dda14ecf7f053a3db2496c0550f9524ae3a08724925301542184925924a0a5414c8e28924b38741508f7e86d324941b683691e1524967818f848a8734c420a8d0c89470ccc2458925113235446988d790a86365a1fac4a307e9249e3f88d3c924b24cc69e49239a622bac9d99206922f00bc00f8148922314ac69742e993120ba44e7444b889601da461cb1511862caa481c2a1053e0a647b447499c1e384422a8e0c87eb240c70d411d8dfe0472111c74907ea088c666437d86fa3a02481ce1708aa3862480c2990947128c22d84591f0d128e2518f8a91f7114403b48f39c46115471244cf82f6133c6f5406780ce37aa267c45b08ae3c4a164c17f02f63aba05cc9ed1426133c16440b7817202da474c6f50821238668a8159178d2376a5594bf0e89236e5528465155d1b4e15e86d2918b301c15e8b0e9187106424e92c6917b29944f18d1d03fe36bc95a48bb857a2c5205bcd3f1afa16ac05b40b99a7202e405b48b78dfa0972459d23b082122c637f887f10aa106430e86e7189522b62fe82008bdb170c2f648a78cb218cc9654323a9ca121c802821716ed03fe07f918e849b13c419185f481ff242421193671726013c032824d0156033c07f8487205511b647884f129ca07a485442c3a41613c423681e9227d06ee486874b236250bc2dc82c3171606ea450c315113e16f42d784cd0902061c017819e913f0f9404e489d8b3e4162236c4f108da23c244dca4b031231ca44bc7070e12319a0dfc709037d225607a8d3c912708d43104889a09202ac27985f888d311a41b241cd910e222442881cc8993145438d84c89123482c824840291170d241a3862f083e109c019470b84b601921ccc399134a0e6438583a315190e6638583989107180c48e48798b0215a243acce309be346a3f7c4210c6904be9b0812e8b0f292c5738587188d0e661cc94428e171c2c5d5870b0fde47fc034872b15862ea41dcc68b0771207656388e315911c2e385881c909b349c6738107196d1e563ca81488e1721d4385884d0e5634f4345868515d91fbe00a87ee909b198c42648778ffe131c10b94708743261c1d08aba909b47fc1e5872b0e160c1c69e41e582de52fc0f285f48fdf21343f88727110e1bec3f7887515862eac395868b109521d61e591fe8fdf122c3f8839b0fde271c4de81bf8c0206fa436c7f912d11eee90689090f76463a433d34718fd134626890e680bb180c02e46558dda1952191c5bd0645133e38484ce85831a14a4c42598de20962046c08d05810536297814c90cb1a346ee440389e212c217bc40305ed0cce37d833290c714449f2436b8e5e0daa369c72b2165073637e81cc834f1cbc0d34467805e119a07ac6d301e903be26880ee835314540d448618e262902426c06923fd211651881ff174920fe0268b929077316c91a8c6890731c143858be30d1a2f522c9c04d008e164c15b47878f06120406f81510f0d01a61e5806884b31bdc12c94ae906f015421948298832105c4e9418ba30e44440c594c528e11e1606f8784861b1c6418640698cbe01a23efc6f9214a14bca3247818dee144c28885f306c91dc629f86950ac11a0620c8bba8463143448684a7027e1a02102d3fd18c101a6330878106861c8413f8387071607c403487d7040a05ac22183c5023217ec3ef9211046a1bec69e887f0e12215430f8d44840b1e043b8878106861c8413f838700d21f5c1f287df040a08c469e42058f0220a41e683430e4209fc1c383e5040920a63c083430e4209fc1c3838b03e201a43eb94fb0c1e20a40b583c5004e006c08c87df00ca484420982351a7a402c3848d4490531c841a1827f071653ec30681650ee224e4414478180d21faa186c6a30f0103b606980ec86173374669830b198101a6034830d0fae4e5c41b4771878a0d0c390827f070e0e2c0f890e128360fcc3b880d3106920de1e283430e4209fc1c3838b03e24384a0d83f301a61dc411a8835096e17ec6488c6f29ea187a41ac3430e4209fc1c58165250217ca3b8d211114e0ada034c069061a0f143eb831d185234f215fcbb107362732034c77109160c343eb86fb00d20f1441a40698e3e41042ba850d121a129c299813f057e0b0c59383c500d2031c068928b041a01fc03588d7116a22fc460814f119d01a60348680906b30a49cb8d3d0dba1c2c4998bc9249a2f523b8c30d09161f5c3b84817a042045c2b94771878a4e5c37d8c291a7a1c2c5cc89af17a213849c783cd14690c3638c88170ee20c341a1827f070e0f941c587d7060250e408c8125242252bc11a8c1310690c363b8881704fe1f5c1a1871907160c042bf83cd02320c349088235106b34f4a53870918c9) (q (ReplayFast.packedGroup 6 0x4b433281050b06104c53e84210a6204fc002918d13ce221444787a51f9e21242b8859f20a64db464347a5842250c48c287a525ee248257bc65f0f8e20e257ac1751e092bce50789dd140a10fc4f14ae1a346403c9ec42939a6234d4695916b16290a3e149828e95b74cac3f445638b72158a1cdc39b17392b667c88f7905ba3a5a4f5c6bf13d52b3e1b48e8b159d27ae56189eb06260ada49cd32b0bf1146e69984931aa511f618e8938832f065c28d847d0b352b5e34a899895ab058c6c848bb9a6222ec6054ad1883234c2474c6f711d12b2e12a810494c730746c68bd31656298c691452390fe481c62588550a4511d6308815d82ba11d2564c2db01c226ca35fc0cd019e1afa563c2d52016323a562c611282d2b0e1848334953b0acc4a14a918a7e3bac3b8820508322f64a4f48c58dfa23121eac3d518dd2a36159807687ab2e841ea8bec94ef1ca4846417791c648d40bb8cee93af29dc349869515fd184e3098ca90d2e2bd2122c62513ae496420d8244951711f42084a7d9dd608145ec8ea90e4d026e7158e9724f2026a0a7cc171b0e362c342814e94f315dc2e981091f7120e629f8eeb040a10642958825104e215444787270db620e430e4a678856122c27c8a79093312645338d2294f3136c7d647118e2234d253bcb0f0d2e338a538c6950d262b7a530c3991dd62982536caef0132313a426c6fd10fa4f5c8058853166e2132462c6ff1b66231468f48758dfe21d46dc4a61983a2f4c6c3834114c128f691b92531b212576394872f1b4628f4601809915b5150e21584f919f23eb47c985430932299c46247d39b7a13e42158faf1f6e296c3e984e112b929ae0ad868294d3529c5f1928c94cf105420c8d008933105c20c8cea85c33dec74d8faf05c2126430d8b0494c74ab46c34a61983a4a7c595491992322c5252fc1050ca60c3a52ec6fb130a212c4438a5b0e4e4e5c07a8d2494b705cc458939719d9296608485d31b7e3cf47728e9d035e299c53e901314d5084e43189f9298211e499340858426021252acd531a661d8453d4a519aae34d43b08a7c8e231c444a44a37842228da525c72928e5292645289ca948f1fe4521c1ff190921161b488451ead28fe01b85610a7e3bac1028695026628ca51cce6d0ff128de37e88671b55139e10887290e5e2b3463784e7173128d61088729159a36b2452c8a5139928ce24d8894943b037406589ea93b71bcca8a85c093a7153c34c940292430e6c4ed40879ef63a6c7c28fa12532021a05ac3ef119a02d222ac4551439246e60b881b1dd500ee5618bb114622e74394803a923334c494f8c0a842b0854627491387320fbc3748eeb11af3c2c0bd8e3091a33edc71884591f650ebe1cc86e885930fbc45f8eeb075e02f614980bd059237a245fcc17103522ce45f85f5279a22ca45fd4dd13a508ae2ee85f4816b4a2c06a80d10422176411589bf016a244c48d8919124108ae45f88d111ae230445a822b119d23e647c87828ff71bc43fd4a2987de08447758a259c6206047ab4a21932e26d44d68a0f1b76406a50fc399136a26b41a08399000a265c4da8a05141e1bf494f44558ff2287c22a92791d2d287e7a981791e0d287678481791ea9286637b87e70a6528561cc89ca941b03341454a0387de08440e989bf136d262e4c58e30937f26fc0c081791bd126fe77c817b1bf50d161a2863502ba26fa500c6fd273126a694c89688fb328143ec89a893fb194ca0b49a586d226924fcc02f03e927d61f7857f00d600144f249f381ba032c19a49f19cda25a23fcc7f914a5115e71884571f6527be06e80cb0d320a2c8dc82b693cb174c4f28fb893d70cd478e49df81ba037c2e783350ae624cc22640c581ba037c19a80c5056d276e7d28bb08dd3283c4b989ed13ea26d450289dd0dd2265a4eccbbf06e9275e3129237083634124e9d3c70821273e23e878293431cb43978c1493231a44346899115aa2c3c58d8b2103ba287a4cfc99f134127064ca8a2115b22c4c59181dd163d26fe37a84750c6926f6396872f182126ce16580028367299468c8c0b19d606cc68a41f588fa530207ec6f10dee07d407e49b1aa2a0c4223ac4750d0526be37e86ff1a41268e6c28596817302e4508447b88f64702246ca73141234ac2468d64931f106c699498d81e24e5c3978c1e930b2614348868f0d1a2c124c2c98516521a5c67f49858d261a54584414f829e36322d0ca7b1a6635bc6158a1103ba35ea0b0c6910d2a362a084cd3b02c204242d08d56836b2cec59681b515b5260e59c8d9518562f8469992ad1b31258e4c18963130a263c4c6822b1331268634886951405267e348869514da35d460d8d2103ba357a2a6c54d07151f4e3e98d2092bb346c20a8cf68edb15d43a590a50ed9133e3a5813f1c3e42944ae4067899e019a255d17712f103ee07d84aa829f29bc6b08c1d029e2f4a499c64f056d17464998bdc8533358c14c85d089b733e468784db1af5228e1fa899f08b2116c7cb88a31f45267e71088a31c4d24de49b8ea2898b131427d499b8a6251ba46dc8db156d262e7db845b1f5d250e4c5894308ae116c7d8498b9f5a38ac22c8faa9313131c3ff49798c1625da4adc24f0c0625da0d6cdcd1ac6115c737800112b606b475d49779ee21d6c019497592a60b6a4b3c45b08b23e8a4adcec908ae) (ReplayFast.packedGroup 6 0xd841b1860d028a52b405b86ad04f208cc15c8219016200fc10e803b130a0fbc133403b8dfa00ea01fc3cd07960d841b1860d078a051405b86ad04f20864a56863107de0d541468085007e111c29f4219863a14bc31f403f843202c48ae8e971e0a3e0401f836d04e21fdc3d787f90f4e2e7404c8242888f0f141e5860d0ee23bac1ea81cd28d1021602d8363028a0f141e58361016e09e430582330d5a183424583ef079a104c18e80b1010a2614133c53f12ba206c64740858826186c20b826701090c7619a8711056d02161f780b112ba0214287852d0d5603bc190939d298a1772042c22f0e060212133c5611dd60f5418e9469110e34f49cb8765182e099c60140b7a2ee170431f40859a7a313a02dc3cb00b6095405b87d7078a09241688c29073208d41f7848b1dd602144628a6310fe128c42a8e8115a102161e5805b04aa02dc1e28249010a35b41298363046a0f340328413088d128e3eb8c292015111e1cc8eeb0fae0fbc51b82451939102e60e82bd1655091661487f514c1074e21886ed02b902de02d8085016e06d612a8664818311dc90187db287e1e3a05bc35f04a6095412483c507de0f2c255860b091629ac23b8c170ba603042bb851714f23ee418e80b7117d03066b6825304920d8c3f140b7821202dc393868d0d22221c11b81b4810b0f341e5805b04aa03041b1824904a60d7c516866507960f141688399130a0fbc1e6848b1dd6150c04285c100ca1e1421794bd0436084c3ad8a5881830f2c02d8255130a0f3451684f904a609241b18235078a0fbc06080c505d6074c4ae87a510fa214c2058a9d18720914618440b8816498a0e9ca9103a50bae4ed8536818b10bca5e86530c222b22060c3cb04aa26141af825304920d8c1e283ef22ee12ac305848b0182111c03294bd0ca61a0c35682ea80b7016c6b684a306ca1bd444580c509460d9419d805b1ada20c433283c518520e641e5865f09160ccc5758a631dd624764588918818b128c1b2834700b635b41e583cd068a24744f583cd0796016c6b684a306ca0d1448e8831078a1bc437b86f5061e11dc2728c17068e0d2426f83ef0916145c062491d8eaa012c03d949c818b02b402880c48fa73b7c77084591bc1031610885810fa502b623b847100b2027c05680c51286038c18489328a2f145c29f48458eaa4cac03f8711095a032c0678779083a14bc0a88ebe8e231d5499584b08a2f08143b888b08947128c35b805b0a2e0f142518711020a109c1e6812d082629f41f782110b02083c0a4833d023221144d247118946199228bc4a300b6139e3dd8664894704b402d83c507de0f2c1e6865f0916145c2738577066620e46de891d07322bac53184a304ba1c4248ec5770cbe122c096883907de0844a5682e71eae3c2c0bc89e489cf0f141f783cb079a08442bf94ad09ce3d5c785817913ca1e0c23b8a1489cf3bac002877109ce206a28bc3c50cbe122c1b0812d00b60fbc1e583cd0c1a20e428b839918522bac43a8a62914b4d0415b4879842222c445e48759162317a28bc71f1ada182c37c85170a2a1da42c08874866b4d0419a810b096121d6108820f0f96018c02687d3944a26a2306c3610f8e18323d2c6fd10ea26ba081c1330009016e27c83c507de0f2c1e6810306ca1bdc37883470692016c1cc8b890e7a3bac35b865f0916150c29b87a525621e14a60821b14b11e1655f94b10f0a4c9a2a1c54313051e961cc8eeb07de14dc3d292b10422086c7368a5280b7040c1b28349068e1bd437886f7078a0fbc1e5805b09be261424580c10046111e2bb844681833bac18e80c089bf197c082833d14be26cc02583b586120ada060c1d3130a14fc3938d3d039a1cbc20b8be880b70f141e5810306ca1bd437886f7061e0d241a383cd00b6102c4d980dd10f213e429b84df0ca605a4214804b0f4a280a02dc3c50796040c1b286f50de21bdc187846306920d1c27c83ef079a197c4c2848b076a1e9421583330fa60b5424c8fad19f2030453d805b1a1d1f4e32f83c5079a0f2c27c810306ca1bdc1a383490dea1bc4187848b130a0ed43d283ef0b021f4a3d2c98507de14dc95886530422012c11489bf12623b847aa8e990f4a06c44b947a5a72e27321dac48b09f23bac29f84df085608149cb8a5b0832321c39783b51b81137e29b8653042200140258b8d045350c48c2816901be499a081c2290d6e197c3d2810289b7136c26f47a5878a0e6477584f907de0f2c32f848b0c1a10ac4c1849919f23eb2306c361123a051409f860f0d46183480780d30d7908a61b082290206197c30281050e4a1f7a081c12d078a0fbc1e589850916040c2bb8839088f10ac3e984991f5d040e1e58985078a0fbc1e68145042215fca5680b111f21da44fa807f02060ab448d808684530f141e5892104521994302810500aa10b49d184011591102e915918d0816111c16d422992421e941e283ef07960f340a2813f042202c43328605020a543c21085310ec608a445283ef000625d424b918511ae272a114c665020a1814058821107de08a4452c07f056a0ab40658151010d08a61f7800312ea125c2cf918511ae2292001c0e1019e000c19a8229056d24863d28361025a0f141f783cb0e3e197c30587c709161be428a8c1714ba299a3d2c361025a0f2c1e683c503a62bdc5f98eeb006e)))) (q (q (ReplayFast.packedGroup 6 0x16c35b407588521fba02dc3cb078a01ec302805b06ca1bdc37883470692137a02dc07b0c0a00dc02d83cb078a01d43bf82db0d7e2b0c7cc84c709a60adc85085f480eb015403d860500ea00dc02d83cb079a0f14200842d0942026c85085f90bea15f42a8892c8137083c302833d076a26ca03dc0370cc901d601b805b07960f1403a86652a2a108c21484210c6a0d9429782150ec61be40018725017e25d202cc0370d6e00dc5658664806f122c01b839907962bac1e683c500b208d412a825301720ccc04d807b082610c423982450ba101ee1e283cd079600dc02c823504aa02e404d825300f6003a04dc333073212642518a6080f70f141f7805b006e0e647758059017a02e41e5835f04a60954124807b079a02b407581170136401c08141178e3e16e4a1791bd0c9615ca056c4c120424f1c24384f3005e1d6c05640bd953a4e7c8109007096216e43dc85f48173016415983c5079a016c01b83cb00f601641b1824904a61e0429a8065121a0e647758aeb07de02f426a84910bde02e401d80d3a86228e205ec3c5079a016c01b83cb00f601641b1824904aa094c1af8781017a019406994c1297a51740fe40d3878a0f3402d8037079601ec02c836304920954129835f0f0202f4032890d07322bac06994bd095a07f43dc87e881a70d8c129824900ca104c12a8235078a17cc0b683f7059102f603284130a6a24341cc8eeb07de118c5c584010ca6401c3c280af01a604ac0cc83c1022e17d486380bc822f28145089229141d034ea18826d25ed02be2008b8b022e1ed4243407b81a6035435e405980b60f1401b83991dd60f2c57583ef079a197c03d833300b2104c057816906ca1bdc1a494c1029d05a6215841306660f2c57583cd078a24a4239814f8ba2058c0a740af880224a421883650036012c37b86f1010b2e2c04290070afa2342042c401171615949c4881680b3197c03d8333078a00dc1cc8eeb07962bac1e68059010a0d9437b833b069253040d6408580b201ec1e2803707323bac1f7836107960f141e6812d0cbe083c16880af009a12bc24c8084815f052408f863e810b2b644614059878a0f2c01b839915d6197c03d805906ca0cec19983991dd630a448e8a6080b30f2c1e680590eaa01ec02d803721424cac25885f5122e4ec202cc0950cbe016c03d83c5006e0e6477583cb15d60fbc1e6808506ca0d240b4950300b218d420380ae835b17440a7825d123102be26a8349015e15f405c816d25c102be37886f706661fec2f485732862157c05785d1029e09745324169928640842b29006810b01ec02d83c5006e0e6477583ef07960f3404284c109aa0e647758aeb07de245c9d2848709e606b4a568168835b1c7c29e942f0a2a157c4ef81c0810b250c9cf8933268212c203dc65f006e016c1e683c500f602140d6804b042a24341b286f70692530441e877504331fa403f42158a62428449c41ad878a0e6477583ef07960f340d6890d06ca1bdc1a494c102da0a3c37488d5106106b61e283991dd60f2c57583ef079a18340a294ad0f0614c4489888911ae12b426a80b8810b197c04a8b8b080206b42988085214217e20d6c09506ca20c43c240858a621d8c0f485f904f2469415b407b8cbe00dc02d83cd078a1d2c03d8469028a1e0c042807f21422b6a042c74b078a0e6477583cb15d60fbc1e68145295a1e0c04284d502d300ec05c4085873212a405882150dd101ee02d874b078a00dc1cc8eeb07962bac1f78095200e01ec042815b8f0214da042c14528ba01fa03dc74b1286135426080b9007650c4404816d04da04940178ebe8077235c2f789be806f016c1e283ef07960f348bb860b0cbe122c01d8037046a0924129835f010a25e4803807b013605742188a9d020713cc05640af835a17bc74340ad8afa08747fc8456813708d403d89850856122c1f78219043901ee29f877114d23baa01bc65f00760f1402d860b22ee0f2c1e6809b06ca1bdc378834706920c3c057834508ee139403d8649091600dc1f780ad07ba012c15b89f306123fdc0b480ef971a27c2056c48b006e45dc337863107de0a340568f810eaa056c115407b891600dc8bb83ef082602b43aa807b055a104c258848b006e45dc1f783511586040c3a185c501de15cc99284b91cda21b4537841914c9040e2be816d159e3a1c43640af878a0f2c305809b06ca1bdc378830f0cbe00ec02d83cd051a02ba070c6d906f502be2158985091619bc1f78219006e08743248349068e18c47c08103003e02bc16580cd01c213ec2b2847e815f3de47c8822b233a02bc7cf41039f020d1c31880b106a208aa01bc037040a040c41c409b8cbe00ec1e2860b07960f3404d815d12521c44121827d066a24f2121c711076a0c72115cad910f63e4204dc65f007610ac1e58985079a0f14245812d10720d8430583ef041e245c10c821d0e3e026c37c8f990d061aaca16421d8afa3eba04dc60b22ee0a3438f89770df2018c0268515056e1da44f9830928763fdc83e8ad9137e026a10cc499131a00fe4148417073500ee8bb803b0f0200fc1af863e816f0374103822a810b182c356925d0d0500fe01d91770f0214dc02d890d078a182c1f783cb079a0d943788347069220c4187816d2562194c025893d0d5a27cc7fb91b7171a00144f8403b878a182c1f783cb079a) (ReplayFast.packedGroup 6 0x7ea2d815a800b007c01b8663007a00141e583cd00b613c401d87550096251201dc0370076198c01e805b09e23a9c1e283cb043a007c245808d000a0fbc1e68087040e085c19c84ad080210c400e801b04a60a2c1b282b70dee1bc436f89ef0109021e245808d07de482c5bb857d0aa617142dc81a301de01440558431282610140ae405b878a0f2c10e801f006e00ec331848b011a00f400283ef079a08442c081ad1dc63d5c0be89691cfa06c40d58e9b1e76014406b807a803f001401b803b0cc600f42128863082608741e283ef0796122c00f890d1d4e13c49f8872503ca1e0431a86f906ca089c30a82350d3e19ec35c84ad05661ee402d8b8d16ee167c04389ad141227b421c83fc810f21ac23e8ad7140d007e002803b007a1094431801f25be0acc063863506c9007e1e283cb043a00dc01d866309160014209805b079a084401e842510c60fbc05a87810c6a14d41b2857f046a021c0b4801f0aae12443e9817f02fa37ea043c3ef00b628d43ec8a490b3e021c2ca920308c60e64909822a810f495c4b140598dea0d9201ec005082600ec10e8037078a0fbc1e583cd0cc604c48ae94bd0856016c3c0803d121a1c941d5805900961dd47e492df085e17d410993ea80b324340b6828f0a6a4ac437a80590bd6085ca4892f7075e254c1874059851e25a47368059007f1b2c2fa403d8076001401b8663078a0f2c10e841300b60f3495883ef0422007c01b803b000a198c21581310f0214d42bf83c507960874209805b297a457450f8a490b3e00f41b282530a9e27f201ec6f10dea0c3c4fe922b04521e2200fc0d302d1001601b8663010e00ec10e8037078a0fbc1e583cd09160014046803d003e13c4a72922b2739007e245808d000a007c3aa83ef05663ebc1f7895d0916126417080f0803f122c04683ef015a007c9158089089a00c4562839903a60b4411a821a807b0f141e5821d010e122c04683cd006e00ec00283ef06aa05d43aa82b3056a100c1b2803f06923b7405f8e971ef23e7ca488ecd05be3ce457a803c82eb122c04683ef02ea13c4a72922b128505d6245808d07de00fc76e8e2b003e05fc05f8e9712d217bc2f581af12863ce491581e32359007e98880b11286007c8c6403f8916126401f898d13ae105440a829c817f3a5c76e8f5102fa02fa046c2050a7e106402d400589160fbc1088581000a3b8c7d78f5702fa219c20c89ba810f00ec1e283ef079a040c0ad83990122023c06380d11dd623ac1068e6c80770f3401d80370cc6055c0438215006e087401d8663010e0d841e583cd078a14c4245805508260fbc02d808d00624574278888923262342046c531027e01542098653011a1c94852842f1d4e00ca046c05b07de023483e84cf11ae1bb4a0b8399141e058c502408780760f340438157922e24a2043c03b00aa0d8410e8037079a0f1409f85310a5e021c03f80c70196033c0a8907d0bae504c4e9857122661764329867f02ae23e2043c3cd078a0f2c10e803b006e021c8ae86cb02e9077e43f843515a905d6209848b00b614c40ba922b129e175a0bac3ef11a1021e05a8531027e01543b18653158a287c1cc8a2880b72fcc775853f0ee237745ec92f28077016c1e6803b041e245c1b180370cc604b410e83c507de0f2c24581df0eaa011c850871126564bec03f87530bea17e4066859f1f5215f4165942f010e305c22a817520b2281c50583811331077e1e280370cc6122c1e6803b122e04b410e83ef0796021c245918d0d96250a043cbf3040a14fc3b885fd0832127430e405b879a00ec01b8663043a0f141e5891707de1604002848b231a02b4995939c807704fc043874b02da087439283c5079a00dc1b18663091605141f783cb00b60e6477582450e9600ec448922d11ae1ba201dc74b017214b44a1873d09e2002c01d817480b7021c3a58037028a04fc1b0805b21424cac03f85f9018e14b44e9405b843a021c3a583c5006e0d8c331848b028a04fc1b083ef0796077c0b6872509161dc4121854f0df21444296918d00b5090e466891a810f051410e808704860916a09807e84870f1401b808707320d8c1f78eeb09160d8410e81de8457283c50488111425077e3668243056e0c4c116828a810f00dc1e283630cc6122c1e68211028a04fc1b083ef0796077c16a8eeb146e08ac3aa871126560ab415a807f03f6031c06588810a9e054483e8fcf010e15fc296854b0df21c0c39c8455142508ae01b83c503be3bac2458145027e0d8410e83ef079a02d42a7824283bf00dc1e28663091608741e583cd04561c440ef886b057d077e4f3888710a21bec5f9853f0ee2041c0ef9397180508ae1e280370916051409f8361043a0fbc1e680b50a9e08ac121c6cb1286262c2a5926284570f1410e803706c6198c4f3888d10b22f645f9853f0bfa1b34a858638843b198401b41d38932074c579421b880612640ba81d39c5605fc76e41ad87323bac1f78581042228845238f5682eb265c50289dd082e2b620b4c16902fa05e475641699d8e05d477c414f83d208342fc4117933e26444e0410388d214dc124825313b5001651f8004817f06c44b440bd828a1ef205cd23b29ba1ed422840ad88ae3eba04dc9e9087227fa03dd16f03a610aa01bc03704aa01ea02dcbf307aa10340024059a54a086a01bc03700b2)) (q (ReplayFast.packedGroup 6 0x9240c941b189e2211c236419385660ac4153857d06ce1b0c34f86cb059601dc42382230ba63e3204ac3c5012902ce25d8193046d025602c824904a602540d88068812b111c2268059012a0bac1e280b285d7094c12483430e4626c41c583870c22059407685f28167113421b806900b200ec03482490afa094c1fe82b30d9602ca0d8c36305d610bca5e81b088af10bca5e8653158910ce0758a8a87fb44bc21981b18ce62b1204ac2a700b301a4223834324220f3402c81b10e4608040a2813f0626075c0478095287908061a183cd24221b2c10787230402025433d8311125a013425841b180b2111c1a183cd078a484422680690362051409f840702b605742a7827704661b5436686cb075f0adc3aa84ac846f174c3d441b180b2111c1a183cd078a484403481b10d96055c38888a5096106c60d886ed0cf61b2c100c4ad095201348b741b1922e0b9c7ff820f14d61be4a5a83830d9615f40ab8891096208443aa806b00ee26da02cc44724220d0c1e2844d00b21c8c0d88145027e4b2c0be854f182e23dc10241b1888e01643918343079a0f14908844d00d2083c1638237075e17ec09681b10e0e1c146848d83040234b21f7c06d1a823a3c9fd43af9f3a505c34e942c846f083c12e94f3025a4b2423d85fb046d0b1e1a183cd071643c41f74237a52e145413d84510f82157c0b386df1d162b9c56f8add075e05ca02cc0690d9601620b4d32b02ed056e908813f028a153c1a183cd078a143c4fc876304ee08cc16381f280b3111c9088059027e051422684070a9e0d0c1e683c500d21a7c11b827729f61bbc0f9815b0d9a05a415b41f388a20e341c281f3237a4bda11bc4472422016409f8145089a101c21b83cd078a00cc4e781b082d320f410c415b982e10dc69e816920b21e5c11b838102b506c60968c170e4e221c3cc820514e20ff20b4cb0d0361016622383cd242211340348917106e016402386cb02d111563798451289246f4739859682ef1b3415b4169886e113c2be80b380ee184c2d34059888e48441e2844d00b2305c21b817680b301a4365844724220f340a4811f078a4d24a7384cb122e462c2cf8027106e083c12e844d086e53cc034857d20b201642df814f0bf21b7c0808e8b00ee2bf202cc0b30ef22b3402c807f02d2184a218c02b0862516a0aec54f02ba00ca0bbc12d0e4e34f44eb875902ed09767cc902f287609741c24451a70e35042cb444d8d3601a2223c39900d21a6c00244358056103630a92ca880f0344076951502d651221fecbf11136161a1fbc13f028a00cc85280bc87df0d0c1c39211078a43841cd43dd88e6185496443d58e3a0fa486743c18aba0f5a1d8c11f0f3d07d612480eb03ea17ca1d7c7290e5e1b8c60180ef18190eae18a85c307ad0e6e1c5825da5f60ada07ac6b1059501a612e834301ea1994390827f00d2182ca7d437b8df214dc202861486db0c4c30a80330df214bca2d4205840a34f21a8c78100ca1be481983aa867323343bb921d206619da18ece8b11e90c4e20e88fd001d0b8638e83290eee1e0c180827727590b2630f8855111a225c39342bf912e34f215cc71d056b153c37c94fb04ee17020bec8cd02f903d61e680f4853b52944de8d3d03a71c1c64440f584ba0d0c07a81d30e4209fc9978069070e07c407683c50427506c3a141d383a6084a136c34305ce11dc1b2824914d61bcc376920f240646f4136944884270f1407a8213182e1bec9cb887d1a7a208c3838d67141634b44878a74842703d412e8059040b4e5c3838c9881eb03d4354806881eb0f140e9825d01ea1bec1098887209a1c9c36c887d10460812147c5fd0c710a2e2be85b684fb134c16d40598e4e221c37d9397109607343978c1f181a01641d88c0284f3002c25442298a4e3162109c8511042212c370872f137a187c2c7821281eb03d412e86fb039a221c82687270fe61b6c36e870910fa214c4118229046a187c6444229a42204b42b385271a25073637d885110961b84397872b0ebe187c60482350986126a07ac25d0ace1bec0e6904d0e4e1b6c36c870910fa350c68988530c3e163c07a41cd8df6221c425872f0db2073437d88870452212a060c0eb018109c604e83150b7a0fa48ee85ae84db532c2b742678a6202e4208425d800a0e643548664848b22c4245424384b2136428583650dde46bca5741cd97e201663938477251a073411a8413108e4aec005801d009a016453542298e5e1b645f58be907622fc210ec72d0e5e2fba0a1c50f02864d22011c50f13f2233400287190c161ddc1a387630045086e0a891af298a5182109c72d0dc6149c602420598ea31644e2890f149906462de84fd032215b431e41e594622e943a78b9c83a7074c34886951919074e576868d15cd06c66818697165906b6394872d1ae506ae471852b083633d20bfd22b23e63ea492a923882fb153c3bb41759396290c52941699bfe3c8c22d848882c31ca44e58c8f14a62bbc6428c6d14861d9a0adc237101a1a4c5814131891e11dc16d40f1993a10f457740ef8836485496d40d79b321a34069ca51142502fe6c38d8b140a348c6a38a6f0d0a1d8205aca55142102b62988156811b13ec0a7408982c22ce43468b2a810f1a0424c8fbc810b1e142aa405b926e375a01ec4f10962377c0fe403ba456463401bc0311589) (q (ReplayFast.packedGroup 6 0x1bf45c4887f10aa313c96081070bfe36421b4c72f0e56309a078cca101e2323a1a9cb3502c62caa190c78523e5022e6c88d5101163772184c211016e26d44fd897313ba27444f1872f01b50ba62c09304816f05b405b42b18ffe461c06f911080e301c45774205a8ca2b2a0f2cc8f192e313c4568c5e80e3294c627817500e102de2bd930480b3068c0f681ef0e89003634b86911a1d00261e580090cbe002412a800d068648441e283cd016e01643dd81e5040a18bc99a945b0de61bb430382af05a20b1c13d94b308a20e248de81190b2e19642cf804d08aa43bc258942f09aa3a2c57884ff15c9081600486630012189c0f2800904aa003490880590f7601541a183cd0292047c1e280b7082630a409686f91f3a1c0c39388871042244415f41e58012095402c87bb016e00341a183cd078a484438e83d505120814331862f266a0cd4a7086f30c0e0e6ca2b82ad02720abc138934903ca15f4108806b05623a2ca8180770fba067415f42b18f9a26544c98685057d0abe5c9804d001602ac25480cf26ed0816004800d00b2072e12a92110e3a1eec1e686271259016600480b7078a01640e541db921619620e5cc290cc6286c10241c180d24fac262814e80b302dc0048255001a0f140e592110e3a0d0c1ea866329c20fac0e085b51826286c99a862f025a0f3437d81db00b1079637981e500b908de379871d02321e7c0f2c58109a22624322947083b7181c4858762839700341a180090e3a429412a921100aa10b429786270df102de0048255001a48441e683c506ce0a3456586050cc6000c3dd892d0e3a1c8c059c0550afa083c1738a6b136612842528471019a037410380b700fe02ca001c34304aa484456586050fbe1c7402a86632a1e0f34a37815b08421d8c4ba80cf00fe000a006c3c5079a00241cc950f1596003420f84270c6a09543dd84130cc618140028365025a083c496814905ce0cf438d81190afa087438d87030e820da43938927110e208440e852b0d222f12006c3c50019064e03a835282e34294902400d80120e6430282551596543c00283cd001a1c6c07a80f90fce14bc9ca40f980aa1814a8793a3204e072c52f40f58e360d9437b8127061e011e3578952801b002412a83990cc61814565950f000a003403a8365027e14bc29886f9008e02b639f80698642037c1eb404782da14c421483990b06198c1088047019627cc03f82b700d603e47458986808f198c3f8816d0a6210840cf8047043a24ac393888f1092221c1cc80690efe03e41b480ad03ca1faa056c6fb05d2269c1d689aa80d31abc23f40478e7e4bda006c00904aa0e6456580052746409c006836500aa03d4497400d8732002412a8acb27460cf481385830cc61814a8780050dee1bc41878a5f080201540258a1d056e067c0b881db06123fdc2f08b8d29460fb440c857f06d237644b2400980d219841e28009088e0d0c0348047032600340568029086902b6056813f028a027c1e687230686080c018836c84071c8c1a1803304ee0e1c158838a815b218c1fe409f879a1c8c1a186a70d4a0e74194879126e2038c36f84ed095a12a43aa809f083a00cc2f982ae801b01a42238009008e064c11b83cd1d4e13c41a1800d040602b448b820f07ba0c8a11bc3cd0326011c00484470b0208dc006c72306860ec490883fd0406094c48390a500190ec648b820f02ae0f741d88b93009a0522101c72306860ff4483820287fb48443c885f286171c8c1a186a70d4a0e740939371040613b411bc019086106fe27684a8832701a4023844703260f34004823709e206a4a09814f037e051405681cd080506fe22383cd00d213c400481a92826484400f823508261eb4360820716ee227418384370616527c6c48d83037e352211bc069008e111c0c983cd00120d9c14682110afe06a41fe80910032009c04780c701a2233403f816b046d0ff61e683430b92051409f884507fa09dca1486ed04920b3e19382ce87fb05143a8876283530f341a1871d035209dc1b682a724210db60a2813f06d90b8636882b6807b0734a09803c839b504c055419380120c1c2238009032630a421b8d3c8327057c0c981cd110d064e393904d0dba1c246a58d13249a350a023c00919fa011c0c942b182ce01b20e9c7230ed9011e0238009079a0ca46098cfd02be34f40e98d3d02e61c1c6244047888e0d0c00481a9054e00242238343008e48441e6813f05c2304c67e82be808f00241588c29008e08d467e82b39a7a1b6c3838a0119110ac61e682b1008e002411a8127182633f469e884d03a50ac622383430012011c114c2a703531c7418090330885011e023800919fa064e614820481db4b249d681a881d703b40758450808f111c90883cd0012011c2b3812d19fa304c37d8059913234f441386dd0e0e08a2023c447068648441e6800900d21c7414494f319fa10ac0af818f0f2a15f402380770da2225c74587cd1a7900261e28059089a111c0048095854e0baa004c09500b2094c124844d088e064c111813f0011088e203815c80130164153844d086e1c9c223844d00b208d412482530326276c0348095003e104c34f82cb0012221c44288511f9e088c6488c7316de3192111c6250d2a18842fe8ae88013004422880088327113404a805900d2111c01d806904a60d0c03d857d0362) (ReplayFast.packedGroup 6 0x41e580090136095405c409b8012012c00083cb013602e65c4818703be323a04dc6630002001400480b900960f2c5c4819329e604b460b809b082618bc99a86ed04ba02b4163409b9712305c4ec809b124502e605c8363032502e6004804b00020f2c07886631712086c0c380b90212174c2bf8fbe8173002400080050796012c5c4813b032603c433181870436079413b80bd017203920f2c193028a0004025941300fe0b84120814e830f323c60b86fd0432212c259885b030e105c6838d0d148233c20c3c4b3030d039681681e501ca33420c5d413031509060c9852d028a0004002804b282601fc09f8343079650a437682cf0ec6099c45982170905086e000800900960f2c07886630826079464742199a2233841ae8d9283cb2e240efcc1703831bf40ef40f18002064c004804b079603c40a2813f00120f2c5c4813b29e604b432c862f0a62070403841938096000400283cb242209540048193046a01cc0d9c4990ad501ce67e807283270004002804b242200241e5813b04aa33f41298249046a01942098073982e01cc647418b8f5a1b02081c33310fe215464781b31cee496410d404b800200141e58103025a012c00181e482d324d4a0b4103800200141e592110012000c025823503f6305c6208c8f0932402a062c33310fe2b1c42a8e77246e323a025c001000a0d0c03a813f028a101c2a780c506c6012a062d4fb0df209dc4ed404b8002001400483cb0006012c0fd8075028a04fc203854f29e61bbc381810313fa14cc2bf80c50d96061c1e58f99055a0aac0b4418799a2338465f8cc70dfa05de2d58a7682d300241e5803b06aa090457740c582d203140bb410384ee457429986cb0d9a15fc15b80c5a1420862025c001000a0f2c02540b784ee09ec4d94075800a0f2c00192110492094c0818457018900061e58001024e01d4004869b0cc6057c05b818681eb09241bd40758012062c07a8a1b06d201d406dca53189e321462f80db188103e612a86070c121d8c908407580020ca400480f506d201d4223818680eb002409d850d04aa01d409f81450cb2064c317407586ca01d429b40f580020aa4332871b04aa181456580f901e90aa6000800906520aa40af89a1191e325c1ae8c4e85531814565950f0325062e00085c303161ffc4c487b48317012c0c58000845316d431780910cb1086e4c78d0e8367226443f882710aa188c37385fd0a5234aa0c3ccfd1a02361c60e8a6f1ac204e40c484650cf104e62058d8681cb361c60e8b2b1a8e360415e84391f2d02de60983b0813734ac30081b28097000c3324047886600ca000c0470002012c450809b001202da061c78711fa1e0a04dc00100960d0c061404b80960004004809b016f0f2c5c4812d29e601c204dc04b008e00040c384d90afa061ca3085bd25ee1b2c10d404b8796011c000800906d22e2404d82110dd6012c647841d07fa1d54058801b016d012e004825506ca1bdc37a8347069218bca6083090096194a04dc047000209640c3836509b20954190857c808f0394096809b0e3a00041e583430512011c0048139041e245c7ff86f90c2a198c2bd8b89182616844ec8437117636d209cc0090002026c1e5813b01ca53cc38e83430512011c108813f028a0c0413b8ae10ec6170447e90a50822181c374816d027215fc0358aef054a0aa4745416d8e3a0e24739874482772584475891f11fe2534482895481cb026c1a180010187484412a82288137002400083cb076d01ce37e842c808f0f2c02380090002304c0af83b1191d011e1e5866300120004a2f8047182601cc10794f305a2026c1a1871d062a12ec1c580ad825a0954004857d05563a2c58c84931629026e48b8485025a0024a2f83dd295a10bc21b40738012095490883b6808f0f2c33182550012011c1a192110e3a04fc180827700e625041fb4073828a04fc12a80090a5a1be432c82ab11d6247c47f89471299011e0008009008e04fc0a289410cb201cc37b86f10fce286431a80c3116501ce0048941028a04fc32c82550c5e14c405687de80d301ac4e5404784aa00241b28469128201d2000c06906c2000434d8665079600242c1844c800301a41a4834302da0d1c37b828d06aa1484023825913f2233410883cb06be0d8423494c100660cf434d8413256201d42318035009626140af84f9171a287415b8931033e0c5ca1d8ac313920394364886f10e2026c407880305ea1184039875d0efa04ec00082dd1dad04ee09d8e7506e5026e437887110a2200c312809b08b9011e034836100d21bd437886f707960d7c187804708d108160ba8f6480d3116c0968069122e08140f2c00903c901a634d866508b60f2ca79812d001218143318acb15de14c43ef800d0e7e01a4038445b86ca095434d8664889b0ff44e544478762057a222d28b2a3223ac48f88ed122910be37f842f13c510de5ef89d9110234646988ceb1a56210c957441d935a26d41a0841c886b31b491a8c5e885f1bfc68c8d3111c233ac2328da8885b402451e441d935a277450489ed13c61c542fe85030889061e2de82170b32061c2ca880729210ede5778a53175e313c6368bf918f60edc64e437386e63c9a061c5eb01850ff65778a53189e1f8462f4071842201c2190d21d0b7a0c821eecd951a1e2f846a98b3914f635bc1db8c2a8763))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c23983390c2a10c4089407380ce484412980710cc61c741a180010d3601cc03a857722de057c0c78a8d00162e4c47e84ae80eb01d400040738cc6000434d81a880cf019c093800900e2198c0398c8f15de1a544d0815f0136317c20c81c081371a6c038407f8bf608d4500407380e2019c352871b00020ca42868073027e05141b08313272a4ca434d82af0a6215a2039c07100ce1c6c000807f0422198c28680090d3601cc07a836480e70d1c04d883080cf01c434d806700e615ec0048663191e2bbc34a815f18be106400480ad042205d47ae40ad801202b2039c00900e2198c0338c8f15de1a542bf80730d3648b4056c36908260702039c0710cc6057c004807281370cf4222406780e2000404d80ad0afa019a056c57d0195026e038800109e2198c004815f01361a6c2de825928c2073c97b91f3040e085c0de91af08c612c41b28413046a323c1be808a8137000404d8363019614c420180af006202b2065c69b0b9502be34d832281373a9c2788831003e0d94124809b0d36032c05781fc80e30f2c038400f862200cc0ae93ad080a003a06dc69115dd03160b8862e810f1684647815f0b0221e2038c665010e01c438e800104aa1eec0429211024e245c06282af0c5d031648b871d084e24b411b8148816b0ccc4d08c8f20120312043c1b50cca01c4908812d06860f5438e800100121eec042857d15d60da4a7083eb09760e2c06d82111ada03ac05a8211010e0ab403540878012265c04389d081d715f42d089d9117a32e206dc07106861c74000808524221eec48b82711ffe1be40e582ae819b0ccc04489a10b42323c24693e110f9031691b8c96817b28042fe8c968173012c21a40b7890e40143da40ad8eaa4d0402682b7141a02aa04dc7811062218c0b781a3025501c63328001001209543dd80710e36122c0428aeb06d20ac4108858107c22bbc2d08c9d091a22f430086ff0da62fe2042c2550f762b2c302950f083e109c3e5809b06c901c600082550f7600240428ca100e2122c5778941010f1a44000847304aa1eec00482110afa021c1b4809b06ca04b445e83690d221bfc44088430926353460781d11aa1026e37a8635084e18ba043c2550f762b2c1738427068a0d92038c009194208442be825513422bbc348848b00e222f40968bbf06ca312c37a9038810b000412a87bb0afa002412189a1010a32745d78c9717f2317c9f4804b086a1c541a086010dfe3972042c00104aa1eec56586052a1e107c213863506ca083c535833d094217e41038ff721420ada03fd1870b861a9c1f681e716ed01d62be82c280e7268464789cb175e325c6368bf918f61bf438a85fd02b210e41a090f680e3084465089a115de1a444ec88bc80cf142c2de84d90dde0f5c0f185968097294c4e5813318bd00061e68000800710ac0af84f90b02021a000c3c500960004002806700e201cc00180750686083c0764075800a0d0c96485150e460954163827b081e11448de87c08007000400283cb0096019c039812d001201c428a872305aa000c05b81fb01b600eca17840902a101ce002834325921454908824904aa01cc3c893ad298101ce00292972422094c124872306860bac284827b02ca03ac3e0407180020014391804b06862334038813f028a02140614071800a01d405c40678002002416a83cb00ce15f4038842b036607ec039812d122e113c7dd92071a2a34ac21c8cb880e7019c00080050796002403881fb05aa484411a80c480e30024033800105aa012c00283cb068609540018365171253cc107946f05a218bc2da86ed023602b4a1440678096000400283cb068600240bf807129e604fc0a2878300e607ec47c82c5010a030c3c3870300620b4404d80bd054e1bf4298878308c6143c0f980cd01ba081c03f815109760e342cb83d30b3e17a4078822b207e019c4548caf2a26336a078ca1300ce338205ecd0114de2cac6a38d810272334404c84391d19026e0258783000204fc0a280850f0e11e40028343018601cc47c812d119a0f2c004809b04f60e0c1bf94130316038c95f85e903ee060c05e86fd191d02f60fd82d511321e745298a6d036d026e28781f30cca033403f8326810b233400281f502b501ce0a2813f0096000400283cb04aa000c3c38421045101c6025850f0002001490880750a6e0954042404b8012000405e80710366026c3328c8f000a0f2c09d804b0e460d0c0fd833301e204b460b820f122e18540398235058e09ec7ce80db282603e427780e31132059c41387c103560f4c14940f9a826053c36085490f69026e0788363000200141e58c1700961c8c03880bd01e204b400480b706860b1c365820f122e09740b485fb0de61a7413d826503f60ccca79812d0e460fbc1c4811902ce4bec0a4801902a61b7c08681f9182e026c10c8d8c816f002400283cb03f60ccc0d9810310fe08d442a82c7191e2d7c05b40f1800200141e59211046a01c405e8c17001207ec06240bd800200141e580030cc61ada04dc84b01e2216c386863880e3026c000800500961c8c1e58343001204ec5c480b9025a53cc05e81d300e103c66118a73034e3592072c203000902f628680f91f3902e61a1921104920954129835081370004002804b0e460f2c1a18009000601d43b692cb025a53cc09f81450a9e23dc038404b8096) (ReplayFast.packedGroup 6 0xc0406c81d502d903e6225815e81b30d0c38e80d90df103d607680e50796008c38e83430002055433386a70fa250a2078c0010b66503a076c02306861c7437c862901c903ae043857c81cb484401140d581aa1aea06bca17154a026454340d38d96043432b40cba88e0e5a060cb351632200458a40bf815a328205ccc4f193a119463d40b5844a46a2059c6b10d5e038a036c001072e4f3c03640af91b62abc55b8a8703121c5a056c31b15dd027e6918a6f1a8e1d84502409b84762802011c001072e0e643548022812b0004336408b8836114a043d21b01fd021620093c881031cbc395849b181101fe8bd862d096101ee000866880e71cb43978ad280db0004a22406794460b8c51d404b96221a5c34592d719e500360068b0b0d1e2ce201ec24f04b61f8a012c0010cd5008e002800107320e5a004c0010ccd0016000869b0cd5000e385836480030f141e68005004a008c004894100020d0c38f827f265e059432f83cb001220d401e82c70e3e09fc1cd932f02ce0f54359866101c6055c7fb810b066a51c4001403d828a1b92012c001004600141a1827f265e059c1e58009079a48441248253106a12ac06388eb11fe247c4b0820d1cd500160028023004a0f34093402587960f34012800900e6012c1b08066804b0014011800100121a848c386a907a600f4575802480970f34036800900960f2c039c03d0002001433080891342021a025c005004600048c391112a3207c40f6804b0c8e03f2025c00106ca0924129804a80db00f4011800900da323c64e816308263802038c36500fe1be2036c0710009019e002802300020024286813f028a4d0c4a0830c80970bec4bb40238002019c0368023000a09fc1a1932f0e420e1c0f8816b287214744d1402380460d0c000827f265e1c641c381f10cbe00241e5806d00ce12dc25d83cd0bf6182c9088369039e198411a86eb140202fa011c3cb00021984004802300e22bac1b4803d191e091462f4023879a0f2c03680670dd601b428780010e32008c39e88cd007a019c09f81450286012c31a84730589008e036806700460002036c00100e600141a1872104fe4cbc1c381f100d901ce00086a1079a00240338071007a268464e8ca10d0a323c37e888110662fe45298c6d190a438c63d40718d520002033c07300e200040338721068609fc1c3932f07a6197c00483cb088650e437985fb0c160f34a57859b0b2e0da4231859f0cc2073c05f80d701023272039c0710002019c390834304fe0e1c99781f10cbe0f2c00484430976484411a8c8f0c16073c2fd89a106664e62038c0670686000413f932f0e420e1c0f883cd237a01c428794af00d901c6004806700021c841a1827f070e4cbc0f8865f088612ec37992110a6e08d420986611342323c8068ca080cf0f34000800507961aa400486610cbe0224033833306d2226441380b880cf0004002871911ba0f2c35483bb00b200247ed8aef14a6272c5d78c6d17f231ec64e81891de9012e00086a30e320c3437c82490ff900f632f8000804b2bbc6478baf17f206e464e401f9c4e259c4794001878a0002007c4eb095900061e6800100ce00141e5834300e2007c012803d0cc6012c12482530f2210c4007404b800a1c8c1a1800124220b1c13b80ed0f2a245c04f403d80ce00140128723003e01c40008085012a0802012c03d004a007c03880670796002403d804b05aa0ccc0e7807280970f2c025800080f7198c038403d804a007c000807100ce00141e580092422198c12981cf05aa0ccc01e807382c2034a012c01f00e2198c03380250796000400482e7009608442bd80b2809715f40ab8890804b007c000807100ce00141a183cb00124844331824904a601ec218815d0afa06c4060857d0ba604240258ef0803f019c00f80ad004a051409f8001000a1c8c03983cb06860db4189802901c900960568145027e007c03380050e460d0c00489410569007e012836300ce001401280af00e20a9c000801f0826092403988630c2a0f2c00481cf0686110c37785350afe13c4a0981fd08c6323c1ca808b19b500960578067000a0f2c03880010686484409f814501361bb405a80cb01d609ec0128473119a1d8a012d4130d821b2c0fe80df004903ae15b82e1065a4d040fe86530961032e13b82ce816b051442282150e2102be0338005079601c40008343015a04fc0a284070446153c1248277015e08ca059c5d3021205d47b340af8d9619fc36683ae815b019c00292110002007c2098235079601cc0048ac7191e1a54577407180ce01c435b409f80aa20fa039c2550f7501c60338005000201c439180850cc901c6332806700e201cc000800507960d9c1468acb0c0a02ca039c001000a0f2c09f814504460924273407180ce00141e5800100e209b4038800900ce00141e5921104aa022411a80b480e3019c002921100020f2c00f8255082608d40048089158d019e1e5800100e2019c03980af0d36027c056830a813f00041a1869b0e3a4b2c0a2836306261eec30a8029013d02be039806706860f5438e800100e21a6c04d80ad0e3a1e5400d8055009a05b425884af07d613d433e40ad8cc601c204dc343000204fc1b194290f7609dc1b6407589760e2a039c06706861c7400080712422198c124825300ea01cc34d8791001e00ac206843080eb)) (q (ReplayFast.packedGroup 6 0x1204a7986170d4e083c16986c3025a1c741a1836700020eac01f838b282a155c4cd90c9018e13dc0b286590d9a00d400f8aef1b96240c03e401f803e01d41d18295136d01d600088951529007e1aa87ed07ea007c14a82f9048e228c3a44061879601ec0118009000a0ca40158145027e0d0c96587bb03b500ae1e58023001201d407282350ace00ac34d80610016323a030cc13060e0aca015c009004601d41ce80810ace068c072802b00c2031c7ec820d011a02b446a891f12a223ac4aa81dd12ad02b6a87808f1bb2239447383b911b102362e186cb0bed020603a80e500120004040878d00461c741a1869b0a9a02d2040c02b0b020024011856701ca002403a869b00460184753890a80fb2a3c0578a16807f170c106803e80eb008c015800901ca08d403a80810ace0eac03e408180ea03940118009011a0184040950f10ee35b2046c4c90b3a05943cd408181ca008c00480612a1e242a03ac00100ea199a03ec117053a033203ac0e5004601d4004406186861e6c030828480eb1c741a1838707160fa40b294150f36181406a402b879600aa030c71d00c205940d183eb071d00ae004850d00460d0c965800101ca089c015825f00b304449de402b801214340118343259618ac29b4009878a00241b1802b0d4e0024000807d041e0164350828680b30f2c058800900fa083c011871d06860164011857b00121c741a18001219203b4874807480fb00ac03e87bb0d4201ea03ec009004600ac38e83430d36030c040846b00fa0a043b183cb1215020600480230e3a00ac09f86a7000201f4143802900624154296852f0796252ca798081042202341f590c9013f1b34069408d868605b2040c6a700020c5435290c907ae179407c407d80460d0c38e8009027e50a2015c00906c60f2c011871d001200ac046807d019e0d0c05d812d01ce00042bd87d70662027c3eb80811a7a1b74384837518a5027e54f83690182027c28d823b015a3dda073c02b00460a2c004802300fa0d0c38e802b011a02ec06789171ffe1be40ab82ae8177245c30582e726d102c601180b1001101f61e5807d011a00ac004812d00020cc4a798f990d52286c05d857b1d1629fc06c80c08177008c1a1871d011a01f435480090056245c4508fff017503661d1898680fb0f2c03e40cf8c060316496862e80fb008c04680090056083c38e834300020cc402c80c50af603b403e932e818b0c5425d932e80b30b2c817805881631c741a1831500e9016602c838e815718144968104811b008c004802b041e1c741a18001011a0a1ca1380dd09760e22046c0090002008c38e8343011a047c08c80f6811b008c38e8343285100ae1e5802a80b3037425d402b812a008c05582110056002409f871d068602c402c846b2482180c287852f011a03142ea844301a20a940b5806b119222e446988b5119e241446040c5801204fc0118343005602c402c92410a5e379a058d4f1012e242440540598012051409f80230e3a0d0c02c817d01850166004813f00461c741a1800100b21be428880b10baa240422140b18012008c1a1871d00b21be417b862e80b3008c02c80088157025400480230686009401585b724820bdc30183630c5d0236a8785d5020900ae015857e810f233448540678002456a02cc0010f4100ae0118343001214b4000802b248219b2015c009000204fc011831502d614b438e834301ed00261e283cb0011002e9eb8c9c80130024350802301b21bcc00486a70e3a0d0c00080fc8013000433680d9001200ac0728059004a00ac06c80090d52021c00080e504b6012410880eb1826019c0178129024a0ba40468dd90156002c06784870c5a12a2046c96f12e225cc4b5868527d9019e06c86f30012009435480870046039412d871d0686147c0b882ff04f212bc00440599ada0632015c0d901d6002401185b7062a0f5c2e380250d521ad4a8d8095010e0164013802b0a3d0166275800f0be217e2004c3cb00121a8404a80090cba019c011821101d60364379871d00020394516825b00b20634048808c80b3036400486a900ce02c4000802301ca096c5168a1b01d61bcc38e834309f201248ca844d1826084438e83431a7a1c2422180590c9e376403b8a568163036409180b10a1e144c0d285110046019c10880eb0de61c7400092110baa023606380d1210a12dc6ec93051169019e01180d9001203ac37985b70cba02340628a2d046a00243548a1b0002008c19880eb0b6e304c38e805901ce2a7c6508c9d015a3b6c6db8e951e6e1ccc0d787c300cd039e06c80090d52286c011871d0de60c5425b80eb0b6e304c28083430df6110c15283d725c2167c4408d3d10661c2407389d50b110316011871d06860312046c0090cba1acc07580d90a22144c07285d5018e0232004c02301b21bcc38e83430002002435380fd81fe0392004c0fd001103fe3e8844281fb036437980230e3a0d0c00080e5049e110c07f905d024a05b2062c0c5204e18ba075c57f0796000407580fd0d4219b2075c0fd0d5203ac01180fd0d522284072857d12161c2a07ec0e501b203f42be40ff8de60d0c000844300860a1a07ec0230e3a0d0c00085130cd219ac12786a7050e50a207ac5e909d60fa43a240ed84220a5c54b8a7f1e8e3d2c16b8f4e81b30f2c076802301ea03941a1800102aa) (q (ReplayFast.packedGroup 6 0x185c98f843b00ee1c84330810d05b21a3403e8087001e1d1c4fb400fa9f21acc18a86b50d52537c19280e309d6028c00784b105e6474c200935f0a1e096431f408780024c7c0738087272e27da043d4f90d521f1495a93ed148901f606190b880ef000430b8665112e1e4c19585fd022e01dc03e89f7257a21ac82c8887111a0f4c2cf885110b223c45bb86390afa09941c291e320064b9429b80f1056d01f621d86a70d4a093418a869b0be2289c007840308c6104c1ca4077822e00043c985fd0c2e199444b931f0bb608442bf80e70e4e221c446888f104221644248077010e01f43d9841926b252143d5852a810f0994156863b0872291470184590bcd01f62bf89f7010e01f41e3810280fb08f482c4077912e4c7c393888710a215fc38e869b144e01f434380c100ed045e00087930bfa016485c82350d260b22043c8970e4e021c442407d912e1c9c4438821022e1a1c03e411798d24d6462d4087810e1a1c4158fcf112e30f464f8c8318d2324c39d85a908720f4c9cd8546822704bc519411187ca4c72086c02d069a09dca14410b832e11d2084c0b50c81041623884c70951040e23b94f681db03b473140ff908e135436240519d4e13c423b8847095a014405182ed04e609bc0cc81528027004c0cd40fd8a1e161442340f98afe12d2039c6fd10963ae40ec823f00e503c6209889280b3024c02c80f1000203de54c83a3138503c604980590a81033e00a83d080b303c4067805881e74f4454940598796001402c8c5081e3033c85c40ed86ae2802075d3ed1699035606a8d3c81cf4e4c5a840cf819e024c070c0e10186057a072c27b076903860618c4281ab1cb407440b3862a02ca04ac095263d034e20d852881a30d7498f40cf8d264e5a066c6a107ce1e440d040c98c16196a063cb4701871a4c06140c5847e5292061c173082e0382060d223245a0f7c2098b5f27ed02fe2ba81ba817700bc3df406b8c1e01aa05bc66305e102d628884bc8163014c2c9406780ce098a057c60501e502b6390839081571cbc1df409f827a153a049c093003e197ca004095882a016a049c01f280242e43c987070cc64c041d682d881232334287809d0b7a02442ca83e9099a082a048c09d28c20fa48e2408f9cca16f431b408d8e3a04143028429084218cc15c85130df1021e69e93970e56327a042c4391d41020619485cd043d016e37d805b110e1c9c36c939080b7208402d407d9a7a1c9c395888716ae208452790d5107501de5ca8d3c80eb0e7c55d406d8a1a10843cf84290842229a035c34d06ed017648684a70a1a15d4064879f028d008623b802105b6134c06f85ae80b71494425404ba37a43740a8401f87960f3400f4035811e024c18e401f80da016c00f8721019e484200fc3c50002007c31786070de6041402d806d000a012c6fa806100d601742c0879f00ee0524026800500ba160495e888f10920abc258849709aa167c9cb85e30069017620184f10646073400d85648097007c082862f000a30a402d80610e0a4af4443882100d601f402e91bd00ee04b42da8d3d00961fb4588841500e901f6035806d00b6007c082862f00c24af444388210e0a181c0028c290b024f248d88d3d00961fb45888415242204b403ac8e316021a2c679406b803e01b4000862f0f4201da00fc01f00da01f403080750e0a016c1a18005257a221c410806b083e109c03b8149023e1e7c046858080d700146148413204e02140358515298101ae69e804b80962c4496b8b010d122c7200fc06d00fa018403a8705000a30a4000895f00b615f4043842700ee052408c812d000a0204108806b003e261a03bd21100d901d603b8074811b109c27881cd0c4e12b496480b6810313c4a09814e80fb00044af807500b601b4908866b0156083c391940f0d9a15f414b407580fa041403a407d80fa01d6002800101021c143db80751a79021ea3792108103000400287b715122ae41dc8ab480fb104c036805b0c0a01f4209805b00da48440968001257a221c410852b152901f61a1800500022aa455a904d110e208496b902915624b2455640778746271c4e282c11391016e02d9481028a04fc08287bb0c5e19641e2808680b7016c03687210c061eec1a187df242101d6000802a80b701b4000895f0f764ac42108061231a19ac90885310d9601d41d189b712d2261c4dc809900b501d6000939714fe1a5c5494061800a000455080050746273202cca71272d00fe05f8a9e800b0f34002403595ca1a2c641402b94fe1a2c54d40238d9601da00fc7271a7a221c3458821107500161e280048013190c3e540058012192400240098796001435080950012001400f802b00461c741a1825b0c06256c3e58091011e031c068820d006a16046ec88de806b008c00280090c060d0c1d59415265d00ae011871d06860004441850d00ce051402c401f800a1a84000866d0012008c1a180051106180c38e80c501c900160008005003e0884a07401f803e001400080e5041e503a00fc0050012008c1a192cb0a1a08b4078400580560d8c1e5807b0056018400280230012009435286a7073a1c741a1801f024e4dc41a1838b02ca052400c8055037d007e030802b004a001400f8023042253cc004839d0e3a0d0c1c5816525f6052400c809e803f0024011839d02a250bc60986a5122e) (ReplayFast.packedGroup 6 0xf2413a8ec301de42e2013cc5f0dfa212c1df808b10de104c85c80ff004e31ea043cc970182000462f8087263d027e007800118da1c4c62f85fd0dfa031c64e80a70d0e027c4fb40c78af6003c0008c6d18be185c06383c9078e1a6c0a58ec30112369424940c78e2617f400780010dfa27dc04f80c18d2a479204fc72902222d6a009c00f0002004c64e801118be020645b931e805b328421e80f0804f317c282868d0bfa03045ad40138026003c00080110d36031a009c00f01860044009801d992e000462f931f0206021a009c001192e317c6428c6d01aa4c7a008c0c30002185c08480110696004c1f2803507921a6c16680a701020332009c0110212003c00080c3192e321437e89f70e1a0074868802d2172004c64e868701da009c53b4013800214344fb8c97190a185c3088013020d00b600780010186325c4fb872901a1009e3f28c7a803b000400780c30022027c00e802d021a1bbc1e480f88023042400780010186325c00880eb073a1a9c98f800117f21cbc35280e306ba42e434d84ed002a033c013905081d7003c00080c3192e27dc3868c850dfa03ac64e868701da29dc4f0876b18f503ae000800f0186325c16a931f06ba42e44fb8011190a03ac083cc7b01da040e34a80f1802a2bba076c5a50e1a1bf453b40eb8a1a0054901920f01d611d42e78b6b033e46f43e0801b008101960e480648023003c00080c300221c74086809f98da325c642931f013e42e420b83a9020d027e6368c97263e10e42bf80f1016a084422781751ec100460078001018627dc6428c6d0b5212cc16a8c97263e15fc1ae8439217202d4076844f0d0e3f0c64e85d30a1e1bac081801123ee027a076c2d50dfa2ecc2098b5b0a66140407640eb802a03aa084c0c300ed03c605a8641084a050429c40c38cc2030c000800f194203c4a7c89f70e5203d698f80f518bd031e65080c7263d030e33080c3001e000464286fd19421a3498f84e101e20d2ca7c87c727664a8a078c001263e003c6508c85001e138434686fd01c32fe439792a281871984007800119421a3413f8721263e15fc061834b29f24cdca1489f7024a0464394853510e9030e000931f001e328406180c798be2fe439780f4818700040078ca10afe1a34390810d04fe1bf406385c10a6a030c070814681870d3c08c80c281c3042427c84db1b864a8a063c01b0ede1bdca1440c58dfa03145b48ac1172e2e3c20c8695018d031607086950189038657d8b1916621064281930301e103160628419033a338465f8cd70966140c07640c58dfa031439480e11679035620c80d481eb1a3445840e1847e0382043c4190dfa021c0898bb281ab17f42819303205203d4412882701aa2e5a089c729172d03b62fe80ec8223140c1ac849282171ca495140f1a05217f407840f58e1a10e42d4903681e3209441380d590aa0352070c5230dc21b8c796862281ab1bf430e86210e620d5c3bd4087818a3774371808710ad031637e920706b6148a060ca0106b60dd203ac3f1276a218201ac71d0221009e2098026805310041874011a4060044907877903de09aa013c1630c2e009c1a940198052006437e887f10aa00a491b80351616105c57d40298dfa00a45d98b30806b08fc30c8b7125822da2018d20308ee09f2014c6fd0e9a2ecc5c7402786d2030200cccd7082e341a007c617001e00c40148019004e031412f8035280201668cf9210806b185c0078031003200a4062825f00ea4844197805928b614c401a40758062185c00780c500ea1a5411c94a4818b00c4000843a818709fc99740c18e9a2d5a018c03100c21ca4000800f17ee1bf406083a3252629fa060c6fd2526261a053c71d07ca0822018d401001e030c01880a701e21c8c253890d028e0d3c0b2838b04fe0172053c0310bb6003c06183a10d2a029c3d98113133a2d34099849b0ec1029e00783a10d2a500430b94a5018a4e5c11a8b4d13ee016438480d50a1e01ce237871d062a096444f8191295e029c8de86a106de4cba02dd32f023250a2018c05b0186038432889f70e0a1d2c209890d027a129c2868723001e0e8434a92bd0182221c0eb855b00620d2c2b1807281c3003c1d080c5169a51a4443876507922d02063c7291765030e07080c301ce003c1d086950bb61bf40629397294a26744fb823503fe016498080f501d203543968707256a031a07ad1bf04ea118c4f08a26818f1e4c35082d88187030c02dc7b3001e016a061c0c301d21cb4070850d001e0e8434a94010dfa4e5c4fb80c510fa0e0469e80c710a61e4c36d90b90c3a53e435483f923ee104c5a08a2700ca0af409e9345092a00cc231844911d1031634a80c48187003c1d0869501c21bf498080c3272e529485c89f7047e03ac1e491bf1682289c23182bd267103ae28691f7241e042c0ca81d681c3039c00780e10422176c1d08695294a08fc4ce80eb03fe15fc6d840e1801e0384078c7b300b70e8434a950900b5038600783c907421a54070821d294a08fc07540e1a80203c438e810d0e6a143c07080f52171038630b80e081eb47dc2bf810881e3003c4fb92b3110e292c1d0407580ea29fa06fd0a903f90306393888710a216ec6948b5680ef185c3324041808201da043c827119501f618a871d01e901de1f98d4101be0612007c3cb284a00541e780010dfa)))) (q (q (ReplayFast.packedGroup 6 0x240b291aa803b185c008807700e201e4005803f2422083c007834315de4a041e28721000a182c2558f9d00c624b40268a9f011608ec62f87c1011e50d4627841b003900fe1a18230801701dc1e680770796003c03b8005007e4ecc03c872100e20d0c008861715de073c005806b193a08ec62f805102aa50a40379125009e023c02d408198be32745c9805b887e313a028c00f002201dc00293b30c2e073c0358c5f15de08ec64e872106860f14908812d00b6245c14180090036013402a808108aa1be42808051011f100c336408198be32745ba8b9300a30144627406b92fe020450b400980ee484439080088017003c01f80790e4201dc1a183c5051201ac11a800a80d70d0c908806b08d61d8a01fc0770796003c008807700f2001437e8aef0d2a0f1434c82d5194200fc439408b8de60d0c0b39415078102065558761154d01e600886170cd101c603b83cb00ee0f34045872300ee00141a1800f00f2020404783c5063e0b54577869500e214544e58a5318be2fe463d81330239023e11a87c70015020611a800f00ee00141e282d515de1a5405e4079801e01e40088081153e2bbc11d93d70d323272040c077242204b40078005078a0b54008808f153e2bbc34a823b0101023e0078077000a0f1416a921101161c8c1a180110c2e04fc28681452596156c2fd81cf153e026c577408b80ee0f3403b8005001e1bf45778695011e0b54045408f878a01da045cc85194a31b40ba92a68033006454f4087971a272a02dc72100b5020637e8a0110fa1b9c2fe88230a4e34aa03cc617002219b203bc011280101cea14905d0fa20e2406e816a80bb0f142af402d841e00b4a139365285100b61c4838700f212ea013cdf905423d1200ecf730542383200cc01912060fec703401985360a4414f8e148023000421d8010802f0d3413b8225045e005a009c85d10c10046000800f0022004c62f8019003a0bf45fc805d193a009c63d8505005a17b4761931f08321102016c00f0002004c62f80110032007417e8bf900ba1cbc01640278002009a02ecc5f0d521a6c64b8ca1263e106405540518dae034a013d1b108c64c7c20c8394803b0044007801318be006401386610039009e00089f70e52009c016c00f00023274650868d0dfa21f442992c7263d009e007800119421ca498f868d0dfa10640138abd18f5009e8d8922108c641bc85c4019801e00040098c5f18da0064016869b004e3272016c00f000200b464b8c6d0026317c0288c9d263e1c4c96392331481014600089f7001e00b464b8c6d0026317c0288c7b0b561c4c98f84390749014600780110002004c62f8019005a27dc3948c97263e0d740628051217100b6330801980ee003c0098019005a327201bc70f02ed00b6007800118be31b4013c503249a4c7a00cc00f1942009c5fc872f0031009e305872104fe0d2c2214019801e000407a80138022000400786170026243400c8c9d017e31ec0138661005a2fe486883c904d100b6000800f0e96104c02e85a307fe0e5485c82bd08c613c40548aee804f003c0098019005a327200cc0110026129c486857500020064330801500ba02ec1e481d708ce00da00cc01100261d2c20980010ca227dc2ba800f1942006464b85fd0e1a21944278fcf108249b49b6932d051e0f4c2cf83a68033003c0008ca10d1a004c008865113ee1ca4253850d0aea1bf4064931f016a043c85c40138022004c1a580190e3a0c541f283c7071250e425b8f9b07850066009800f000231b400886fd13ee1c3c0138c9700e60f1c577869500323274043800113ee1c3c000821f0b3e1cdc455885d14824c7a00cc001078e2bbc34a8c9713ee1ca463686fd0c2e4c7c00c84f101fa31ec9dc904680330004577869513ee1ca400c4073802600044fb8077004f003c636870f06961c8413f8a2f266e53ec1e983e309761bcc3058537193a104c0f5873880270044000800f0c2e2fe40098027062a020435386a501c613dc34d8073011625b405180a107a1022e85c8c970e5e0342040c01300ed009e63680270101021e0bb8c7a810300040454027800227dc6368c9717f2009c63d85ab0a0e4c7c04085db0312162c4179046810300044fb83cf15de411c3b2882c804f000464b8bf90e5e143c0138087010242e2043c00101a1009e4fb8c970dfa32843468027021642e426e931e8027003c5fc8c6d002209fc00986a9193a1a1c2ff808f001e000463d8507193a004435a86b3062a038c5fc809d09d6021c2ed81890d0e1cbc37e888106d6058c419859f082616342fa846301f5021e18a86b509d61acc04380e2813b000463d8507193a2fe437e90b9013a1dcc2ed409d98f611945fc83cf07662bba047c50f0b7a02742cb91f307a6060ca1c8463265e19d419d929d10d1004e007800118da004c045cc9d0d0e27dc38786fd13c229dc231859f0b5612fa009c00f000231b44fb870f00221bf43308013194231ec346817680e70c54287808f00e62282044c09104e1021e050896c810313c423b805103860f42013c50f13ee480c98f859f08720b92009c27f0e42182ca7d86f7002603742df84510f16165a009c60b04fe1c8425b82130709004600780010186325c0088013013e317c043802701023272013c00f0002317c64b85fd0c2e0f1c34d80891942009c39686e318f6) (ReplayFast.packedGroup 6 0x93c1e580030af2009400e80070002005403092bd01e64e5c4438697104203645408a8327562a1200ac00700020d0c1b28049145a2bbc62f8c4f13964b840108a53002a105404c91951d3d00560038001000a0d0c1e282d515de006c1b28049145a50e41c18015124a081c10b83da803b23c49058bc300fd000e001857c80372a9434b806a8007001c1a180030021005654f829914a5004e0038011002a0d0c1b2824f078a00141e58001002615ec33580490c5a006c97089b7009215ec00e940f070a24941e98a97130225f4918897a803718b433580490706006c010c5ad1881006e2bd801b003a24946148a9f00560afa00ed4330da223ea00dc03b0045004e1a183650c5200041a1801306c900561a1803d06c9004e039844320ba0072008c07b000d003e07b8c8e800f001ca00400d8de6181c39186330f4600ca003c00d002a001c331803f0096001e006801104a2001c049865f263e00a417790b918da137421c8013016e003c209811518bd004e17790b909ba01d464e400fa1720bbc347800d04a2024c04689f7001e042a003c00d079e006c008800d263e0944009857d00421c7418a83c7000e04342e38325005e537c17980a3008a0394071402f8e3a142c05980af09e60482010c65f0d6e197c4fb8605016e008420983c7005e4acc07492190f6500be2ed8c6d17f22f6c63d401d8f921be2009c01b001a197c0148251066e108c017918f241a02dc37a86ed003a0f4c00989f7062a0f1c03e8089096212a40e28487099617d200ec2090039004e936886b115631b40098c9c80531e4c64b401d870e0e2415581190162051a00dc00d079e006c008800d04a2024c10884f90afe136c102401b8022197c2bf85db263e00bc02880e7112e0b6439387b309c2221c44788211092179c52281ff026e2672008c0090ab10036008800d0012006c18a94010a820e8433182d90d220074328918705fa1ecc1f48031012a42e200ec01100121504a00866305b24c7c00e90b9075a197c44b401d8022003400485410742006ca00866305b21a4432f80290afa16dc074872d057d006e00880090a82500400d866305b1006e00883a1003a27da008c0112801005e9f580de8023004432f8017001a004400d83150ca2461c17e866307d22fe46508aef18be00c485c931f0d22137420a8b5b139604d42c88ce9104a204c3ab849f05be1b22018c5c309d6033ca3886cf038e1334256401b8022198c0068011002e01046508aef263e27dc348801b217213740189351021500c62ba806d0e95006e6508c9713ee2bbc29d85df00624d4462f870d0d2221fc44c810b14ee25243ab882709c6135c5ad893b127e272c0f086c7026a0c6400d40318aea017a00bc0110cc6004432f8b5b001a005c0188c6d18be140c64b8713263e15f421c89cb1456209440f8859105621842a28c9d02f605e405992631c7204047b040318022005c9a889f718da2bbc650869118be325c01b8c7b0e52140c98f857d087200c49df90b8806300d40188135139500d6a5a94dd008500c677486b70c0a11dc01882db029a041200bc0110cc6005c5ad40298e3a04340238034802f004432f800d1942004498f8c9718da1c4c21c80290e3a04345778701139600e41e48bf9067e011c85c84dd002e1cbc64b871319421a440488c9d017231ec30082bd0a0e4d6a00bc00d00224c7c636808d002e08d412b862d0c9a31ec096850705461f543e788051056519c22f4047805e108c03e84b1014a019201cc011006b0f440538035054e0232014c011051a0d9c636931f13ee32845778c9726061a4439487012546252453b887f09aa13740f085ab10b2217c85c802918f6108c4238c9c8037238c2d8400d803600341b84029860600e402387b120d5006e006804f0036198c0af401b8052003400d865f18761c1c0ce8c3f269a2b72027c01b0cc600346218029001a30fc00e8adc8037003400d404783a200e415d83d880533104006d401001a198c00485410051003600682d90051010e9f884a88053010c02740178a1e1c7430286a9002e1ddc1bc9263069e0d2c3198029008d01462c082111d86052c0ba8ed0809f2a7c0068ca1009700242744043851a5002006c00d01ce3214006d401001a010c34883a0808700fc02187070cbe1e4a021c4e10e4e4a84446403f80121502006c00d0022197c06d8b5b192e1c04270803f0e021384070403f806a099495186c50dc21b649dd40118012323a006c009191e197c0048c8f09c2003401f800f8e022d6a006c6c30d2200345758b3d16621814007801102621694571403f807e3292020c2d5035a4ecc1a58605259100fe270810a80232cf45988011163100be05a8097049653c200ec691272d006e0048c38802316a4007c5e3115e4db2005c01b005e059428c80410ce10026007894100ee0f3403b83cb001601e4390807100ee0d0c008800f0c2e00fc1e29281001208d400e8043009e015c04085150b7250bc8de80ad0ae5010e390834304c2019c045932e803b01dc1a1831f001e00141e2860b1f3a022c1de87c100860a949fa80868013003c0088077068601c403c800b007e2bbc9409211003a0024026805500962a7c5c98c9d0476016c62f404b86860f14390853d0b724b24a17805d0caa012a004c07900ee0d0c038800b007e484410789770292)) (q (ReplayFast.packedGroup 3 0xa7c01381811395003600787230686000428692cb028a41540064017801e0004029824f001a0a12007c34300020d94127825b001a0c42001c003001e002200ac0011be9004e1e6892c801f001c1a186030e42192422140098012001c000800e8007001c1e68003000e0d8c00180070022004c000801512b251bc3174015879653cc00f8001028a2564041862f0a624fc400a80211396325ca368c6c802b2a8c5598aab01ae0212009c0070022000c3dd801f000a0f2c1a18001005a2564377862f12be109c2be866b00b21d4c08c801309e223c40a781e9002e483ca094013842201a2001c013000e0d0c008836504b6) (q (ReplayFast.packedGroup 2 0x231c4a083a311dd001621d8003800a000c39180070686002432e860311060a1490880130029001600380010022000c00b801f000a0f14007872306864324005838b070e059c87080188017001c0018011002e0f14002800b001e000486483cb003e2bbc1e69289001a083c0a48287009a0c141038dcb153e) (ReplayFast.packedGroup 0 0x50002000c06540058726000e00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34329 : (runProg 6 (evenMask 217) (s34329,get4 s34329 0) p34329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h76 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s34329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R Z4890 u76 76),Z773,Z773⟩,⟨(R u65 Z1692 65),Z5539,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z190 u100 100),Z3841,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z958,(R Z5061 u100 100),Z958,Z958⟩,⟨Z1920,(R (R Z5633 u32 32) u96 96),Z1920,Z1920⟩,⟨Z2764,Z6939,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4262 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5741 u124 124),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7206,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4767 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,Z5391,Z1386,Z1386⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5855 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3422,Z7597,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4934,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5577,Z1746,Z1746⟩,⟨(R Z2584 u52 52),Z6824,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,⟨(R u28 Z987 28),(R (R Z5126 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1951,Z1951⟩,⟨(R u119 Z2856 119),(R Z7018 u44 44),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u65 Z424 65),Z4420,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,Z5292,Z1205,Z1205⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7299,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,(R Z4791 u76 76),Z647,Z647⟩,⟨(R u28 Z1410 28),(R (R Z5434 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2402,Z6043,Z2402,Z2402⟩,⟨Z3469,(R Z7701 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R (R Z4980 u32 32) u96 96),Z884,Z884⟩,⟨Z1788,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),Z1788,Z1788⟩,⟨(R u116 Z2642 116),Z6884,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3996 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5206 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5679 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2877 119),(R Z7064 u44 44),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z484,(R (R (R Z4464 u32 32) u96 96) u124 124),Z484,Z484⟩,⟨(R u57 Z1248 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5800 u124 124),Z2207,Z2207⟩,⟨(R u119 Z3255 119),(R Z7384 u44 44),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u94 Z684 94),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1487,Z5467,Z1487,Z1487⟩,⟨Z2432,Z6611,Z2432,Z2432⟩,⟨Z3531,(R Z7823 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z914,Z5013,Z914,Z914⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5616 u32 32) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2699 116),Z6911,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1095,(R (R Z5237 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2047,(R (R Z5707 u100 100) u124 124),Z2047,Z2047⟩,⟨(R u57 Z2942 57),Z7140,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z518,(R Z4716 u124 124),Z518,Z518⟩,⟨(R u94 Z1320 94),(R Z5353 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2232,(R Z5826 u124 124),Z2232,Z2232⟩,⟨Z3355,(R Z7470 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z4862 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R Z5506 u124 124),Z1579,Z1579⟩,⟨Z2463,Z6739,Z2463,Z2463⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R (R Z4896 u76 76) u124 124),Z788,Z788⟩,⟨(R u65 Z1700 65),Z5547,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z968,Z5072,Z968,Z968⟩,⟨Z1924,(R (R Z5638 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6954,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4276,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5265,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2100 57),Z5746,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z7260,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R (R Z4772 u76 76) u100 100),Z609,Z609⟩,⟨(R Z1390 u92 92),Z5404,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2316 u46 46),Z5859,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3428,Z7607,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4944,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5583,Z1758,Z1758⟩,⟨(R u116 Z2590 116),(R Z6835 u44 44),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1002,Z5156,Z1002,Z1002⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5657 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 Z2862 119),Z7038,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4434 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,Z5300,Z1220,Z1220⟩,⟨(R Z2161 u46 46),Z5780,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7303 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z652,(R Z4807 u76 76),Z652,Z652⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2407,Z6209,Z2407,Z2407⟩,⟨Z3491,(R Z7727 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z892,(R (R Z4984 u32 32) u96 96),Z892,Z892⟩,⟨Z1805,(R (R Z5603 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u119 (R u116 Z2646 116) 119),Z6888,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4008 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,Z5214,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R Z5686 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z7074,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4540,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z5806,Z2216,Z2216⟩,⟨Z3318,(R Z7419 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5472,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z5033,Z924,Z924⟩,⟨Z1894,(R (R Z5621 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z6920,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),Z4112,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1104 94),(R (R Z5242 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2055,Z5714,Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R Z7154 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4738 u32 32) u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1346 28),(R (R Z5361 u100 100) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,Z5832,Z2236,Z2236⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4870 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1597,(R (R Z5510 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2485,Z6755,Z2485,Z2485⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4901 u76 76) u124 124),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1706,Z5560,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6801,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R (R Z5642 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u62 Z2787 62),(R Z6978 u44 44),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4318 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5273,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5752 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z7267,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z629,(R Z4778 u76 76),Z629,Z629⟩,⟨(R u28 Z1396 28),Z5412,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2334,(R Z5864 u124 124),Z2334,Z2334⟩,⟨Z3446,Z7652,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z4953 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R Z6852 u44 44),Z2613,Z2613⟩⟩,⟨⟨Z298,(R Z3927 u100 100),Z298,Z298⟩,⟨(R u116 Z1009 116),Z5171,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5663 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u119 Z2866 119),Z7048,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z452,(R (R Z4448 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1230 u96 96),(R Z5305 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,(R Z5784 u124 124),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z7328 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z663,(R (R (R Z4813 u32 32) u76 76) u96 96),Z663,Z663⟩,⟨(R Z1469 u30 30),(R (R Z5442 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2423,(R Z6335 u44 44),Z2423,Z2423⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,(R (R Z4988 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1816 u100 100),(R (R Z5607 u32 32) u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2651 119),Z6893,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4024 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1074,(R (R Z5222 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5696 u100 100) u124 124),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u116 Z2923 116),(R Z7078 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4584 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1279 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,(R Z5812 u124 124),Z2221,Z2221⟩,⟨Z3323,Z7453,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5493,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2446,Z6723,Z2446,Z2446⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨Z941,Z5048,Z941,Z941⟩,⟨Z1900,(R (R Z5625 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2729,Z6925,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z341 7),Z4168,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1119 94),(R (R Z5246 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2070,(R Z5723 u124 124),Z2070,Z2070⟩,⟨(R u121 Z2957 121),(R Z7167 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R Z4748 u76 76),Z545,Z545⟩,⟨Z1355,(R Z5371 u124 124),Z1355,Z1355⟩,⟨Z2240,Z5836,Z2240,Z2240⟩,⟨Z3384,(R Z7508 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4876 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6760 u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z4921,Z811,Z811⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨Z2570,Z6811,Z2570,Z2570⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u28 Z978 28),(R (R Z5121 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1943,(R (R Z5646 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u119 Z2852 119),Z7004,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,(R Z5283 u124 124),Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5766 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3055 121),(R Z7287 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z638,(R Z4783 u76 76),Z638,Z638⟩,⟨(R u28 Z1403 28),Z5430,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5872 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3452,Z7662,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,Z4969,Z875,Z875⟩,⟨Z1773,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1773,Z1773⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6865 u44 44),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3984 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,Z5189,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2873 119),Z7059,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z461,(R (R Z4460 u32 32) u96 96),Z461,Z461⟩,⟨(R Z1234 u96 96),(R Z5310 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5793,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7362,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4827 u32 32) u76 76) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1474 94),(R (R Z5452 u100 100) u124 124),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2428,Z6581,Z2428,Z2428⟩,⟨Z3517,(R Z7791 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z909,(R Z4996 u100 100),Z909,Z909⟩,⟨Z1825,(R (R Z5612 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u119 Z2658 119),(R Z6897 u44 44),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5232,Z1079,Z1079⟩,⟨Z2038,(R Z5702 u100 100),Z2038,Z2038⟩,⟨(R u57 Z2938 57),(R Z7114 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z503,Z4698,Z503,Z503⟩,⟨(R u28 Z1291 28),(R (R Z5349 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2225,Z5817,Z2225,Z2225⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z4853 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),Z5502,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2451,Z6731,Z2451,Z2451⟩,Z3570⟩⟩,⟨⟨⟨Z166,Z3835,Z166,Z166⟩,⟨Z947,(R Z5052 u124 124),Z947,Z947⟩,⟨Z1908,(R (R Z5629 u32 32) u96 96),Z1908,Z1908⟩,⟨Z2744,Z6933,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z361 71),Z4240,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5255 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R Z5736 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7193,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4756 u76 76) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1379,Z5382,Z1379,Z1379⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5848 u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4886 u76 76),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6779,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u32 32),(R Z4891 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1694 65),Z5541,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z6789 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3854,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z961,Z5063,Z961,Z961⟩,⟨Z1921,(R (R Z5634 u32 32) u96 96),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),Z6940,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4264 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5742,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7223 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4769 u76 76),Z599,Z599⟩,⟨Z1387,Z5393,Z1387,Z1387⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨Z3424,Z7598,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4935 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5579 u124 124),Z1755,Z1755⟩,⟨Z2585,Z6831,Z2585,Z2585⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z997,(R (R Z5136 u100 100) u124 124),Z997,Z997⟩,⟨Z1954,(R (R Z5651 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u119 Z2858 119),(R Z7027 u44 44),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u32 32),Z5295,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,(R Z5777 u124 124),Z2145,Z2145⟩,⟨(R u121 Z3060 121),Z7300,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z649,(R Z4793 u76 76),Z649,Z649⟩,⟨(R u28 Z1414 28),(R (R Z5435 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2403,Z6067,Z2403,Z2403⟩,⟨Z3471,Z7705,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z885,(R (R Z4981 u32 32) u96 96),Z885,Z885⟩,⟨Z1790,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1790,Z1790⟩,⟨(R u116 Z2643 116),Z6885,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,(R (R Z5209 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R Z5680 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨Z485,(R (R Z4466 u32 32) u96 96),Z485,Z485⟩,⟨(R u121 Z1265 121),Z5330,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),Z5802,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u119 Z3257 119),(R Z7392 u44 44),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u94 Z686 94),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1499 u125 125),Z5468,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2433,(R Z6675 u44 44),Z2433,Z2433⟩,⟨Z3534,(R Z7827 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5015,Z915,Z915⟩,⟨Z1871,(R (R Z5617 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u116 Z2705 116),Z6912,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1098 u30 30),(R (R Z5239 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2049,Z5711,Z2049,Z2049⟩,⟨(R u57 Z2943 57),(R Z7141 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z519,(R Z4734 u76 76),Z519,Z519⟩,⟨(R u94 Z1331 94),(R Z5354 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2233,Z5829,Z2233,Z2233⟩,⟨Z3357,(R Z7475 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4866 u76 76) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z5507,Z1591,Z1591⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6743,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,(R Z4897 u76 76),Z799,Z799⟩,⟨(R u65 Z1701 65),(R Z5549 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6795,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R Z5075 u32 32) u96 96),Z969,Z969⟩,⟨Z1925,(R (R Z5639 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u62 Z2781 62),(R Z6955 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4284,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5266 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),Z5747,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),(R Z7261 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4773 u76 76),Z615,Z615⟩,⟨(R Z1391 u92 92),(R Z5406 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2318 u46 46),(R Z5860 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3430,Z7613,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z5584 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,Z6848,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨(R u116 Z1003 116),(R Z5163 u124 124),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1973 u118 118),(R Z5658 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2863 119),Z7041,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z436,(R (R Z4438 u32 32) u96 96),Z436,Z436⟩,⟨Z1221,(R Z5301 u124 124),Z1221,Z1221⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5781 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7308,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z653,(R Z4810 u76 76),Z653,Z653⟩,⟨Z1458,(R (R Z5439 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2413,Z6313,Z2413,Z2413⟩,⟨Z3495,Z7769,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,(R (R Z4985 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1813 u100 100),(R (R Z5604 u32 32) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2647 116),Z6889,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4010 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,Z5215,Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R (R Z5691 u100 100) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 (R u116 Z2910 116) 119),Z7075,(R u119 (R u116 Z2910 116) 119),(R u119 (R u116 Z2910 116) 119)⟩⟩,⟨⟨(R Z489 u76 76),Z4544,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1274 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨Z3319,(R Z7430 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z4836 u32 32) u76 76) u96 96) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5476,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2438,Z6717,Z2438,Z2438⟩,Z3548⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z935,(R Z5034 u124 124),Z935,Z935⟩,⟨Z1897,(R (R Z5622 u32 32) u96 96),Z1897,Z1897⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z6921,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4116 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1107 94),(R (R Z5243 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2058,(R Z5715 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2948 57),Z7158,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4742 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1347 28),Z5363,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,(R Z5833 u124 124),Z2237,Z2237⟩,⟨Z3375,Z7492,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z4872 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,(R (R Z5511 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),(R (R Z4903 u76 76) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z6802 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R (R Z5116 u32 32) u96 96),Z973,Z973⟩,⟨Z1934,(R (R Z5643 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z6987,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4320 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5274,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2119 121),Z5756,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7273,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R Z4780 u76 76),Z631,Z631⟩,⟨(R u28 Z1397 28),(R Z5413 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2336,(R Z5868 u124 124),Z2336,Z2336⟩,⟨Z3447,Z7655,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z4960,Z859,Z859⟩,⟨Z1763,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1763,Z1763⟩,⟨Z2629,Z6857,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),(R Z3974 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1012 116),(R Z5185 u124 124),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1977,(R Z5664 u100 100),Z1977,Z1977⟩,⟨(R u119 Z2868 119),(R Z7049 u44 44),(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z453,(R (R Z4454 u32 32) u96 96),Z453,Z453⟩,⟨Z1231,Z5307,Z1231,Z1231⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5786 u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7337,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4816 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),(R Z5444 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,Z6457,Z2425,Z2425⟩,⟨Z3503,(R Z7778 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,(R (R (R Z4989 u32 32) u96 96) u124 124),Z904,Z904⟩,⟨Z1817,(R (R Z5608 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u119 Z2652 119),Z6894,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4036 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1075,Z5227,Z1075,Z1075⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5697 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2933 57),(R Z7091 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,Z4640,Z493,Z493⟩,⟨(R u121 Z1280 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R Z5814 u124 124),Z2222,Z2222⟩,⟨Z3325,Z7454,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R Z4849 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5497 u124 124),Z1553,Z1553⟩,⟨Z2448,Z6725,Z2448,Z2448⟩,Z3566⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,⟨Z942,(R Z5049 u124 124),Z942,Z942⟩,⟨Z1902,(R (R Z5626 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2738,Z6926,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z4172,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R Z5247 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2071,Z5728,Z2071,Z2071⟩,⟨(R u121 Z2961 121),Z7173,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R (R Z4749 u76 76) u124 124),Z547,Z547⟩,⟨Z1358,Z5374,Z1358,Z1358⟩,⟨Z2241,(R Z5837 u124 124),Z2241,Z2241⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4880 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1603 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6761,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4924 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5574,Z1729,Z1729⟩,⟨Z2579,Z6813,Z2579,Z2579⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u28 Z981 28),(R (R Z5123 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1945 u46 46),(R (R Z5647 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u119 Z2853 119),(R Z7005 u44 44),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,Z5286,Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3056 121),Z7294,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z641,(R Z4785 u76 76),Z641,Z641⟩,⟨(R u28 Z1404 28),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6029,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3454,Z7668,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R Z4977 u124 124),Z877,Z877⟩,⟨Z1779,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1779,Z1779⟩,⟨(R Z2637 u52 52),Z6869,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3986 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1027,(R (R Z5195 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R Z5672 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2874 119),Z7060,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z466,(R (R (R Z4461 u32 32) u96 96) u124 124),Z466,Z466⟩,⟨Z1235,Z5311,Z1235,Z1235⟩,⟨Z2189,(R Z5794 u124 124),Z2189,Z2189⟩,⟨(R Z3234 u64 64),(R Z7366 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z679,(R (R (R Z4828 u32 32) u76 76) u96 96),Z679,Z679⟩,⟨(R u94 Z1475 94),Z5454,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2429,(R Z6585 u44 44),Z2429,Z2429⟩,⟨Z3519,(R Z7799 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,(R Z4997 u100 100),Z910,Z910⟩,⟨Z1831,(R (R Z5613 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2659,Z6898,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4058,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1080,Z5234,Z1080,Z1080⟩,⟨Z2041,(R (R Z5703 u100 100) u124 124),Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z7124 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4700,Z514,Z514⟩,⟨(R u28 Z1302 28),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2226,Z5820,Z2226,Z2226⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4856 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1575 u32 32),Z5503,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2452,Z6732,Z2452,Z2452⟩,Z3586⟩⟩,⟨⟨⟨Z179,Z3837,Z179,Z179⟩,⟨Z948,(R Z5054 u124 124),Z948,Z948⟩,⟨Z1911,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1911,Z1911⟩,⟨(R u119 Z2757 119),Z6934,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4242,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5256 u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),Z5738,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7198 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4759 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1381,Z5383,Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5850 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3410,(R Z7535 u44 44),Z3410,Z3410⟩⟩,⟨⟨Z759,(R (R Z4887 u76 76) u124 124),Z759,Z759⟩,⟨(R u1 Z1666 1),(R (R Z5520 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6784,Z2507,Z2507⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R (R Z4892 u76 76) u124 124),Z780,Z780⟩,⟨(R u65 Z1695 65),Z5543,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6790,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3858,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z964,Z5064,Z964,Z964⟩,⟨Z1922,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1922,Z1922⟩,⟨(R u62 Z2774 62),Z6941,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4272,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7257,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z602,(R Z4770 u76 76),Z602,Z602⟩,⟨(R Z1388 u92 92),Z5396,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z5857,Z2310,Z2310⟩,⟨Z3425,(R Z7601 u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4939 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5581,Z1756,Z1756⟩,⟨(R Z2586 u52 52),Z6832,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z999,(R Z5146 u124 124),Z999,Z999⟩,⟨Z1957,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1957,Z1957⟩,⟨(R u119 Z2859 119),(R Z7031 u44 44),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,(R Z5296 u124 124),Z1209,Z1209⟩,⟨(R (R Z2157 u44 44) u46 46),Z5778,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3069 u124 124),Z7301,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z650,(R (R (R Z4800 u32 32) u76 76) u96 96),Z650,Z650⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5436 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2404,(R Z6155 u44 44),Z2404,Z2404⟩,⟨Z3472,Z7707,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R Z4982 u32 32) u96 96),Z887,Z887⟩,⟨Z1791,(R (R Z5600 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u119 (R u116 Z2644 116) 119),Z6886,(R u119 (R u116 Z2644 116) 119),(R u119 (R u116 Z2644 116) 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z5211,Z1058,Z1058⟩,⟨(R u71 Z2012 71),(R Z5681 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z7070,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4468 u32 32) u96 96),Z486,Z486⟩,⟨(R u121 Z1268 121),Z5332,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u44 44),Z5804,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7400,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z689,(R (R (R Z4833 u32 32) u76 76) u96 96),Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5470,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2434,Z6713,Z2434,Z2434⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5019 u124 124),Z917,Z917⟩,⟨Z1879,(R (R Z5619 u32 32) u96 96),Z1879,Z1879⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6918,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨(R Z1101 u30 30),(R (R Z5240 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,Z5712,Z2052,Z2052⟩,⟨(R u57 Z2944 57),Z7142,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z535,(R Z4736 u76 76),Z535,Z535⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5358 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2234,(R Z5830 u124 124),Z2234,Z2234⟩,⟨Z3359,(R Z7479 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),(R Z4868 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,(R Z5508 u124 124),Z1592,Z1592⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6744 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4898 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1703 65),Z5550,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6798,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z970,(R (R Z5089 u32 32) u96 96),Z970,Z970⟩,⟨Z1928,(R (R Z5640 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z6975,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z386,Z4292,Z386,Z386⟩,⟨(R u71 Z1169 71),Z5267,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z5748 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z7265,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,(R Z4776 u76 76),Z620,Z620⟩,⟨(R Z1392 u92 92),Z5408,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2320 u46 46),(R Z5862 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,(R Z7627 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R Z5586 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2602 116),Z6849,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨(R u116 Z1006 116),Z5164,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5659 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 Z2864 119),Z7044,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z440,(R (R Z4440 u32 32) u96 96),Z440,Z440⟩,⟨Z1227,Z5302,Z1227,Z1227⟩,⟨Z2166,Z5782,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7309,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4811 u76 76) u124 124),Z654,Z654⟩,⟨Z1461,(R (R Z5440 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2415,Z6315,Z2415,Z2415⟩,⟨Z3498,Z7771,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R (R Z4986 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1814 u100 100),(R (R Z5605 u32 32) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2648 116),Z6890,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4012 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,Z5216,Z1072,Z1072⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5692 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 (R u116 Z2911 116) 119),Z7076,(R u119 (R u116 Z2911 116) 119),(R u119 (R u116 Z2911 116) 119)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4548 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R Z5809 u124 124),Z2219,Z2219⟩,⟨Z3321,Z7436,Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R (R Z4837 u32 32) u76 76) u96 96),Z705,Z705⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5479 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2439,Z6719,Z2439,Z2439⟩,Z3550⟩⟩,⟨⟨⟨Z155,Z3826,Z155,Z155⟩,⟨Z938,Z5044,Z938,Z938⟩,⟨Z1898,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1898,Z1898⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z6923,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),Z4128,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1110 94),(R (R Z5244 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2059,Z5716,Z2059,Z2059⟩,⟨(R u121 Z2955 121),(R Z7159 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4745 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1349 28),Z5367,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,Z5834,Z2238,Z2238⟩,⟨Z3378,(R Z7497 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4874 u76 76) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2489,Z6757,Z2489,Z2489⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z4908 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1723,(R Z5564 u124 124),Z1723,Z1723⟩,⟨Z2556,Z6807,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5117 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,(R (R Z5644 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z6988 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4364 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5275 u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2121 121),(R Z5759 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),(R Z7274 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R Z4781 u76 76),Z632,Z632⟩,⟨(R u28 Z1398 28),Z5414,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5869 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,(R Z7656 u44 44),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z864,Z4965,Z864,Z864⟩,⟨(R Z1764 u100 100),(R (R (R Z5590 u32 32) u96 96) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2633,Z6858,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),(R Z3976 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 Z1015 116),Z5186,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1981 7),(R Z5666 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2869 119),Z7055,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z456,(R (R Z4456 u32 32) u96 96),Z456,Z456⟩,⟨(R Z1232 u96 96),(R Z5308 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5788 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3211,(R Z7339 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4824 u76 76) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),(R Z5445 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2426,(R Z6477 u44 44),Z2426,Z2426⟩,⟨Z3505,(R Z7783 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,(R (R Z4990 u32 32) u96 96),Z905,Z905⟩,⟨Z1819,(R (R Z5609 u32 32) u96 96),Z1819,Z1819⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4044 u76 76) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z2030,(R Z5699 u100 100),Z2030,Z2030⟩,⟨(R u57 Z2935 57),(R Z7103 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z499,(R Z4644 u124 124),Z499,Z499⟩,⟨Z1288,(R (R Z5347 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2223,Z5815,Z2223,Z2223⟩,⟨Z3326,Z7456,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4850 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z5498,Z1566,Z1566⟩,⟨Z2449,Z6726,Z2449,Z2449⟩,Z3568⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z943,Z5050,Z943,Z943⟩,⟨Z1903,(R (R Z5627 u32 32) u96 96),Z1903,Z1903⟩,⟨(R Z2740 u55 55),Z6927,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4204 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R Z5252 u100 100),Z1129,Z1129⟩,⟨Z2072,(R Z5730 u124 124),Z2072,Z2072⟩,⟨(R u121 Z2962 121),Z7176,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4754 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1359,Z5376,Z1359,Z1359⟩,⟨Z2269,Z5840,Z2269,Z2269⟩,⟨Z3386,Z7517,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4881 u76 76) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u96 96),(R (R Z5517 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6764,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4925 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5575 u124 124),Z1743,Z1743⟩,⟨(R Z2581 u52 52),(R Z6814 u44 44),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z982,(R (R Z5124 u32 32) u96 96),Z982,Z982⟩,⟨(R Z1949 u46 46),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u119 Z2854 119),Z7006,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4408,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),Z5288,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5772 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),Z7295,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z644,(R (R (R Z4786 u32 32) u76 76) u96 96),Z644,Z644⟩,⟨(R u28 Z1408 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2347 u125 125),Z6031,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7682 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z879,Z4978,Z879,Z879⟩,⟨Z1782,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1782,Z1782⟩,⟨(R Z2639 u55 55),(R Z6874 u44 44),(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3988 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1032,Z5202,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5673 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2875 119),Z7061,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z473,(R (R (R Z4462 u32 32) u96 96) u124 124),Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5312 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z5796,Z2200,Z2200⟩,⟨(R (R Z3235 u55 55) u64 64),Z7367,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4829 u32 32) u76 76) u96 96),Z680,Z680⟩,⟨(R u94 Z1476 94),Z5458,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2430,(R Z6587 u44 44),Z2430,Z2430⟩,⟨Z3521,(R Z7808 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,(R (R Z5000 u100 100) u124 124),Z911,Z911⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5614 u32 32) u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2693 116),Z6901,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1082,Z1082⟩,⟨Z2042,(R Z5704 u100 100),Z2042,Z2042⟩,⟨(R u57 Z2940 57),Z7137,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,Z4710,Z515,Z515⟩,⟨(R Z1313 u30 30),(R (R Z5351 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2228,(R Z5821 u124 124),Z2228,Z2228⟩,⟨Z3352,(R Z7464 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4857 u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1576 u32 32),(R Z5504 u124 124),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2453,Z6733,Z2453,Z2453⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3839,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z950,(R Z5056 u124 124),Z950,Z950⟩,⟨Z1914,(R (R Z5631 u32 32) u96 96),Z1914,Z1914⟩,⟨(R u119 Z2758 119),Z6937,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4244,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5257 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),Z5739,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7199,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4761 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1384,Z5389,Z1384,Z1384⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5851,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3413,Z7539,Z3413,Z3413⟩⟩,⟨⟨Z769,(R Z4888 u76 76),Z769,Z769⟩,⟨(R u1 Z1672 1),(R Z5521 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),(R Z4893 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),Z5545,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z966,(R Z5071 u124 124),Z966,Z966⟩,⟨Z1923,(R (R Z5637 u32 32) u96 96),Z1923,Z1923⟩,⟨(R u62 Z2777 62),(R Z6942 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4274,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5264,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5745 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,(R (R (R Z4771 u32 32) u76 76) u96 96),Z605,Z605⟩,⟨(R Z1389 u92 92),Z5402,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,(R Z5858 u124 124),Z2313,Z2313⟩,⟨Z3427,Z7605,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4941,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z5582 u124 124),Z1757,Z1757⟩,⟨(R u116 Z2589 116),Z6834,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u116 Z1000 116),(R Z5155 u124 124),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1963,(R Z5655 u100 100),Z1963,Z1963⟩,⟨(R u119 Z2860 119),Z7037,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4428 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,Z5299,Z1215,Z1215⟩,⟨(R (R Z2159 u44 44) u46 46),Z5779,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7302,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z651,(R Z4802 u76 76),Z651,Z651⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5437 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2405,Z6175,Z2405,Z2405⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z888,(R (R Z4983 u32 32) u96 96),Z888,Z888⟩,⟨Z1802,(R (R Z5602 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u119 (R u116 Z2645 116) 119),Z6887,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4000 u32 32) u76 76) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1062,Z5212,Z1062,Z1062⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5685 u100 100) u124 124),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z7073,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4532,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),(R Z5805 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3317,(R Z7407 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z692 94),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5471 u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2435,Z6715,Z2435,Z2435⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,(R Z5027 u124 124),Z921,Z921⟩,⟨Z1893,(R (R Z5620 u32 32) u96 96),Z1893,Z1893⟩,⟨(R (R u116 Z2714 116) u124 124),Z6919,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),Z4108,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z5241 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2053,Z5713,Z2053,Z2053⟩,⟨(R u57 Z2945 57),(R Z7148 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z538,(R Z4737 u76 76),Z538,Z538⟩,⟨Z1341,(R Z5359 u100 100),Z1341,Z1341⟩,⟨Z2235,Z5831,Z2235,Z2235⟩,⟨Z3372,(R Z7483 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R Z4869 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1595,Z1595⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6749,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R (R Z4899 u76 76) u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5557 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6799,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,(R Z5113 u124 124),Z971,Z971⟩,⟨Z1930,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1930,Z1930⟩,⟨(R u62 Z2786 62),Z6976,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z387,Z4300,Z387,Z387⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5271,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2115 121),(R Z5750 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z7266,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,(R Z4777 u76 76),Z625,Z625⟩,⟨Z1393,(R Z5410 u124 124),Z1393,Z1393⟩,⟨Z2332,Z5863,Z2332,Z2332⟩,⟨Z3445,(R Z7639 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4951,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),(R (R (R Z5587 u32 32) u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6851,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨Z1008,(R Z5170 u124 124),Z1008,Z1008⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5661 u100 100) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u119 Z2865 119),Z7046,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z441,(R (R Z4442 u32 32) u96 96),Z441,Z441⟩,⟨(R Z1229 u96 96),Z5304,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2171,Z5783,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7316 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,(R Z4812 u76 76),Z657,Z657⟩,⟨Z1464,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1464,Z1464⟩,⟨Z2417,(R Z6333 u44 44),Z2417,Z2417⟩,⟨Z3500,(R Z7772 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R (R Z4987 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1815 u100 100),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2649 116),Z6892,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4020 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1073,(R Z5220 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2021 71),(R Z5694 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2914 119),Z7077,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z491,Z4580,Z491,Z491⟩,⟨(R u121 Z1277 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z5810,Z2220,Z2220⟩,⟨Z3322,(R Z7440 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4838 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5480,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2440,Z6720,Z2440,Z2440⟩,Z3563⟩⟩,⟨⟨⟨Z156,Z3827,Z156,Z156⟩,⟨Z940,(R Z5045 u124 124),Z940,Z940⟩,⟨Z1899,(R (R Z5624 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2719,Z6924,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4140 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1116 94),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2064,Z5717,Z2064,Z2064⟩,⟨(R u121 Z2956 121),(R Z7163 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4747 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1352,Z5369,Z1352,Z1352⟩,⟨Z2239,(R Z5835 u124 124),Z2239,Z2239⟩,⟨Z3382,Z7507,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R Z4875 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2498,Z6759,Z2498,Z2498⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4919 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1724,Z5565,Z1724,Z1724⟩,⟨Z2560,Z6810,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z976,(R (R Z5120 u32 32) u96 96),Z976,Z976⟩,⟨Z1940,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1940,Z1940⟩,⟨(R u62 Z2792 62),Z7001,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z410,(R (R Z4372 u32 32) u96 96),Z410,Z410⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5765,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7278,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,(R (R Z4782 u76 76) u124 124),Z635,Z635⟩,⟨(R u28 Z1402 28),(R Z5417 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5871 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3451,Z7660,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R (R Z4966 u32 32) u96 96),Z873,Z873⟩,⟨Z1765,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1765,Z1765⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6859 u44 44),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3979 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1017 u92 92),(R Z5188 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),(R Z5668 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2872 119),Z7056,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z459,(R (R Z4458 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1233 u96 96),Z5309,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5790,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7349 u44 44),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),(R Z5449 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2427,(R Z6517 u44 44),Z2427,Z2427⟩,⟨Z3506,(R Z7787 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R Z4993 u100 100),Z906,Z906⟩,⟨Z1822,(R (R Z5611 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u119 Z2657 119),Z6896,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4048 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z5231,Z1077,Z1077⟩,⟨Z2036,(R (R Z5700 u100 100) u124 124),Z2036,Z2036⟩,⟨(R u57 Z2936 57),Z7113,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z500,(R Z4668 u124 124),Z500,Z500⟩,⟨(R u28 Z1290 28),(R (R Z5348 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,(R Z5816 u124 124),Z2224,Z2224⟩,⟨Z3335,(R Z7457 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R Z4852 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,Z5500,Z1568,Z1568⟩,⟨Z2450,(R Z6727 u44 44),Z2450,Z2450⟩,Z3569⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,⟨Z945,Z5051,Z945,Z945⟩,⟨Z1905,(R (R Z5628 u32 32) u96 96),Z1905,Z1905⟩,⟨(R Z2741 u55 55),(R Z6928 u44 44),(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u7 Z344 7),Z4232,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5254 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5732,Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R Z7184 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,(R (R (R Z4755 u32 32) u76 76) u96 96),Z551,Z551⟩,⟨Z1378,(R Z5380 u124 124),Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u124 124),Z5842,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3388,(R Z7518 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z754,(R Z4882 u76 76),Z754,Z754⟩,⟨Z1605,(R (R Z5518 u32 32) u96 96),Z1605,Z1605⟩,⟨(R Z2505 u128 128),(R Z6775 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨(R Z2582 u52 52),Z6818,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨(R u28 Z984 28),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1950 u46 46),(R (R Z5649 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u119 Z2855 119),(R Z7012 u44 44),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1204 u32 32),Z5289,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2131,Z5775,Z2131,Z2131⟩,⟨(R u121 Z3058 121),Z7298,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z646,(R Z4790 u76 76),Z646,Z646⟩,⟨(R u28 Z1409 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2401,Z6041,Z2401,Z2401⟩,⟨Z3458,Z7697,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R (R (R Z4979 u32 32) u96 96) u100 100),Z882,Z882⟩,⟨Z1787,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1787,Z1787⟩,⟨(R u119 (R u116 Z2640 116) 119),(R Z6878 u44 44),(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3992 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z5204,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z5678 u100 100) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2876 119),Z7062,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z476,(R (R (R Z4463 u32 32) u96 96) u124 124),Z476,Z476⟩,⟨(R u57 Z1242 57),(R (R Z5314 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z5799,Z2206,Z2206⟩,⟨(R u119 Z3254 119),(R Z7379 u44 44),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1485,Z5464,Z1485,Z1485⟩,⟨Z2431,Z6589,Z2431,Z2431⟩,⟨Z3524,(R Z7812 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z5009,Z913,Z913⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5615 u32 32) u96 96) u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2696 116),Z6909,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4072 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z5236 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2044,(R (R Z5705 u100 100) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z7138,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z517,Z4712,Z517,Z517⟩,⟨(R u94 Z1319 94),(R Z5352 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨Z3353,Z7469,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4860 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u32 32),Z5505,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z6736,Z2454,Z2454⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3840,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z952,(R (R Z5060 u32 32) u96 96),Z952,Z952⟩,⟨Z1919,(R (R Z5632 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u119 Z2761 119),Z6938,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4248 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),Z5740,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7202,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4766 u76 76) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1385,Z5390,Z1385,Z1385⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5852 u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3415,(R Z7584 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z771,(R Z4889 u76 76),Z771,Z771⟩,⟨(R u65 Z1689 65),(R Z5529 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6786,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34329 ok34329)
