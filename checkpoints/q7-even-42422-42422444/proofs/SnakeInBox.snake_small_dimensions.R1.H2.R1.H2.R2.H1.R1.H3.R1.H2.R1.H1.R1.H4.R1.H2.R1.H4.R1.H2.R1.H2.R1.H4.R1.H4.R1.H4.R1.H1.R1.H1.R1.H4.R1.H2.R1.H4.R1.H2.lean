import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s9660 : Store4 := (node (node (node (node (node (lf 872488965) (lf 206716307161192) (lf 1044909887320621064) (lf 872488965)) (node (lf 26941055131661) (lf 3506553) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436399685) (lf 8043591158634331406380) (lf 5436399685) (lf 5436399685)) (node (lf 15772459235) (lf 954862083492184116) (lf 15772459235) (lf 15772459235))) (node (node (lf 99516339658901) (lf 3244303) (lf 118759605190694) (lf 99516339658901)) (node (lf 12550840499) (lf 10470015004) (lf 12550840499) (lf 12550840499)) (node (lf 7583965261) (lf 94564443062316) (lf 7583965261) (lf 7583965261)) (node (lf 66528037642343) (lf 98964503003188) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1286173) (lf 3375445) (lf 130856380727406) (lf 1286173)) (node (lf 1515701) (lf 12080513076) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1026915279752134700) (lf 118211661586583) (lf 118211661586583)) (node (lf 1949931) (lf 116556286394452) (lf 1949931) (lf 1949931))) (node (node (lf 10847144907794593103878) (lf 3506533) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819325111) (lf 983136) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 819754093328646196) (lf 53332690034775) (lf 53332690034775)) (node (lf 974947) (lf 747672307753074696) (lf 974947) (lf 974947)))) (node (node (node (lf 1245321) (lf 69826438225983) (lf 108863999754252) (lf 1245321)) (node (lf 26941055082509) (lf 3416479) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399625) (lf 810742498980167724) (lf 5436399625) (lf 5436399625)) (node (lf 127558718603428) (lf 8412679166894570913844) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 98966516727957) (lf 3211553) (lf 122058139484202) (lf 98966516727957)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 94566456328236) (lf 5839167571) (lf 5839167571)) (node (lf 7584161893) (lf 1026919679543509044) (lf 7584161893) (lf 7584161893))) (node (node (lf 10738704532) (lf 3359067) (lf 8560181070686570725444) (lf 10738704532)) (node (lf 12752216242) (lf 119859250413626) (lf 12752216242) (lf 12752216242)) (node (lf 14564376728) (lf 94566456492076) (lf 14564376728) (lf 14564376728)) (node (lf 62129856929839) (lf 117655798153302) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11208532105) (lf 3375473) (lf 11208532105) (lf 11208532105)) (node (lf 1564849) (lf 15436021862) (lf 1564849) (lf 1564849)) (node (lf 69825498701911) (lf 819754095744565300) (lf 69825498701911) (lf 69825498701911)) (node (lf 1666396739890462770) (lf 1071931485487185928) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 2214731789) (lf 1720444884026638398) (lf 101165807435802) (lf 2214731789)) (node (lf 1417380) (lf 3441023) (lf 1417380) (lf 1417380)) (node (lf 7046995977) (lf 819749696624312364) (lf 7046995977) (lf 7046995977)) (node (lf 128108608643271) (lf 8634058110177997701172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14362542231) (lf 3211569) (lf 118759605272624) (lf 14362542231)) (node (lf 101167217803412) (lf 11543511084) (lf 101167217803412) (lf 101167217803412)) (node (lf 14430150867) (lf 954857687458938924) (lf 14430150867) (lf 14430150867)) (node (lf 15638249700) (lf 1053941277307781172) (lf 15638249700) (lf 15638249700))) (node (node (lf 10805813401) (lf 3490139) (lf 118760544010310) (lf 10805813401)) (node (lf 483373) (lf 12483166266) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 1026915281496997932) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438324271) (lf 1035953266674679908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879620745) (lf 3391859) (lf 11879620745) (lf 11879620745)) (node (lf 15302557893) (lf 83570937692184) (lf 15302557893) (lf 15302557893)) (node (lf 1827034) (lf 954862082686812212) (lf 1827034) (lf 1827034)) (node (lf 135255098540210) (lf 972885280778911752) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1812127763) (lf 3547567) (lf 1071978764487606298) (lf 1812127763)) (node (lf 1450157) (lf 94568469331996) (lf 1450157) (lf 1450157)) (node (lf 1495239061920104516) (lf 8412553061706957799468) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076843046387410583718) (lf 1026919677798645812) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 14497022026) (lf 7969822186296669536392)) (node (lf 12416639157) (lf 11543707692) (lf 12416639157) (lf 12416639157)) (node (lf 186922681647124) (lf 8634058105779951190060) (lf 186922681647124) (lf 186922681647124)) (node (lf 1630363545429098570) (lf 1053942376819408950) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1351717) (lf 3490145) (lf 127550328799306) (lf 1351717)) (node (lf 368669) (lf 14228062292) (lf 368669) (lf 368669)) (node (lf 14899962066) (lf 1053936879261270060) (lf 14899962066) (lf 14899962066)) (node (lf 1958118) (lf 128650914431082) (lf 1958118) (lf 1958118))) (node (node (lf 58827831877675) (lf 3408249) (lf 58827831877675) (lf 58827831877675)) (node (lf 1753287) (lf 8412553052910864777244) (lf 1753287) (lf 1753287)) (node (lf 193520556703776) (lf 98963563315252) (lf 193520556703776) (lf 193520556703776)) (node (lf 8523800631) (lf 972886380290555912) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1409392645) (lf 206716307161192) (lf 1044953869933412360) (lf 1409392645)) (node (lf 3020251173) (lf 3539321) (lf 3020251173) (lf 3020251173)) (node (lf 7047012421) (lf 810742497369554988) (lf 7047012421) (lf 7047012421)) (node (lf 15772475619) (lf 8634031088580233429044) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525703317) (lf 3293455) (lf 1071953475719790634) (lf 117108525703317)) (node (lf 12550856883) (lf 98967589650476) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 1053936877918847020) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161895) (lf 8634103146174271488052) (lf 7584161895) (lf 7584161895))) (node (node (lf 15944730714125) (lf 3391829) (lf 1071978769453793374) (lf 15944730714125)) (node (lf 12416622745) (lf 12080578612) (lf 12416622745) (lf 12416622745)) (node (lf 14564376788) (lf 1053936877919010860) (lf 14564376788) (lf 14564376788)) (node (lf 1925346) (lf 116556286525524) (lf 1925346) (lf 1925346))) (node (node (lf 15503646887) (lf 3391851) (lf 15503646887) (lf 15503646887)) (node (lf 12819316918) (lf 15301738596) (lf 12819316918) (lf 12819316918)) (node (lf 53332690034767) (lf 7822239241346715402292) (lf 53332690034767) (lf 53332690034767)) (node (lf 974931) (lf 747672309900558344) (lf 974931) (lf 974931)))) (node (node (node (lf 42334217707533) (lf 1720444884563640414) (lf 14497021964) (lf 42334217707533)) (node (lf 3288702989) (lf 3359103) (lf 3288702989) (lf 3288702989)) (node (lf 7047012361) (lf 810742499382820908) (lf 7047012361) (lf 7047012361)) (node (lf 1892455) (lf 8634040095779488186420) (lf 1892455) (lf 1892455))) (node (node (lf 116558702772373) (lf 3162407) (lf 1071965570347876394) (lf 116558702772373)) (node (lf 101716973625493) (lf 981879282806915079) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 8043735273822407524396) (lf 6107603027) (lf 6107603027)) (node (lf 8121032805) (lf 8634112153373526245428) (lf 8121032805) (lf 8121032805))) (node (node (lf 2080595991) (lf 3391835) (lf 118760409792580) (lf 2080595991)) (node (lf 1556667) (lf 12483035194) (lf 1556667) (lf 1556667)) (node (lf 14564360344) (lf 8634103141776224976940) (lf 14564360344) (lf 14564360344)) (node (lf 69826572574823) (lf 125352379449440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 15637733541) (lf 3408241) (lf 15637733541) (lf 15637733541)) (node (lf 1564833) (lf 15704457322) (lf 1564833) (lf 1564833)) (node (lf 69825498701903) (lf 819754096281436212) (lf 69825498701903) (lf 69825498701903)) (node (lf 2023603) (lf 118759604944904) (lf 2023603) (lf 2023603)))) (node (node (node (lf 3288473613) (lf 3449251) (lf 999887084514967578) (lf 3288473613)) (node (lf 3288719403) (lf 3506559) (lf 3288719403) (lf 3288719403)) (node (lf 7047094281) (lf 819749697698054188) (lf 7047094281) (lf 7047094281)) (node (lf 131407277777095) (lf 981883682330198068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14362787991) (lf 3522869) (lf 999900284157935664) (lf 14362787991)) (node (lf 11437512784544503578646) (lf 125355869110316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 8412679162496524402732) (lf 14698586323) (lf 14698586323)) (node (lf 61030076801099) (lf 98964100481076) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805805208) (lf 3318163) (lf 1044943972181082182) (lf 10805805208)) (node (lf 483357) (lf 12483231802) (lf 483357) (lf 483357)) (node (lf 50033349713947) (lf 1035922480751755308) (lf 50033349713947) (lf 50033349713947)) (node (lf 16040935654) (lf 1053968764695822438) (lf 16040935654) (lf 16040935654))) (node (node (lf 15637717129) (lf 3424627) (lf 15637717129) (lf 15637717129)) (node (lf 1736901) (lf 8412490002516081475612) (lf 1736901) (lf 1736901)) (node (lf 1827030) (lf 981883680853688372) (lf 1827030) (lf 1827030)) (node (lf 8523817079) (lf 8560172030501967134728) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1220629) (lf 3383707) (lf 1071946878649974820) (lf 1220629)) (node (lf 1466419) (lf 98966515908636) (lf 1466419) (lf 1466419)) (node (lf 1495239061920104460) (lf 8633913990591875072044) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076870068535266164902) (lf 1053941275965521972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7969822190145161560200) (lf 3391821) (lf 122058139484234) (lf 7969822190145161560200)) (node (lf 101717107974297) (lf 94566456066055) (lf 101717107974297) (lf 101717107974297)) (node (lf 1531270608053633044) (lf 981879284283686956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1630363545429098538) (lf 119854284357708) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12148121765) (lf 3514795) (lf 130849266335818) (lf 12148121765)) (node (lf 1564735) (lf 14228111444) (lf 1564735) (lf 1564735)) (node (lf 1818843) (lf 94566053969964) (lf 1818843) (lf 1818843)) (node (lf 1657386792662138960) (lf 128651317149802) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10994520702001000833058) (lf 3424633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1884359) (lf 8633913981795782049820) (lf 1884359) (lf 1884359)) (node (lf 7181475939) (lf 98964100186164) (lf 7181475939) (lf 7181475939)) (node (lf 16577781975) (lf 8191246156226359771144) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 188423) (lf 25233924214) (lf 999887084514967564) (lf 188423)) (node (lf 3020251149) (lf 3187075) (lf 3020251149) (lf 3020251149)) (node (lf 4765294601) (lf 8633886968994110799916) (lf 4765294601) (lf 4765294601)) (node (lf 1603338648727339076) (lf 954862085102796852) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 117110136316053) (lf 3227927) (lf 108863999754282) (lf 117110136316053)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 94565516804140) (lf 7584096337) (lf 7584096337)) (node (lf 8121032807) (lf 1026919678603984948) (lf 8121032807) (lf 8121032807))) (node (node (lf 1310877) (lf 3473749) (lf 891820483728162884) (lf 1310877)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 119311374647448) (lf 94565516967980) (lf 119311374647448) (lf 119311374647448)) (node (lf 62129856929895) (lf 8412697199984778100822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 15436529831) (lf 3441003) (lf 15436529831) (lf 15436529831)) (node (lf 12819308705) (lf 15301804132) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701915) (lf 8043600170231632674868) (lf 69825498701915) (lf 69825498701915)) (node (lf 811091) (lf 8781397851398063046664) (lf 811091) (lf 811091)))) (node (node (node (lf 9887652997286160605188) (lf 1720444884563640382) (lf 122058139484172) (lf 9887652997286160605188)) (node (lf 11812577444) (lf 3383707) (lf 11812577444) (lf 11812577444)) (node (lf 7047094341) (lf 819749695282135084) (lf 7047094341) (lf 7047094341)) (node (lf 61029942616135) (lf 981883681256456244) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84023517438318590189256710) (lf 3309867) (lf 122052099522602) (lf 84023517438318590189256710)) (node (lf 101167217918116) (lf 119858310889516) (lf 101167217918116) (lf 101167217918116)) (node (lf 5704933395) (lf 954857685445673004) (lf 5704933395) (lf 5704933395)) (node (lf 8121098345) (lf 1053941276368257076) (lf 8121098345) (lf 8121098345))) (node (node (lf 53328528777241) (lf 3440987) (lf 1044942872669454404) (lf 53328528777241)) (node (lf 1532082) (lf 125356808634426) (lf 1532082) (lf 1532082)) (node (lf 1794139) (lf 1026915280557473836) (lf 1794139) (lf 1794139)) (node (lf 69826438324327) (lf 8053981280) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879637129) (lf 3457393) (lf 11879637129) (lf 11879637129)) (node (lf 5704884293) (lf 983152) (lf 5704884293) (lf 5704884293)) (node (lf 69825498701855) (lf 819754096684089396) (lf 69825498701855) (lf 69825498701855)) (node (lf 1859763) (lf 7305793433487435923464) (lf 1859763) (lf 1859763)))) (node (node (node (lf 3288604689) (lf 3482023) (lf 122052099260442) (lf 3288604689)) (node (lf 3288719399) (lf 94568200896536) (lf 3288719399) (lf 3288719399)) (node (lf 58829174317131) (lf 819749698234925100) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805324288199) (lf 981883682867068980) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 18143619768341) (lf 3424567) (lf 118760410644548) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 128654404042796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602707) (lf 981879283209945132) (lf 14698602707) (lf 14698602707)) (node (lf 61030076604459) (lf 98964503134260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2617548835) (lf 3408225) (lf 1044953874094161990) (lf 2617548835)) (node (lf 434221) (lf 12483280954) (lf 434221) (lf 434221)) (node (lf 1558297154224275530) (lf 1053936878321745964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16040935654) (lf 126451891175526) (lf 16040935654) (lf 16040935654))) (node (node (lf 15637815433) (lf 3252619) (lf 15637815433) (lf 15637815433)) (node (lf 1867973) (lf 8633850931400998748188) (lf 1867973) (lf 1867973)) (node (lf 193520556818512) (lf 98962489573428) (lf 193520556818512) (lf 193520556818512)) (node (lf 8121147447) (lf 891787497976676360) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 46731190542357) (lf 3195149) (lf 118759605174308) (lf 46731190542357)) (node (lf 3691421747) (lf 102265050841116) (lf 3691421747) (lf 3691421747)) (node (lf 1495239061920055308) (lf 954857684640301100) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1908841) (lf 98963563479092) (lf 1908841) (lf 1908841))) (node (node (lf 50031738724379) (lf 3440973) (lf 14497022032) (lf 50031738724379)) (node (lf 1515703) (lf 102266661453876) (lf 1515703) (lf 1515703)) (node (lf 186922681532436) (lf 981879284820557868) (lf 186922681532436) (lf 186922681532436)) (node (lf 1630363545428901930) (lf 8053850188) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 15369347237) (lf 3391845) (lf 127557845188688) (lf 15369347237)) (node (lf 69823216672815) (lf 14362280022) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794258) (lf 94566456623148) (lf 1794258) (lf 1794258)) (node (lf 1657386792662138928) (lf 8456700016) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10994736881380184383522) (lf 3449251) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15436792007) (lf 85769960947740) (lf 15436792007) (lf 15436792007)) (node (lf 7181459491) (lf 98964502839348) (lf 7181459491) (lf 7181459491)) (node (lf 16577781943) (lf 8560181037701221892104) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 319495) (lf 25233924200) (lf 130849266024460) (lf 319495)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (node (lf 7047094343) (lf 810742498443296812) (lf 7047094343) (lf 7047094343)) (node (lf 1603338648727339044) (lf 954862085505450036) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 117110136348821) (lf 3293467) (lf 14497021994) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 102266124582956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 94566053675052) (lf 1728595) (lf 1728595)) (node (lf 66528037642341) (lf 1026919679140855860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1286292) (lf 3490133) (lf 972886384317087812) (lf 1286292)) (node (lf 3959775259) (lf 12214796342) (lf 3959775259) (lf 3959775259)) (node (lf 119311374647448) (lf 94566053838892) (lf 119311374647448) (lf 119311374647448)) (node (lf 69826572574827) (lf 117655798022230) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879637157) (lf 3457387) (lf 11879637157) (lf 11879637157)) (node (lf 12819243169) (lf 128658296356966) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034719) (lf 819754094670823476) (lf 53332690034719) (lf 53332690034719)) (node (lf 679987) (lf 101164196904968) (lf 679987) (lf 679987)))) (node (node (node (lf 9961593105864873607174) (lf 1720444884563509310) (lf 8191075026037589147668) (lf 9961593105864873607174)) (node (lf 1441965) (lf 3408255) (lf 1441965) (lf 1441965)) (node (lf 5436383241) (lf 8043600165833586163756) (lf 5436383241) (lf 5436383241)) (node (lf 57731273252903) (lf 8412697181293080428596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118209782161559) (lf 3178801) (lf 891813893100847152) (lf 118209782161559)) (node (lf 101167217918100) (lf 94564442800135) (lf 101167217918100) (lf 101167217918100)) (node (lf 6107619411) (lf 954857687056285740) (lf 6107619411) (lf 6107619411)) (node (lf 15638257893) (lf 1053941276905127988) (lf 15638257893) (lf 15638257893))) (node (node (lf 10625473221738958618640) (lf 3473755) (lf 1044953873959944260) (lf 10625473221738958618640)) (node (lf 483381) (lf 128655343566906) (lf 483381) (lf 483381)) (node (lf 52232909905995) (lf 1026915281094344748) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826438324303) (lf 1035953266137808996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 15637733513) (lf 3482023) (lf 15637733513) (lf 15637733513)) (node (lf 6778691653) (lf 1032312) (lf 6778691653) (lf 6778691653)) (node (lf 69825364451407) (lf 8633913994989921583156) (lf 69825364451407) (lf 69825364451407)) (node (lf 1728691) (lf 882780299124572168) (lf 1728691) (lf 1728691)))) (node (node (node (lf 5436219409) (lf 3514795) (lf 122052099522586) (lf 5436219409)) (node (lf 1369121227842879504) (lf 10201530392) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 58829979623499) (lf 819749698637578284) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 981883683269722164) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84122774184073) (lf 3522871) (lf 118760544862278) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 11543642156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681647172) (lf 8412697176895033917484) (lf 186922681647172) (lf 186922681647172)) (node (lf 58830516477995) (lf 98964503199796) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6644129827) (lf 3440993) (lf 122052099571786) (lf 6644129827)) (node (lf 434205) (lf 983116) (lf 434205) (lf 434205)) (node (lf 1558297154224275482) (lf 1053936878858616876) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1958122) (lf 126452293894246) (lf 1958122) (lf 1958122))) (node (node (lf 1044936280432230536) (lf 3375481) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15302557893) (lf 8633886960198017777692) (lf 15302557893) (lf 15302557893)) (node (lf 193520556818464) (lf 1053941275965358132) (lf 193520556818464) (lf 193520556818464)) (node (lf 8523800663) (lf 891787498379329544) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 46732801155093) (lf 3162383) (lf 1071947978161602598) (lf 46732801155093)) (node (lf 12282405043) (lf 10469965852) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 981879282807177260) (lf 6510223437) (lf 6510223437)) (node (lf 7047274597) (lf 98964100350004) (lf 7047274597) (lf 7047274597))) (node (node (lf 10404224882845128286226) (lf 3457357) (lf 127557845844072) (lf 10404224882845128286226)) (node (lf 12416639129) (lf 128654940913716) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 981879285223211052) (lf 119311307415701) (lf 119311307415701)) (node (lf 1630361895557480490) (lf 8053981260) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 15369412773) (lf 3424613) (lf 15369412773) (lf 15369412773)) (node (lf 69823216672799) (lf 14630715482) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 94566456688684) (lf 1826911) (lf 1826911)) (node (lf 1657386792259289136) (lf 891787497707880456) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288703019) (lf 3473785) (lf 3288703019) (lf 3288703019)) (node (lf 15436792007) (lf 7822230229749414133804) (lf 15436792007) (lf 15436792007)) (node (lf 15504023779) (lf 8043735278220454035508) (lf 15504023779) (lf 15504023779)) (node (lf 16577650871) (lf 118756383260680) (lf 16577650871) (lf 16577650871))))))
set_option maxRecDepth 524288 in
private def p9660 : Prog := (q (q (ReplayFast.packedGroup 6 0x6cc0f44217811604cc06a834706420d2419a81f301da061610b807a826704cc0c280d506620c7419781e183e6059408f820c82af04ac0ab413381aa0cb2045c08b01bf009c023408b8266037c04541cf876205941c8417383ae065a090c25706d9022e13180c901160ab40d6837907260ed41b481650371022e09081730496073c1cb837d06160784091811704f208e400c808b0235073e0e38203039e09fc0b2821506e6047c0ed417386f20e4c1da816502e6080a125c3ad07720ec4125839082430dd41cd83a1073a071c101812104c90ab60d6839c84c70ebc1ca837b022e098a06fc13301bd095e0fa8236847f0d6c18a812302fb071c0fc817c8467071c09183c48373117c0b9c11f04ad05be0e3823e81bf08cc06f815f065606e40b9816f058905ce15680d5064e0d6c08b8172855b07cc06a82b1022e05cc15b40df81be08ce0dc82ad05e603541ae833f0652048c08b81ad08b206bc0e98353038a116a0bec233041505be0be80d50676071c091816e82fb0eec0e3817c856308dc19240df81be0b1406f81b901aa0b2c1588173022e0c9a136c0db0195037e0dc81f304da035419c833b063e071c06f43c5846608fa136c1f302ca09b411b80d505630c9408b832502ca047c22b420d84ae08120dec0d5068d06e606a82b0807f00fc101417d824a05be0d682650405037e091820504fe08540d681da8023071c0fc8203041a09e413f827701ba037c117821508c206f40dc81dd03b605bc0be8017002105de0b4817686570cac165426d81aa09b21dcc1f303ea0ee2195c337053b035419c826d86aa09b41ac41fb82ca0a720f8c1fb03e1061606a832a814f03bc0c280a704c10cde06a834285e703541ac42cb81aa0d5a164c159047a0462162c0d50679096e04e81e904b50ad606a8336809f020c02742ad81aa0d7a154c0d5067d0a960bf81fd00c6066214ec16907890a56121825484c70ecc14a839e843b07cc10e8262852b0e540b983b6852709ac0ed428f824a076a144c0990119098e0958154845708ac131424982aa092409b404b80960faa143c1c7034e073a142c1af031108ee0e3820c830f08ec0c3428380ba062213ec20303c3117c1b640978026025a081c10b020505ce0e3817283bf00840f0401983be006410341a38352068c0d683d084b30424138422b84b208aa131c40304b3098c12c41cf83e60bcc10540e3819a038a03dc12b026d004603d822d039d0036008800c84e309c4087811108a509c622281130891040e083810284cb00640ed42638212042c22e425988a2044c22a410382060fba129c17f031108fe0f9820a8337066412c819a8467094c149418581de05ec0c241e1817611ba0b9c16502e607940f181b904c6082a0b9c16502e605560b281548273023c011412780b6008e0488023047d007600e82648047008c13940ab81a20ad2011c0d10045029e110813680470a9401182a9024e07d4053820504f2089409c801b008d008e048802302660ab40558299007a0a6414a82b100a6013420840ab808e009c055402381a60a640118046824f034c14c409184fa024404780c10157033c15140a7824e04ac0ae82ac811f0264047408d80ba0232048c27d054e09c41628091053a03040f0409181220164023801b01560af404e80a704660a0c22f427d81a2030406a82bc84f705ec0c34275825604e2138c27105a509ce06882b884e3030412741338266057210cc0d3053d016e02d8090816707d4059421384260a42059c0b3040a0864141426f84420a0422f415782ca055a133c0510089093e06782c2847f0b4416a806104520b2c0ad81c105920b3c0b281c70885088e128829083c3035c15e41cf8126088a025c435021e10f201fc1dd0033085413f400f8096006401f4005800a003a0b9c23f0526093c0b981c7037203860f0820a8193038405180c882df05bc0e7820a84cb04a409c423b8476099212fc0a1019906f60e381bc84ab09540ba425b84f20812126c23108bd0876126815984620812027c17b037d0036027821d001904d609a815884b3060c0eb40ad813e02b2114c1d903ae060c0e1421d843a08a20c8c181038505060a0819084a7091c0ba425184fa09ca11dc27d04bd08e6144823a846708e4119424784b6096211fc25b04a1088612d824682e709bc13340bf84de08fa030c17102e604d40ae4007800e0182016c0bf0169003e0078221005907a6144827103d108b6129822c84db07cc125c165046d080e0f9820284870a24125423184fa09ea111c223001d08961448242843b0a1c10e4097801a025c10e8287046108861128275044106560ca8096802b005410f4263851e08be1448262843f025c007822f050a087a10ac21504d90bce2318200841b07cc1064237824a06b42344219843208da145c0d305e5085e1238205042e0a0210dc21b051505de0268176805f00bc05b447183e6083a10dc21b04ee0812237c09f015d11b60fc820e88d7090c1448254851b028401280ae84e709cc0f44249848208d614682488427084c11a80b284d3082c0ed828b051a09a2234c20104af05d413d827d04ad119e094813684570ffc08383f8832b08ac142822e832303ec0c8819503e1119613c825d85120972106c203041a118e13b8461851a0a2a22fc1f5040905860b0812f02a90ef609081250779) (ReplayFast.packedGroup 6 0xbbc0b280c90196033416380db013607b40fc803502f60b9413382830115019606a82c2809f097c09340018002097c02d827305a5000616180010192033c16940018586000406b829e800301040278087008a03940738065084a10bc204809301020002032c10b009d01860ce810b04e1013e032806d011a0ae40c882eb009e032405e82d300f20f9c032806d011a0ae40c882eb009e0324169807900c20ba4038806903aa0bb40e28423080e022420d407180ca01b404682b903220bac02780c905a601e403082e900ca064417581d505da0714038842a80db018402780650322032404c82eb05d20b4c0ea82ed057201e40e283e9085601b4038c18f083d01860278065033a0a92027c065033a013c030817f0322032c07181eb02e501860bf82830045013e032808300c20a24038819d009e008a041c065010a097c0468082810b023401140838586035415c404f809e0332032c08300fd01860308065031e0ba2032c1d900ca0f8c04283e5031a0704173408587c206d41f24083810602140f581fd01c50216041819d033608a40cb81ed0109022e15c80d9053d021603180e28107020c0ce808703fa0212043c0cb02710216031819903da02d2041c0bd0196024203fc2e9033e0b92030c2ef05c201841ef83fb00fe05a416f813505b9001e04a80068003000404b407f87f605441fa407b82fe0a12027c1ed031100fe013846e806b088c107400b838e002c13d402f80be006200fc0b908dd006605c80ac802f07e4109846c802b0414226401180c2056a006c1ff005d002e12e82928007000c006800b0682097c053400b80060034005834b04be03541d1400b802a000c06680a100220034043808502ca002a00ac015000603340508011001a04d40af800b810a07cc102827708c205bc00583a4802b000c06680a1013607bc008800d02ba021c042801503e607ec102812f04f209dc121822f03d211840b081b7036601fa00ac11506650046001800d069e020c05080ec801b0334050800d00220cdc1cd4011802a005c00680cd0146031408e80d5055e0c4419a8349068a05ec05f81a7050e053c0084015802a005e00680e0802b003406680a106060e8401a808a801b03340068015002e046414e4017802a00341654015819a028415f800d819a028c006811d009e035400a803f002e0ada00ac2a9062e07d422f827f05020854123835d0576069c0928237003e00640bc816702c6072400a403f861e0594096401783e6081413b846104fe08540d381c7050e01ec11d803f03b605ac0b682ab01ba005a027c0cd0142003408e811b023a003406680a30142026c02782c1006a0482027c04f026605941c94133876a013e0bd81a7006a09f41cb836d04f207d411781e90166053c027411b8602046c185412d862e0a1c189400d801a047406680a301aa0c5419e835f02ca07e41ad81c7024a06a4134400d819a028418483b70766071c0d4800c823b033408cc1ef02b903b608c80ec806b071c01a411b82ca0a1c1834017802e087a08cc027023103b60768003069e097c04140ed81da03861a3825f01c103b607682b8813b02740fc825081db03b412f80cd0146026c0f7811b01aa0ebc1b5817b03f205741ca812b04a20a4403d83b2823703541db4119818202ba076c32f04be03b208ac0d50711020e06a83a6806b069c006c03504d60974117827b01060032076c0d50709038606a839e817f07d412d40b38402119413d40a781aa0e62045c0d50739021e15a838e810b0d4406a83a880ff03840dd407b82ca071c1368210806b05ec0ee807f010e061c006401f83520a3a006c17b0375002e06a834c800b06a4053400384be000c006800507660e7c1bd8123075e0edc0ad815f019205f41b54005800a000c006815b02be032401a801f0016048200fc0c906ee0ee400f4035876a07cc10d826d08e10016002829104620034064845f06cd0016001800d073a0e6c0ad80050741003600180c902b6057c00681bd01aa0d5c193823f06bd0036001815b02be032400680d5006a01ec04281f5040a09dc1408461048e05bc0ba8123065102161868233062d01ee18981b9064900d61dc83550646007e091820c801b000c0ad815f01aa0d241a18345001705bc1488231035a080a002c15f02dd000e001808b01920034002837b070a0e541d7812b017d0016001808b0192003408d801f06ca0c041c8839706e6047c076826f026e04f423381e503ce04b403d811503ea081413c8281047208bc123811d02ea05e4005808502da06ec0e88209016600d4002407b81da0464126823c803f04cc09580ed023e007c03d8117044a073c12a413386c20df40fa8165046e0de208dc00301160324006837106fe0e0c17f811f022e04cc0f2815504f208e4117811b010a06fa099c383022e04cc1c3415588be0d8a099c165052a0552006c37506ce0e7c1c0800d0719000e0648002803f03b408f801e817f03b408f8117003f04dc08c80bf0489003607681f50309000e04580410266085c06a8003067a0d5c193835f0256045c0768248800703540ac830f063e0cfc0fa80ed023e081413c828104720894123811d027a05d40bc8003003e05b4006415981aa05640f0831706b207d4076811f022e0b220acc12b01aa0c341948323013a07d410e816502b2081414882790416)) (q (ReplayFast.packedGroup 5 0x4e02e8014800f001406080250292006c0098007087d004e00980f9086d004e083843c800f062c00e843700620fac039806f00ea102c20e84210862015400980068063042421e401d832610e422081b5084d001600280c1003a05141de843c803b0f3417882fd07920f0c1ee801d08d605da002c0c3009a015c02d83c1078e04a400280310795016e02b8143024a10f202bc143079a10f408f83be809b030c0a1801a800700d40014041805602ba00dc041003500d602d8034808700ac058403584be018200dc1d30881004e04a80128023013c060846f0036006402c825f00b600bc0218001006a013400882b2809b09ec059826103c607cc110805705b5010e06f805b04be0184000804f005e00640268059016607cc02182a080c3018406c80d105f5018618d80d305e900c60d78030809b0134068828a80bb018408183ed021a0fda018c05f04a500a601880b6802b00a4200801508a500a612c802907f9009601280c3051a11bc09c404d8632036417c404381a60b52020c06500b900a60838028807b00f4026844680070eb41d883af0736000c1c5816903ee08da001c377075e0e6c1d6812300060a04123817502be0ec40b281350721000e0018207075a010c0d3804107450136026845080070c1406880d906de000c17b406580ca0f540e683d880cb071c0e583d280bb0f5c1ee81c507b5004e04480130329015e077813a80a7068c03f81ab034a0f3a006c09f01760032026c03d021e0fe2023c183030206c2021c3ab03420eb2020c05d00f500f601e83f10212112a01ec101020a0ffa014c10902020fca011c13103e10006000803c801f018c03b400180020a2415b800f0512008c15b4001835a0002011c25f01aa008a013c02901ae009a014c029053500f600081ab035a0b8a01ac0ab059d00a606c82a2804f035414c4023800206b41604017802e0a8c06882bc802f033c06a82a680230344166400f81a20b42000c00100220b7a000c08f05720b84000829f001e019412f8023003e006c01382d904ea090411a815705dd003e000800f05a6005c02d8272802f0004007824f05a5003e14f814d05c2031412f82c3019203340658045058e026c06d80e701ca0bbc0b8816508da005c219843b081a10a4148800f0102054c04e822700ae06dc116807c80030534000829705c20104026805305de05c40b284050826010c01e840f05a6097c0144001800200d4161825f004a0b4c0238218806b035c133829e8003000401a81c3030603ea01ac19d00220bac0eb82df05c20bbc0b28171006a0b4c03682d7022e031c216406d882a10640da8416806b0b6417082df0256) (q (ReplayFast.packedGroup 4 0x77c04f801901ee052c01e800503fe01ac0a080b6800b03dc0024001809e0304003800101f5001e02780c1005e00040d88007004a03cc0094007809e00bc06080010362013c007801e800300bc00c8059013e000c031800d00020104003801105da0bac17782e5077a002a007c013045604fc01540078306008a001c00f000e000c02480510011003e003800300420022003c0070036050a003c003000e037c07940078182012a002c02d000a04340878402800b0ffc088845c80070304001802500120014003805f01e9001e002801d000e03f40094007803a001c007804e800f019c0038003009e009400a8030803b0014001802500be013c0d8806b0029001e0088006803700940a44007800e00d2001c00500060024001814300e6017c00d805301e21174227810101fe115200dc0c100d2007402740038182000c02180030182051c02f80f10095000e00180058032013a001c003000a050c02780c100be003c01440058006030403381430066039c00280a9003500ce0a180670006030401d80a901d2006e027805f003600a602980288007000c02381c2806307640e0402d889e112c08983f0800b11bc0164003814a0014001402d806600e2014c0c1087d00160088004803b007c04f81fd006e02da00dc1fd0059005604f81fd0051) (ReplayFast.packedGroup 1 0x40478017011e009c06580eb008900060008003009e0064034800d00110006027802f009e000c00080c1007e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9660 : (runProg 5 (evenMask 217) (s9660,get4 s9660 0) p9660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h69 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u102 := (R (R (R (R (R Z1974 u70 70) u101 101) u104 104) u110 110) u118 118)
  have good : Claims4 f s9660 := ⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6876 u104 104),(R u1 Z36 1)⟩,⟨Z1079,Z3863,Z1079,Z1079⟩,⟨(R u36 Z1819 36),Z5200,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2538 121),(R Z5375 u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z478,Z3385,(R (R Z7593 u28 28) u44 44),Z478⟩,⟨(R u121 Z1268 121),(R (R u69 Z4120 69) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2042 36),(R (R Z5261 u102 102) u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2671,(R (R Z5402 u112 112) u127 127),Z2671,Z2671⟩⟩,⟨⟨Z652,Z3707,(R (R Z7765 u28 28) u44 44),Z652⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R u69 Z4304 69) u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2230,(R Z5292 u112 112),Z2230,Z2230⟩,⟨(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R Z5772 u112 112) u124 124),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨(R Z940 u20 20),Z3782,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u96 Z1580 96),(R (R (R u69 Z4668 69) u112 112) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2402,(R Z5316 u102 102),Z2402,Z2402⟩,⟨(R u57 Z2939 57),(R Z6806 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3231,(R (R Z6994 u28 28) u70 70),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1088,Z3875,Z1088,Z1088⟩,⟨(R u36 Z1825 36),(R Z5206 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5384,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3470,(R (R Z7649 u28 28) u85 85),(R (R Z487 u66 66) u73 73)⟩,⟨Z1322,(R u69 Z4216 69),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R (R Z5267 u102 102) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u36 Z2678 36),(R Z5407 u127 127),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z3733,Z7801,(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u69 Z4392 69),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5297 u112 112) u127 127),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z2829,(R (R Z5814 u120 120) u124 124),Z2829,Z2829⟩⟩,⟨⟨(R u84 Z999 84),Z3826,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R u69 Z4704 69) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2407,(R Z5324 u120 120),Z2407,Z2407⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6828 u85 85),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z3235 u61 61) u64 64),(R (R Z7297 u28 28) u77 77),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z3883,(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R u36 Z1834 36),(R Z5215 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2642,Z5393,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z3546,(R (R Z7693 u28 28) u44 44),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R u69 Z4228 69) u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z5276 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z5414 u127 127),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u96 Z796 96),Z3739,(R (R Z7823 u44 44) u104 104),(R u96 Z796 96)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R u69 Z4412 69) u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,(R Z5302 u127 127),Z2310,Z2310⟩,⟨Z2840,(R Z5855 u124 124),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z1008 84),Z3835,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z4901 u120 120) u124 124),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R Z5363 u102 102),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6859 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3339,(R Z7396 u77 77),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R u69 Z4056 69),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5229,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2663,(R Z5397 u112 112),Z2663,Z2663⟩⟩,⟨⟨Z596,Z3620,(R (R (R Z7755 u28 28) u44 44) u101 101),Z596⟩,⟨(R u96 Z1421 96),(R (R u69 Z4248 69) u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5288,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5505 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z864,Z3762,(R (R Z7835 u101 101) u104 104),Z864⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R u69 Z4584 69) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),(R Z5309 u127 127),(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z5869 u120 120) u124 124),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z1032,Z3859,Z1032,Z1032⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z4973,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5370 u102 102) u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨(R u57 Z3031 57),(R Z6865 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6879 u44 44),(R u1 Z40 1)⟩,⟨(R u30 Z1081 30),Z3864,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z1821 36),(R Z5201 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2544 121),Z5378,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z479,Z3388,(R Z7642 u85 85),Z479⟩,⟨(R u121 Z1274 121),(R u69 Z4192 69),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z5264 u102 102),Z2044,Z2044⟩,⟨(R u36 Z2672 36),Z5404,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z657,Z3708,(R Z7767 u28 28),Z657⟩,⟨(R u96 Z1432 96),(R (R u69 Z4308 69) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5294 u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R Z5786 u120 120) u124 124),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z952 84),Z3803,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R u69 Z4684 69) u120 120),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2403,Z5317,Z2403,Z2403⟩,⟨(R u57 Z2940 57),(R Z6812 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z263,(R (R Z3232 u61 61) u64 64),(R (R (R Z6997 u28 28) u44 44) u70 70),Z263⟩,⟨(R u30 Z1090 30),Z3880,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z1828 36),(R Z5207 u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2613,Z5386,Z2613,Z2613⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3498,(R Z7672 u85 85),(R (R Z488 u66 66) u73 73)⟩,⟨Z1328,Z4221,Z1328,Z1328⟩,⟨(R u57 Z2089 57),Z5269,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u36 Z2680 36),Z5408,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z716 7),Z3735,(R (R Z7808 u44 44) u104 104),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R u69 Z4396 69) u112 112),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z5299,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z2830,(R (R Z5841 u112 112) u124 124),Z2830,Z2830⟩⟩,⟨⟨(R u84 Z1000 84),Z3827,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R u69 Z4716 69) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2409,(R Z5325 u124 124),Z2409,Z2409⟩,⟨(R u121 Z2957 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3333,(R Z7304 u77 77),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z3885,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z1837 36),(R Z5219 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2645,(R Z5394 u120 120),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z3570,(R Z7694 u28 28),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R Z1364 u28 28),(R u69 Z4232 69),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),Z5279,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2731,(R (R Z5415 u120 120) u124 124),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z806 u72 72) u79 79) u112 112),Z3756,(R Z7825 u104 104),(R (R (R Z806 u72 72) u79 79) u112 112)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R u69 Z4416 69) u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2313,(R Z5306 u127 127),Z2313,Z2313⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z5864 u124 124),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u84 Z1012 84),Z3837,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),Z4931,(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z5365 u102 102),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,⟨(R u57 Z3019 57),Z6861,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨Z440,Z3341,(R Z7511 u85 85),Z440⟩,⟨Z1235,(R u69 Z4060 69),Z1235,Z1235⟩,⟨(R (R Z1948 u46 46) u54 54),Z5231,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2664,(R Z5399 u112 112),Z2664,Z2664⟩⟩,⟨⟨Z598,Z3672,(R (R Z7756 u28 28) u101 101),Z598⟩,⟨Z1423,(R Z4249 u127 127),Z1423,Z1423⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5289 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5729 u102 102) u120 120),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z901 84),Z3763,(R (R Z7836 u101 101) u104 104),(R u84 Z901 84)⟩,⟨Z1553,(R (R u69 Z4588 69) u127 127),Z1553,Z1553⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R Z5310 u120 120) u124 124),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z5871 u124 124) u127 127),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z1044 u5 5),Z3860,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z4975,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u57 Z2512 57),(R (R Z5371 u102 102) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R u121 Z3058 121),Z6866,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6943 u70 70),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),Z3866,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u36 Z1822 36),Z5204,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5380 u124 124),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z482,Z3425,(R (R Z7645 u28 28) u85 85),Z482⟩,⟨Z1288,(R u69 Z4196 69),Z1288,Z1288⟩,⟨(R u36 Z2047 36),(R (R Z5265 u102 102) u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u36 Z2674 36),(R Z5405 u120 120),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z3712,(R Z7798 u104 104),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨Z1447,(R u69 Z4316 69),Z1447,Z1447⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z5295 u112 112) u120 120),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z2826,Z5790,Z2826,Z2826⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z3805,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u96 Z1638 96),(R (R u69 Z4688 69) u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2404,Z5319,Z2404,Z2404⟩,⟨(R u57 Z2945 57),Z6817,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z3233 u61 61) u64 64),(R (R Z6998 u28 28) u70 70),(R Z268 u5 5)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z3881,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u36 Z1830 36),(R Z5211 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2619,(R Z5390 u112 112),Z2619,Z2619⟩⟩,⟨⟨Z515,Z3524,(R (R Z7675 u85 85) u101 101),Z515⟩,⟨(R (R Z1336 u94 94) u122 122),(R u69 Z4224 69),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u57 Z2093 57),(R Z5270 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u36 Z2683 36),(R Z5412 u120 120),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z771,Z3737,(R Z7810 u104 104),Z771⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R u69 Z4400 69),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2295,(R Z5300 u120 120),Z2295,Z2295⟩,⟨Z2836,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2836,Z2836⟩⟩,⟨⟨(R u84 Z1002 84),Z3829,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1723 36),(R (R (R u69 Z4724 69) u120 120) u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2411,(R Z5326 u127 127),Z2411,Z2411⟩,⟨(R u121 Z2962 121),Z6856,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3335,(R (R Z7340 u77 77) u85 85),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R u69 Z3984 69),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1874,(R Z5220 u124 124),Z1874,Z1874⟩,⟨Z2647,(R Z5395 u124 124),Z2647,Z2647⟩⟩,⟨⟨Z547,Z3575,(R (R Z7744 u28 28) u44 44),Z547⟩,⟨Z1389,(R u69 Z4240 69),Z1389,Z1389⟩,⟨(R u121 Z2121 121),(R Z5285 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2735,(R (R Z5416 u120 120) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z814 1),Z3759,(R Z7828 u44 44),(R u1 Z814 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R u69 Z4420 69) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5307 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z5866 u120 120) u124 124),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z1015 84),Z3854,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),Z4933,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5366 u102 102) u112 112),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨(R u57 Z3022 57),(R Z6863 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z453,Z3373,(R (R Z7527 u28 28) u44 44),Z453⟩,⟨(R u57 Z1239 57),(R u69 Z4068 69),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5258 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2666,(R (R Z5400 u112 112) u120 120),Z2666,Z2666⟩⟩,⟨⟨Z609,Z3674,(R (R (R Z7759 u28 28) u44 44) u104 104),Z609⟩,⟨(R u96 (R u84 Z1425 84) 96),(R u69 Z4260 69),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5290 u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z5736 u102 102) u112 112) u124 124),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z903 84),Z3776,(R (R Z7844 u44 44) u104 104),(R u84 Z903 84)⟩,⟨Z1571,(R (R u69 Z4616 69) u124 124),Z1571,Z1571⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R Z5311 u120 120) u127 127),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z5872 u120 120) u124 124) u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z1048 u5 5),Z3861,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z5054 u120 120) u124 124),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u57 Z2525 57),(R (R Z5372 u102 102) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R u121 Z3059 121),Z6867,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6981 u70 70) u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1087 30),Z3868,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z1824 36),(R Z5205 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5381 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z485,Z3447,(R (R (R Z7648 u28 28) u44 44) u85 85),Z485⟩,⟨(R (R Z1312 u28 28) u58 58),(R u69 Z4200 69),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,(R (R Z5266 u102 102) u124 124),Z2083,Z2083⟩,⟨Z2677,(R Z5406 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3713,(R Z7799 u44 44),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u30 Z1455 30),(R (R u69 Z4364 69) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5296 u112 112) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z2827,(R (R Z5800 u112 112) u124 124),Z2827,Z2827⟩⟩,⟨⟨(R u84 Z997 84),Z3806,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u96 Z1640 96),(R u69 Z4696 69),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2405,(R Z5320 u112 112),Z2405,Z2405⟩,⟨(R u57 Z2947 57),(R (R Z6819 u28 28) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z3234 u61 61) u64 64),Z7079,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z3882,(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R u36 Z1831 36),Z5214,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2623,Z5391,Z2623,Z2623⟩⟩,⟨⟨Z529,Z3545,(R Z7690 u28 28),Z529⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4225 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2095 57),(R Z5275 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u84 Z2696 84),(R Z5413 u124 124),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z779 u32 32),Z3738,(R Z7813 u44 44),(R Z779 u32 32)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R u69 Z4408 69),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2306,(R Z5301 u124 124),Z2306,Z2306⟩,⟨Z2839,(R Z5854 u120 120),Z2839,Z2839⟩⟩,⟨⟨(R u84 Z1006 84),Z3830,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1726 36),(R (R (R u69 Z4732 69) u124 124) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2415,Z5336,Z2415,Z2415⟩,⟨(R u121 Z2963 121),(R Z6858 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3337,(R (R Z7385 u77 77) u101 101),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R u69 Z4044 69) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1879,(R Z5221 u127 127),Z1879,Z1879⟩,⟨Z2660,(R Z5396 u127 127),Z2660,Z2660⟩⟩,⟨⟨Z574,Z3579,(R (R Z7750 u28 28) u44 44),Z574⟩,⟨Z1391,(R (R u69 Z4244 69) u120 120),Z1391,Z1391⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5286,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z2738,(R (R Z5417 u124 124) u127 127),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z830 1),Z3760,(R (R Z7834 u101 101) u104 104),(R u1 Z830 1)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R u69 Z4548 69) u102 102) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5308 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R Z5868 u124 124) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u84 Z1021 84),Z3858,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z4948,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5369 u102 102),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨(R u57 Z3030 57),(R Z6864 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨Z456,Z3382,(R Z7577 u85 85),Z456⟩,⟨(R u121 Z1265 121),(R (R u69 Z4116 69) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2041 36),(R Z5260 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u36 Z2669 36),(R (R Z5401 u112 112) u124 124),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R Z620 u5 5),Z3675,(R (R Z7764 u28 28) u44 44),(R Z620 u5 5)⟩,⟨(R u84 Z1428 84),(R u69 Z4300 69),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2177,(R Z5291 u127 127),Z2177,Z2177⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z5750 u102 102) u120 120) u124 124),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z905 84),Z3778,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1572,(R (R u69 Z4644 69) u124 124),Z1572,Z1572⟩,⟨Z2401,(R (R Z5312 u124 124) u127 127),Z2401,Z2401⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6772 u77 77),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z1078 30),Z3862,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5198,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2535 121),Z5374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R u121 Z3060 121),(R (R Z6874 u44 44) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9660 ok9660)
