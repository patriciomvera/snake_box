import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s37600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 8560145015501272629268) (lf 57349)) (node (lf 6644097059) (lf 589868) (lf 6644097059) (lf 6644097059)) (node (lf 7449862223) (lf 8412697182392592056374) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 9372063007504822370404) (lf 974965) (lf 974965))) (node (node (lf 79174032212100) (lf 9328607276) (lf 7010483408616565243930) (lf 79174032212100)) (node (lf 12819226795) (lf 123158993305676) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1117015860944044090) (lf 1794139) (lf 1794139)) (node (lf 17114775742) (lf 828744803935240200) (lf 17114775742) (lf 17114775742))) (node (node (lf 14027071633) (lf 126452897726536) (lf 7010555471708161441828) (lf 14027071633)) (node (lf 34638576115739) (lf 4832313388) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 981896874993221704) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 74774173220872) (lf 3522861) (lf 3522861))) (node (node (lf 6107389979) (lf 136349643374616) (lf 999903583229689918) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 1117015860944044076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 9150566957436944203852) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473755) (lf 765688909849247756) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335429) (lf 918817896196046872) (lf 6125039690877872898070) (lf 1335429)) (node (lf 10846928735012479320070) (lf 116560447045686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298454544) (lf 9372062982216054931510) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 792721503602212896) (lf 1859763) (lf 1859763))) (node (node (lf 79174300680324) (lf 139647305891884) (lf 1044919782925172762) (lf 79174300680324)) (node (lf 1466419) (lf 14630469718) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 116553870278720) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 7453205256490795139080) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 1144026464867303500) (lf 909828290939273254) (lf 1220629)) (node (lf 69823350956063) (lf 125351036977196) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731139264581) (lf 119852807929928) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244351) (lf 6272559594774731063308) (lf 3244351) (lf 3244351))) (node (node (lf 1279072873855795220) (lf 918817891968040984) (lf 114361558220880) (lf 1279072873855795220)) (node (lf 57729796874249) (lf 918834384642457654) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288167125515646877738) (lf 1117009263874195540) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 1044912086343778316) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 1105984) (lf 7674611229068567592982) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 15033172026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 126450682888250) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 122053643190340) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 119856096297018) (lf 792721502729797664) (lf 1302673)) (node (lf 101167016476820) (lf 126458870415456) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232909938719) (lf 1080976068271767616) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162391) (lf 7674593206973476683784) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 1053962168901124186) (lf 7010555475006696325162) (lf 84023517546408279848181766)) (node (lf 175926223028256) (lf 954875276826345516) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 1035951066443415624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 7453160222693544607756) (lf 3227975) (lf 3227975))) (node (node (lf 12819112095) (lf 981868287690866712) (lf 1044943972181000260) (lf 12819112095)) (node (lf 129206509461699) (lf 1026920777310011446) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693613) (lf 1117012562409111638) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 7674539170375017906196) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 15301640203) (lf 8191210135125922136086) (lf 188423)) (node (lf 11068532859376786243596) (lf 16107044928) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295908500) (lf 1080980466318344250) (lf 14295908500) (lf 14295908500)) (node (lf 136905708339384) (lf 7674476113383164837896) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3288473613) (lf 125353654517824) (lf 1044923081460056096) (lf 3288473613)) (node (lf 135802102669479) (lf 136355548954736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144037465621381278) (lf 1144034160575987776) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 891813890416492552) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527668744) (lf 1144046255204073483) (lf 855780690787549232) (lf 1261025489527668744)) (node (lf 55530505150531) (lf 119852807929900) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108012517094375590) (lf 1144046255204073544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 7305631306099873546252) (lf 3244369) (lf 3244369))) (node (node (lf 35736342700049) (lf 1143997876692238360) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912724082829) (lf 7822338321638029361206) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 9150621008329054142554) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473785) (lf 7305676346494193844244) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548869) (lf 1105931) (lf 999880487445495828) (lf 548869)) (node (lf 15235063971) (lf 14630469676) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 9150593966940080570422) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 9150666053121420951658) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 9060401196) (lf 7674566195271317061658) (lf 106507)) (node (lf 62126769446957) (lf 131955086458956) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608357357895706) (lf 1080989262411497530) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 136348770959432) (lf 891813892295540772) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 123151745237036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 1053954470104891464) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 8560181037701221892104) (lf 3309873) (lf 3309873))) (node (node (lf 86871821664394) (lf 918817891967926296) (lf 114361557975108) (lf 86871821664394)) (node (lf 126457193447558) (lf 1117018059967332396) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957033582820) (lf 9150593979034708475980) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342687) (lf 7674638245168773726220) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 7305631311597431685142) (lf 1597575)) (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353741) (lf 5771886650) (lf 132506252353741) (lf 132506252353741)) (node (lf 958565) (lf 891800695404544032) (lf 958565) (lf 958565))) (node (node (lf 139275) (lf 954863185621057590) (lf 8191093047033168429088) (lf 139275)) (node (lf 1466515) (lf 15704342614) (lf 1466515) (lf 1466515)) (node (lf 6510321741) (lf 125351037042752) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 720650714552205320) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 1026937272601968724) (lf 101166210727974) (lf 14295408787)) (node (lf 96114251527134608588390430) (lf 136347495432236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 107598678076773038304280644) (lf 128649974693960) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 666609715228344332) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 1035911484024504344) (lf 936853181466968126) (lf 2214846491)) (node (lf 58829174317131) (lf 1008906378532044854) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772434602) (lf 8634085149367948017748) (lf 15772434602) (lf 15772434602)) (node (lf 3359083) (lf 1044912086746726412) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 1138760) (lf 7305703369191469744150) (lf 2483200005)) (node (lf 128654538793098) (lf 16107044922) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 139646433034298) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 5460866824533992112136) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 126453166161978) (lf 936849888300892192) (lf 1433739)) (node (lf 65424633159703) (lf 139653010145376) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658228184424395685918) (lf 981901273039798336) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 765686708007419912) (lf 3293463) (lf 3293463))) (node (node (lf 6715326495144419672198) (lf 1053965467436007520) (lf 101166478819370) (lf 6715326495144419672198)) (node (lf 4765294659) (lf 1026932871938015276) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1035953265466703944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408201) (lf 6272586616372495335436) (lf 3408201) (lf 3408201))) (node (node (lf 14966579355) (lf 1053925882802536472) (lf 1044949469739221060) (lf 14966579355)) (node (lf 8634004080183119200394) (lf 1144014369366474806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929871) (lf 1117018059967332438) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506545) (lf 720657308803399700) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 15436177510) (lf 999881586957123606) (lf 1237127)) (node (lf 4228259887) (lf 14227767368) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672278) (lf 136347495612474) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 131948912050187) (lf 8560181050895361425440) (lf 5435957257)) (node (lf 135802505322663) (lf 100059853537324) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332555735073) (lf 1053967664244621376) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 101164197462024) (lf 3211559) (lf 3211559))) (node (node (lf 101715094462601) (lf 10201022488) (lf 936845484885573680) (lf 101715094462601)) (node (lf 55531042086981) (lf 131948912230444) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 8412670172889455689804) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 720652913575460876) (lf 3391829) (lf 3391829))) (node (node (lf 123705863905425) (lf 8412724187497681911832) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758972044) (lf 9371864823832450269238) (lf 13758972044) (lf 13758972044)) (node (lf 62129722499121) (lf 9150666044325327929434) (lf 62129722499121) (lf 62129722499121)) (node (lf 3219847) (lf 7305703368091958116372) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 7674737328758622568468) (lf 548875)) (node (lf 12013887651) (lf 15704342572) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395977) (lf 8855464076158700388406) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 666609718516678668) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 123154631229484) (lf 8560081968405024210970) (lf 1155211)) (node (lf 11216124826914795126800) (lf 119860995244116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245001371) (lf 1117019159478976570) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 828747002958528520) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 981896878281670732) (lf 8191210142822503530532) (lf 12013707411)) (node (lf 35738356244535) (lf 131948912001068) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 981901273039798344) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 8560226073697495678984) (lf 3424567) (lf 3424567))) (node (node (lf 981871590588432522) (lf 1116976278525018136) (lf 909835988728627270) (lf 981871590588432522)) (node (lf 57729259987013) (lf 1080992560946429996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 9150611993433217990732) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 101164465553420) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 1138732) (lf 6272631657866327261206) (lf 1335443)) (node (lf 1035927981061849222) (lf 136351656640566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080987069898670284) (lf 126450682822714) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147495) (lf 855780694075883568) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1008906381418037302) (lf 7674593220167616217120) (lf 253963)) (node (lf 12416606357) (lf 123159932829786) (lf 12416606357) (lf 12416606357)) (node (lf 761933) (lf 136347495497792) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 738665110243147784) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 123154362794070) (lf 936839987327434790) (lf 954846693886673028)) (node (lf 105015575691422) (lf 5771952172) (lf 105015575691422) (lf 105015575691422)) (node (lf 15571132642) (lf 1008926169741606984) (lf 15571132642) (lf 15571132642)) (node (lf 3506497) (lf 8191020978444014092300) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 83567716073496) (lf 8191246185913173721150) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 1116992771199549494) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194667) (lf 8634112170965712289876) (lf 7584194667) (lf 7584194667)) (node (lf 3506539) (lf 7305586274501646270484) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 101165136642070) (lf 10000343173)) (node (lf 26941055131661) (lf 13690830912) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 1026932871938015290) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 6051162634893771505672) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 131950724382778) (lf 855771894694527008) (lf 1695879)) (node (lf 11437512780695877238806) (lf 136354743648356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 1144030862041055296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 792708305771692040) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 1080989264223535204) (lf 1044928579018194986) (lf 819742003734659206)) (node (lf 6644359235) (lf 1117004865827602476) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 1144039658134208584) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260747) (lf 7305604284502109274124) (lf 3260747) (lf 3260747))) (node (node (lf 8191210140627843104918) (lf 8265060162915189489688) (lf 909835983762571334) (lf 8191210140627843104918)) (node (lf 44535388921925) (lf 981884780365283382) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 1117024657037197398) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424627) (lf 6272631656766815633428) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40133852274697) (lf 16107266160) (lf 8191246163922941165590) (lf 40133852274697)) (node (lf 7449468971) (lf 15301640264) (lf 7449468971) (lf 7449468971)) (node (lf 16711852185) (lf 1035947767908483130) (lf 16711852185) (lf 16711852185)) (node (lf 1711434936395595868) (lf 828743704423596040) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 9731940489) (lf 112159514787912) (lf 936836690805915680) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1008906378532012076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323032608) (lf 1053968763756265536) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 7674701293364533772296) (lf 3326247) (lf 3326247))) (node (node (lf 10268876937) (lf 116558433779736) (lf 8191246178216592326704) (lf 10268876937)) (node (lf 97926681079912863791333380) (lf 1026940568519524396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 9150539935839179931724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539285) (lf 828753600296828940) (lf 3539285) (lf 3539285))) (node (node (lf 123156108132496) (lf 9150611964845915668504) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436465223) (lf 9150539923744552026166) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488242360368) (lf 9371972933313251541088) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3441021) (lf 855785094202769428) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212203544) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 12214288438) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192777) (lf 9150620988537844842550) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 792710508083281932) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 128652189450284) (lf 936849887898239002) (lf 1155085)) (node (lf 131953275027600) (lf 128657088397396) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489179290) (lf 1117024657037197370) (lf 122060489179290) (lf 122060489179290)) (node (lf 3514795) (lf 828750301493461000) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 1053954472319729740) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 35738356211759) (lf 112155286831148) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 1053958868151468104) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955))) (node (node (lf 1812111373) (lf 9150404799263056248856) (lf 108864000081990) (lf 1812111373)) (node (lf 57729259986953) (lf 1144046255204073516) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 9150639015030982262860) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 101164465897484) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 1105978) (lf 828753600967917590) (lf 1089541)) (node (lf 58827831877675) (lf 13690830906) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898653840) (lf 5771952186) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800663) (lf 12348989508) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 9328656442) (lf 792721499911225376) (lf 647215)) (node (lf 1515685) (lf 131956025983066) (lf 1515685) (lf 1515685)) (node (lf 69825498701911) (lf 981896874993221696) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7010510420318724866056) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 139647037456470) (lf 8191246172719034187814) (lf 47832447049751)) (node (lf 1144019320927797406) (lf 126450682888236) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15571132580) (lf 1080983764853276744) (lf 15571132580) (lf 15571132580)) (node (lf 3195205) (lf 6051207673089068548108) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 1116976278525181976) (lf 8560289153779092930622) (lf 6375596055)) (node (lf 129206509478091) (lf 954863182198341686) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194661) (lf 9150666041026793046100) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 1044936278686892054) (lf 11074183301)) (node (lf 26941055082509) (lf 15033172032) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879316) (lf 1117004865827602490) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307144808) (lf 828739306377019400) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 7600842271574581133446) (lf 112159514787904) (lf 8560145022098342395936) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479630) (lf 1008926169741606976) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 8560081958509419560968) (lf 3440925) (lf 3440925))) (node (node (lf 18143619768329) (lf 1080992562758418538) (lf 891813893100847152) (lf 18143619768329)) (node (lf 14161633475) (lf 1026937269984591916) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963206) (lf 1144040757645852744) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3457357) (lf 6493974566855176880140) (lf 3457357) (lf 3457357))) (node (node (lf 6509830169) (lf 9150539907251877609496) (lf 999907976310145094) (lf 6509830169)) (node (lf 100344827939109294114947140) (lf 1053942375476953142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332299202606) (lf 9150593986731289870426) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3375481) (lf 7305658332095684329492) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143286557491204) (lf 17046683659) (lf 936831193247776790) (lf 9740205143286557491204)) (node (lf 11879702699) (lf 16643981384) (lf 11879702699) (lf 11879702699)) (node (lf 136354475966616) (lf 1144034160575987770) (lf 136354475966616) (lf 136354475966616)) (node (lf 14093884496544902529086) (lf 8191020976244990836744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715081) (lf 119856096297032) (lf 828755800930730020) (lf 10805715081)) (node (lf 16711622839) (lf 1080963973643681836) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 1117024657037197376) (lf 15101206689) (lf 15101206689)) (node (lf 3309867) (lf 891787497708224520) (lf 3309867) (lf 3309867))) (node (node (lf 12416458905) (lf 125354526933016) (lf 8560289146082511536176) (lf 12416458905)) (node (lf 56630687948871) (lf 1144034160575987756) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040712) (lf 1117004865827684428) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490135) (lf 7010528436916257636364) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 1035927976699150390) (lf 6375989323) (lf 6375989323)) (node (lf 16175136944) (lf 9150621013826612281444) (lf 16175136944) (lf 16175136944)) (node (lf 3359103) (lf 1044936278552674324) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 891794094777991188) (lf 90117)) (node (lf 11208532131) (lf 13690830892) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 8855419040162426601526) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 9150639029324633423974) (lf 958563) (lf 958563))) (node (node (lf 83572078723204) (lf 9328656428) (lf 720660607338283034) (lf 83572078723204)) (node (lf 12819226791) (lf 125358016593996) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1144037459110920250) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 7010438362724686807048) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14027202705) (lf 128652189450312) (lf 8560081973902582349860) (lf 14027202705)) (node (lf 34638576050203) (lf 112155286781996) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1008918473160097864) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 7453376393276635529224) (lf 3178801) (lf 3178801))) (node (node (lf 50031738740763) (lf 139648178307096) (lf 1044939579503476798) (lf 50031738740763)) (node (lf 127007486173379) (lf 1035953265466703916) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803301) (lf 9371927886321861476428) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490139) (lf 828759097855049740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597573) (lf 83571944112152) (lf 6493974572352735019030) (lf 1597573)) (node (lf 10847144907794593103878) (lf 12214517814) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 4832362554) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 101165808132128) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 100064618348598) (lf 8560199061995336056858) (lf 918813498284261508)) (node (lf 3959873587) (lf 15033172054) (lf 3959873587) (lf 3959873587)) (node (lf 6241869901) (lf 5771952192) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 7674566185375712411656) (lf 3227913) (lf 3227913))) (node (node (lf 5704458261) (lf 116557292945492) (lf 936849888703545382) (lf 5704458261)) (node (lf 34638576148511) (lf 126450682822700) (lf 34638576148511) (lf 34638576148511)) (node (lf 59930162520133) (lf 123151745466440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277119) (lf 6493920523659648335884) (lf 3277119) (lf 3277119))) (node (node (lf 1279072873855795212) (lf 83568655548440) (lf 122058139615326) (lf 1279072873855795212)) (node (lf 12101532530700077023300) (lf 954863182198292534) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 109412288176132714901618730) (lf 8265123246295321624660) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408231) (lf 7453376395475658784780) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 524299) (lf 8560054944608236683286) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 15301640250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 128649974579258) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 122054045843524) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 123154631229498) (lf 855785095008075808) (lf 1433745)) (node (lf 1499191) (lf 128657893703776) (lf 1499191) (lf 1499191)) (node (lf 69825364418639) (lf 1117004865827602496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 8191102041038283653128) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 7305703380186586021930) (lf 84023517546408279781031942)) (node (lf 1441187619047604256) (lf 112155958018092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65428391780423) (lf 1080987063388209224) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7674521151578461880332) (lf 3260743) (lf 3260743))) (node (node (lf 14966595743) (lf 1008889885857742872) (lf 108859033698372) (lf 14966595743)) (node (lf 129207314800843) (lf 1035927976698970166) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 1026943867054456918) (lf 7315497005) (lf 7315497005)) (node (lf 3441009) (lf 6272613642368306118676) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 15301959780) (lf 891795194289618966) (lf 319495)) (node (lf 1433647) (lf 16643981376) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1117009263874179130) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8190984947447971807240) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 126452897726528) (lf 87968312754208) (lf 5435957261)) (node (lf 105015642841255) (lf 139654083887216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144036915530023070) (lf 1026943867054456896) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 936849886690279432) (lf 3277089) (lf 3277089))) (node (node (lf 10268893333) (lf 1144046256076603504) (lf 8560145030894435418160) (lf 10268893333)) (node (lf 46734412161093) (lf 123151745466412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1144050653250650184) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 7453205258689818394636) (lf 3293521) (lf 3293521))) (node (node (lf 53330676293657) (lf 8265123213309972791320) (lf 53330676293657) (lf 53330676293657)) (node (lf 13960323274) (lf 8043699250522946633782) (lf 13960323274) (lf 13960323274)) (node (lf 62129856913457) (lf 9371981937213971415130) (lf 62129856913457) (lf 62129856913457)) (node (lf 3506553) (lf 7674611227969055965204) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548871) (lf 9060401163) (lf 1044916484390289428) (lf 548871)) (node (lf 11476983971) (lf 15033172012) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 9371954895824997842998) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 9372063010803357253738) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 5771722763) (lf 828753601236353050) (lf 221195)) (node (lf 62125695672337) (lf 136353133035596) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584816600607743361050) (lf 1117018059967332410) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 8191029983444245594120) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 139647037456456) (lf 936849888569327652) (lf 5570224147)) (node (lf 11585104751532957843482) (lf 125351036928044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772459235) (lf 1080976068271767624) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 891787500392595464) (lf 3326257) (lf 3326257))) (node (node (lf 981871590588432522) (lf 1008889885857513496) (lf 122058139484228) (lf 981871590588432522)) (node (lf 126457663250566) (lf 1144039658134208556) (lf 126457663250566) (lf 126457663250566)) (node (lf 136355080093924) (lf 9371954907919625748556) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375457) (lf 8560081960708442816524) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204363) (lf 1053925885017407512) (lf 7674566193072293806102) (lf 1204363)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085556881) (lf 119852807749690) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 1044923082332766240) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 100064618528822) (lf 828753601639006240) (lf 253969)) (node (lf 12282388643) (lf 16107044950) (lf 12282388643) (lf 12282388643)) (node (lf 794717) (lf 126450682888256) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 10268876933) (lf 1035944471588290644) (lf 855775193229410342) (lf 10268876933)) (node (lf 96114251522628260181950494) (lf 139646432968748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 107598678076773038304280612) (lf 131948912230472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 7305577262904345001996) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 1080947480969297944) (lf 999903577189679166) (lf 2214846487)) (node (lf 58829979623499) (lf 1026920777309962294) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772237994) (lf 9150593983432754987092) (lf 15772237994) (lf 15772237994)) (node (lf 3391851) (lf 6493929535256949604372) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 7674638250666331865110) (lf 4630683653)) (node (lf 128654337392778) (lf 16643981370) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 954875276826345530) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 5534653800828964536328) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 128649974464523) (lf 999900283084193824) (lf 1695883)) (node (lf 11437260579116744491030) (lf 126459138850916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195727) (lf 1008922871206674496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 7305676339897124077576) (lf 3326231) (lf 3326231))) (node (node (lf 711652314142883974) (lf 1080987065200279648) (lf 891813892698193962) (lf 711652314142883974)) (node (lf 5033730115) (lf 1035940071326973996) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 1053967664244621384) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162443) (lf 828747003226963980) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 1080947480969412632) (lf 1044957166320730180) (lf 12819095703)) (node (lf 8634058124478226456714) (lf 918834384642572342) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 1144039658134208598) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539313) (lf 7305631310497920057364) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 15704612970) (lf 1044917583901917206) (lf 1368199)) (node (lf 7449485359) (lf 704584) (lf 7449485359) (lf 7449485359)) (node (lf 12618104419007622332438) (lf 139646433148986) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007725) (lf 5903624711100845686792) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 131950724382784) (lf 891800694532128800) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 100060390408236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 1080989262411497536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 855758700554993672) (lf 3227943) (lf 3227943))) (node (node (lf 10268893321) (lf 10201071640) (lf 999895880608284720) (lf 10268893321)) (node (lf 55530505150469) (lf 136347495612460) (lf 55530505150469) (lf 55530505150469)) (node (lf 66528037642343) (lf 8486457149184428113996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 828752500785184780) (lf 3424597) (lf 3424597))) (node (node (lf 88521290481808) (lf 8855446045267516456984) (lf 88521290481808) (lf 88521290481808)) (node (lf 13960323212) (lf 8043735279319965663286) (lf 13960323212) (lf 13960323212)) (node (lf 62129454063665) (lf 9372026973210245202010) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375485) (lf 7674638249566820237332) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 10200743947) (lf 8191246162823429537812) (lf 286739)) (node (lf 15235113123) (lf 16107044908) (lf 15235113123) (lf 15235113123)) (node (lf 62127843418185) (lf 9150611981338590085174) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 666609718919331852) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 125351036813323) (lf 855785094605422618) (lf 1269899)) (node (lf 11216124835161333678096) (lf 123159530176596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410684874907) (lf 1144040757645852730) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 693629113969360904) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 8560145024297365651492) (lf 14161191059)) (node (lf 35738356244527) (lf 136347495383084) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1008922871206674504) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 8560289124092278980616) (lf 3522871) (lf 3522871))) (node (node (lf 2214813717) (lf 819738698957897752) (lf 936857586492899398) (lf 2214813717)) (node (lf 40136939708425) (lf 1117021358502264876) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084387) (lf 9371972922318135263308) (lf 61030211084387) (lf 61030211084387)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 12214919222) (lf 6493992586751244533782) (lf 1597587)) (node (lf 1035927981531652230) (lf 139650191573046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1008921229322190992) (lf 136347495432250) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 936845487368699952) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1035927978913873974) (lf 6494019613846566944800) (lf 385035)) (node (lf 1466533) (lf 125358956118106) (lf 1466533) (lf 1466533)) (node (lf 1826911) (lf 139646433034304) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7674584199774221926408) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 126452897726550) (lf 999890383050145830) (lf 1237015)) (node (lf 139650796011694) (lf 119852807815212) (lf 139650796011694) (lf 139650796011694)) (node (lf 127558718603428) (lf 1026940568519524424) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522881) (lf 8559955859918876213260) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 918817891968090136) (lf 8560181067388035842110) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1144014369366425654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 9150621005030519259220) (lf 7315742821) (lf 7315742821)) (node (lf 3162479) (lf 8559964871516177481748) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074084997) (lf 1106006) (lf 891813891356016662) (lf 11074084997)) (node (lf 59926672416811) (lf 14227767360) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 1035940071326974010) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 6124949611188743929864) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 136348770959418) (lf 7305766425083811184672) (lf 1433759)) (node (lf 11437512784544503480342) (lf 139653278580836) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202833862815) (lf 123151745466432) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 7305703361494888349704) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 1144039658134208523) (lf 891806192090267690) (lf 1253401)) (node (lf 13624729795) (lf 1144026463994478636) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1053968763756265544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293515) (lf 7674539165976971395084) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 8412634115505134338072) (lf 8191291226307494019142) (lf 1318945)) (node (lf 44535388921869) (lf 1008906378532159542) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1144050653250650198) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506547) (lf 6493992585651732906004) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9739988966106397196292) (lf 16644104312) (lf 8560181045397803286550) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 15435874376) (lf 4228243495) (lf 4228243495)) (node (lf 16711950489) (lf 1053962166686400570) (lf 16711950489) (lf 16711950489)) (node (lf 2089087) (lf 666607516205088776) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 116553870278663) (lf 8560289137286418513952) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1026920777309929516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321425) (lf 1117019159478976576) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 8191210127429340741640) (lf 3162411) (lf 3162411))) (node (node (lf 12416393365) (lf 10201251864) (lf 8560181059691454447664) (lf 12416393365)) (node (lf 1630279) (lf 1053962166686400556) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 9371900864724097204300) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359063) (lf 747674508521160716) (lf 3359063) (lf 3359063))) (node (node (lf 1008894837821472912) (lf 9150620972045170425880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 9371900852629469298742) (lf 6376005711) (lf 6376005711)) (node (lf 13577312604388730732592) (lf 9150621011627589025888) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3473789) (lf 101165002424340) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 83572212318232) (lf 936830093736149012) (lf 1106053)) (node (lf 15369281669) (lf 12214337590) (lf 15369281669) (lf 15369281669)) (node (lf 101553310987325458780586000) (lf 9371981917422762115126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 792710508485935116) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 131950724382764) (lf 855768596159643674) (lf 42334217707533)) (node (lf 131953275027600) (lf 131955623329876) (lf 131953275027600) (lf 131953275027600)) (node (lf 120410617757850) (lf 1144046255204073530) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 7010483398720960593928) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 1080976068271767563) (lf 855785095410728998) (lf 12013756563)) (node (lf 35738356211743) (lf 116553870213164) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 1080980466318344264) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 5903624713299868942348) (lf 3473723) (lf 3473723))) (node (node (lf 2214764557) (lf 9371765728147973521432) (lf 936859785516154954) (lf 2214764557)) (node (lf 57729796874309) (lf 1144050653250650156) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 9371999943915899535436) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 855760899578249228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 475147) (lf 747680006079299606) (lf 872488965)) (node (lf 58827831894059) (lf 14227767354) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 119852807815226) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 12349038660) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 9328721978) (lf 7305703374689027883040) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 136354072559706) (lf 1515669) (lf 1515669)) (node (lf 69825498701855) (lf 1008918473160097856) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 747672309497905160) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 139646433148939) (lf 891803993067012134) (lf 84022336846697872777953286)) (node (lf 1144019320927797406) (lf 128649974579244) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892455) (lf 1117012562409111624) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 6272568601973985820684) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 1143997876692058136) (lf 909835981346619460) (lf 6375858207)) (node (lf 120410282221763) (lf 100061330014262) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194637) (lf 1026940568519524438) (lf 7584194637) (lf 7584194637)) (node (lf 3309935) (lf 7010456383720266088468) (lf 3309935) (lf 3309935)))) (node (node (node (lf 738671712145571973) (lf 15033491552) (lf 855766397136388118) (lf 738671712145571973)) (node (lf 11068532859376786292772) (lf 15301640256) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 1144026463994478650) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130793) (lf 630578719186059272) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187857) (lf 116557561364544) (lf 891800691847757856) (lf 1187857)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 1026940568519524416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 792708308590264328) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 936849889374634032) (lf 18143619751945)) (node (lf 15235375299) (lf 1053958868151468076) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 1080992560946430024) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490125) (lf 828750301761896460) (lf 3490125) (lf 3490125))) (node (node (lf 4362346513) (lf 981868287690981400) (lf 1044943972583931974) (lf 4362346513)) (node (lf 100344827939109294114947084) (lf 1080963973643829302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110621361574202983892762670) (lf 9371954915616207143002) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408249) (lf 747678909386244116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205143287027277830) (lf 17046790270) (lf 8560289131788860375062) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 17046683720) (lf 11879702695) (lf 11879702695)) (node (lf 16644735128) (lf 1026943867054456890) (lf 16644735128) (lf 16644735128)) (node (lf 14093884496544902398014) (lf 8559955857719852957704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456905) (lf 123154362794056) (lf 7010528450110397169700) (lf 11879456905)) (node (lf 136901614297241) (lf 1116992771199516716) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709957996704) (lf 1144050653250650176) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375405) (lf 936823494653018120) (lf 3375405) (lf 3375405))) (node (node (lf 12416393353) (lf 126454038577176) (lf 104465953226814) (lf 12416393353)) (node (lf 98530627489893313900199942) (lf 1026943867054456876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 1144026463994560588) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359067) (lf 7305676342096147333132) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 12214255660) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1116992771199778870) (lf 7449731147) (lf 7449731147)) (node (lf 132506722107568) (lf 8855491123045232099428) (lf 132506722107568) (lf 132506722107568)) (node (lf 3383707) (lf 855765297624760340) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 909808493555908628) (lf 155653)) (node (lf 11476967587) (lf 14227767340) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 9371927874227233570870) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 9150666050922397696102) (lf 1007735) (lf 1007735))) (node (node (lf 83572548509830) (lf 9328721964) (lf 7305631313796454940698) (lf 83572548509830)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 1035953265466703930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114579134) (lf 675614715459846152) (lf 17114579134) (lf 17114579134))) (node (node (lf 1204243) (lf 136347495497735) (lf 855785095276511268) (lf 1204243)) (node (lf 32439015923739) (lf 116553870164012) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1026932871938015304) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569))) (node (node (lf 50031738707987) (lf 83567179038744) (lf 104465953570878) (lf 50031738707987)) (node (lf 113263053914246) (lf 1053967664244621356) (lf 113263053914246) (lf 113263053914246)) (node (lf 1117024664621465828) (lf 8412724216084984234060) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277151) (lf 7010555458514021908492) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 981868290710913048) (lf 828750302432985110) (lf 1204359)) (node (lf 10847144912193109417990) (lf 119858981978166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132505178595533) (lf 112155286831162) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 101165808181280) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112159850864778) (lf 100064618414134) (lf 8560226083593100328986) (lf 112159850864778)) (node (lf 1499315) (lf 15301640278) (lf 1499315) (lf 1499315)) (node (lf 761947) (lf 119852807815232) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 8191075019440519381000) (lf 3260681) (lf 3260681))) (node (node (lf 5704425477) (lf 1008922874092453972) (lf 999900283486847014) (lf 5704425477)) (node (lf 69823216705591) (lf 128649974513708) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971973) (lf 125351037157448) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309887) (lf 828743704692031500) (lf 3309887) (lf 3309887))) (node (node (lf 1279072873855746060) (lf 981868287690752024) (lf 127555697754216) (lf 1279072873855746060)) (node (lf 1663051) (lf 100061329965110) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 8855419056655101018196) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457383) (lf 7674737324360576057356) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 1138752) (lf 765694407407386646) (lf 2483134469)) (node (lf 95668988559498) (lf 15435874362) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839151123) (lf 131948912115770) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 127551604064324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 125351036928011) (lf 101165807730720) (lf 1695889)) (node (lf 30239992635415) (lf 131956428636256) (lf 30239992635415) (lf 30239992635415)) (node (lf 105784551419033653416149022) (lf 1144026463994478656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 8560036922513145774088) (lf 3227927) (lf 3227927))) (node (node (lf 100615582834835) (lf 1026943869671735392) (lf 7453277332776530870314) (lf 100615582834835)) (node (lf 175926222913568) (lf 981896874993221676) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 1117015860944044104) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 675616917301673996) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 1026904284635660312) (lf 1044946171204288580) (lf 10671579287)) (node (lf 129207314768067) (lf 1080963973643763766) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 1035951066443415638) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457393) (lf 828750302298767380) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 15436144742) (lf 909809593067536406) (lf 581639)) (node (lf 3288719403) (lf 17046683712) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1144030862041055290) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 630578722004631560) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 126453166161984) (lf 7674737335355692335136) (lf 2214731785)) (node (lf 105015642841239) (lf 139654620758136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1117015860944044096) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 999900281473581064) (lf 3195173) (lf 3195173))) (node (node (lf 101715631349911) (lf 10200907800) (lf 855780693606121520) (lf 101715631349911)) (node (lf 55530505183301) (lf 125351037157420) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 8043735291414593568844) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 7674566187574735667212) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 9150566928849641881624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114362968260748) (lf 8486421108292781178934) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856716849) (lf 9150639022727563657306) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539321) (lf 765693307895758868) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 123154362793995) (lf 81371242987540) (lf 155659)) (node (lf 12013854883) (lf 15301640236) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 8486529194683838267446) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 9372063014101892137072) (lf 1007715) (lf 1007715))) (node (node (lf 352267) (lf 119856096297004) (lf 6494019610548032061466) (lf 352267)) (node (lf 62126769446929) (lf 139651667968076) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066955) (lf 1144039658134208570) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 8559964864919107715080) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 954875280248963148) (lf 101166076510244) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 126450682773548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 1117004865827602504) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7674755336560062316552) (lf 3359031) (lf 3359031))) (node (node (lf 119857371897994) (lf 1026904284635430936) (lf 127555697705028) (lf 119857371897994)) (node (lf 1035941177349128326) (lf 1080990361923141676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 8634103159368411021388) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408225) (lf 792710507613519884) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 8560009908611962896406) (lf 1335435)) (node (lf 819750800901554310) (lf 128655075131446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132505178579089) (lf 123151745286202) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 101166210834470) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 981884783653765174) (lf 747685503637438496) (lf 385041)) (node (lf 12282388627) (lf 16643981398) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 128649974579264) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 6493992579054663139336) (lf 3195149) (lf 3195149))) (node (node (lf 14295441557) (lf 1080980468130512980) (lf 8560145025396877279270) (lf 14295441557)) (node (lf 140200551833775) (lf 112155286896684) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304034852) (lf 136347495612488) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 7453151215494289850380) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 1116976278525132824) (lf 1044939574134472766) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 1035927976698921014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 8634103163766457532500) (lf 129207784521898) (lf 129207784521898)) (node (lf 3441003) (lf 828744804740546580) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 792716005171658774) (lf 4630814725)) (node (lf 1053937981793255562) (lf 17046683706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 981896874993221690) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 128652189450298) (lf 1044936279357980704) (lf 1302663)) (node (lf 11437512784544503578662) (lf 128658162139236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862875) (lf 1026937269984591936) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424537) (lf 828759097586614280) (lf 3424537) (lf 3424537))) (node (node (lf 819738705199775878) (lf 1035953267681312868) (lf 936849888971980842) (lf 819738705199775878)) (node (lf 5033746499) (lf 1053954470104891436) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 1080989262411497544) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 7010456379322219577356) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 1116976278525247512) (lf 127550731649092) (lf 14966579351)) (node (lf 8634058124478159274122) (lf 954863182198407222) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 1144040757645852758) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359091) (lf 7674566191972782178324) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 16107044871) (lf 82470754615318) (lf 1630343)) (node (lf 3154468903) (lf 14630469704) (lf 3154468903) (lf 3154468903)) (node (lf 16711950549) (lf 1008926169741606970) (lf 16711950549) (lf 16711950549)) (node (lf 1007709) (lf 6124985639985762959368) (lf 1007709) (lf 1007709))) (node (node (lf 5436088337) (lf 139647305891904) (lf 8191291205416773091360) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 918834384642424876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 1117018059967332416) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 12416393367) (lf 10201137176) (lf 1044931877553078320) (lf 12416393367)) (node (lf 55531042021381) (lf 139646433148972) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454243913) (lf 8634031101774372962380) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473749) (lf 7010501415318493364236) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821472912) (lf 9150593950447406153752) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 8855464099248444571744) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391869) (lf 8560081965106489327636) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 8560181044298291658772) (lf 548883)) (node (lf 1351717) (lf 16643981356) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 9371972910223507357750) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 720652914045222924) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 125353654517804) (lf 101165405077530) (lf 1400971)) (node (lf 11879694480) (lf 125358553464916) (lf 11879694480) (lf 11879694480)) (node (lf 122060489244874) (lf 1117021358502264890) (lf 122060489244874) (lf 122060489244874)) (node (lf 3449251) (lf 6125039683181291503624) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 1026932874287022156) (lf 828755801064947750) (lf 10403111059)) (node (lf 35738356244511) (lf 139646432919596) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 1026937269984591944) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 1044909887723470856) (lf 3359035) (lf 3359035))) (node (node (lf 2214813709) (lf 819738699360550936) (lf 999907981276201030) (lf 2214813709)) (node (lf 57729796874311) (lf 1144042956669141036) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084331) (lf 9371981929517390020684) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539297) (lf 936849886958714892) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 12214255627) (lf 828752501456273430) (lf 1597603)) (node (lf 8486322024707295297670) (lf 524346) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360118928) (lf 112155286896698) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 1044931878828441648) (lf 8121147447) (lf 8121147447))) (node (node (lf 647179) (lf 1080963973643681803) (lf 765699904965525536) (lf 647179)) (node (lf 1466517) (lf 126458467762266) (lf 1466517) (lf 1466517)) (node (lf 53332690034775) (lf 954875276826345536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 6494001586253917896712) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 131950455947350) (lf 7453376409769309945894) (lf 47830836387863)) (node (lf 139650796011678) (lf 123151745351724) (lf 139650796011678) (lf 139650796011678)) (node (lf 127558718603428) (lf 1035947767908483144) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 666609718046916620) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 981868287690801176) (lf 8191291221909447508030) (lf 6375596059)) (node (lf 113813212455107) (lf 100060390490166) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 8855491114249139077204) (lf 7315742797) (lf 7315742797)) (node (lf 3244399) (lf 5903651739295679725588) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 1138774) (lf 936849887629803542) (lf 10000375941)) (node (lf 24741897609229) (lf 704576) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 1053954470104891450) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583272) (lf 6272523563778688778248) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 139647305891898) (lf 7674701306558673305632) (lf 1695903)) (node (lf 105015777091763) (lf 128658296356966) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612367) (lf 136347495612480) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 7453277314084833198088) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768341) (lf 1144039659006836836) (lf 855785096081817648) (lf 18143619768341)) (node (lf 14161600707) (lf 981901273039798316) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1080990361923141704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 8559982881516640485388) (lf 3342667) (lf 3342667))) (node (node (lf 4362346527) (lf 8855355973274968883224) (lf 8560226107782356140102) (lf 4362346527)) (node (lf 42336231399437) (lf 1026920777310076982) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 8412724223781565628506) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539315) (lf 828753600833699860) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760533807327459983364) (lf 16643981323) (lf 7674755344256643710998) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 15704342600) (lf 7449468967) (lf 7449468967)) (node (lf 16644833492) (lf 1080983764853276730) (lf 16644833492) (lf 16644833492)) (node (lf 69826438225983) (lf 7305577260705321746440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 116553870278667) (lf 1044923081863004192) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1035927976698888236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 1144040757645852736) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 8560145008904202862600) (lf 3195179) (lf 3195179))) (node (node (lf 101715631349897) (lf 119856968712216) (lf 891809490625151024) (lf 101715631349897)) (node (lf 47834058006599) (lf 1080983764853276716) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1026932871938097228) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 6494019602851450667020) (lf 3408215) (lf 3408215))) (node (node (lf 123156108083344) (lf 9150638986443679940632) (lf 123156108083344) (lf 123156108083344)) (node (lf 7449747535) (lf 1008906378532274230) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 9371981940512506298464) (lf 132506789224625) (lf 132506789224625)) (node (lf 3506557) (lf 891813891221798932) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 83571943997464) (lf 1044916484793237524) (lf 1138821)) (node (lf 125355399856260) (lf 12214403126) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901283135817486237712) (lf 9150639002936354357302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 855760903269236748) (lf 2023603) (lf 2023603))) (node (node (lf 5167751181) (lf 136348770959404) (lf 8191210137324945391642) (lf 5167751181)) (node (lf 131953275027600) (lf 136353669906516) (lf 131953275027600) (lf 131953275027600)) (node (lf 999919527894007962) (lf 1144050653250650170) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 720650711733633032) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 1080976070084001868) (lf 101166210383910) (lf 14161240211)) (node (lf 69823350956087) (lf 5771886636) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1117009263874179144) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 6051198665889813790732) (lf 3506491) (lf 3506491))) (node (node (lf 6241394709) (lf 83567179153432) (lf 999913478834339920) (lf 6241394709)) (node (lf 44535120437257) (lf 100059853570102) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 9150666036628746534988) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 7674701295563557027852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 1138746) (lf 6494019608349008805910) (lf 1409359877)) (node (lf 58827831861283) (lf 704570) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 123151745351738) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 122058139672670) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 112155286781963) (lf 7674638256163890004000) (lf 1187979)) (node (lf 12416491669) (lf 139652607492186) (lf 12416491669) (lf 12416491669)) (node (lf 52232909938767) (lf 1035940071326974016) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 7305658325498614562824) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 1008926172627337306) (lf 8560289140584953397286) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 131948912115756) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 1144034160575987784) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 6493929530858903093260) (lf 3162439) (lf 3162439))) (node (node (lf 10805829787) (lf 918817891968155672) (lf 936857579513495620) (lf 10805829787)) (node (lf 129206375243971) (lf 981884780365217846) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194605) (lf 1035947767908483158) (lf 7584194605) (lf 7584194605)) (node (lf 3342703) (lf 693635711039127572) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 15033171979) (lf 7305766419586253045782) (lf 1105927)) (node (lf 11068532859376786292748) (lf 15435874368) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308438262509764628) (lf 981901273039798330) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130745) (lf 7305541231908302716936) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 119856096297024) (lf 936836688792551456) (lf 1140957193)) (node (lf 135802505339063) (lf 131957099724906) (lf 135802505339063) (lf 135802505339063)) (node (lf 1144037465621479582) (lf 1080983764853276736) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522845) (lf 855785093397463048) (lf 3522845) (lf 3522845))) (node (node (lf 1261025489527685140) (lf 1144042956669141003) (lf 1044936280431722544) (lf 1261025489527685140)) (node (lf 1017928978064261315) (lf 1080980466318344236) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1044962122311188646) (lf 1117021358502264904) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178833) (lf 7010483400919983849484) (lf 3178833) (lf 3178833))) (node (node (lf 6509830161) (lf 1008889885857857560) (lf 8560289163674697580624) (lf 6509830161)) (node (lf 100344827939107644646129676) (lf 1116992771199664182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 8855464095949909688410) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 6494019607249497178132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 684626317392527492) (lf 3892674567) (lf 6272613645666841002010) (lf 684626317392527492)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 16644833432) (lf 1053965465221333050) (lf 16644833432) (lf 16644833432)) (node (lf 14093884496544365527102) (lf 666607519023661064) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940553) (lf 123154631229512) (lf 8560054952304818077732) (lf 14026940553)) (node (lf 16711622809) (lf 1144014369366392876) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 954875276826345544) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 999873890375729160) (lf 3391789) (lf 3391789))) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 891817192172601406) (lf 6789122479188201341064)) (node (lf 98531217785703672605851654) (lf 1053965465221333036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 8634058123372137234508) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 7453250294686092181516) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 475180) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 1144014369366655030) (lf 6375989319) (lf 6375989319)) (node (lf 16174940336) (lf 9150639028225121796196) (lf 16174940336) (lf 16174940336)) (node (lf 3408255) (lf 7305766418486741418004) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 83571943604235) (lf 936830091722784788) (lf 286725)) (node (lf 12013838499) (lf 704556) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 8486511180285328752694) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 9372063008604333998182) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 116553870049291) (lf 7453205266386399789082) (lf 1138699)) (node (lf 35737416605713) (lf 128656551526476) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357961242) (lf 1053967664244621370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243140798) (lf 7305586267904576503816) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1543675923) (lf 136347495497739) (lf 101166076166180) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 119852807700524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459523) (lf 1035940071326974024) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 8191246156226359771144) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897410068490) (lf 83567715909656) (lf 108863999754308) (lf 85232590957989897410068490)) (node (lf 1035941177349128326) (lf 1080989262411497516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 8634085144969901506636) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 792710504794947596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 981868290979348504) (lf 720658408315027478) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353743) (lf 116553870213178) (lf 132506252353743) (lf 132506252353743)) (node (lf 991349) (lf 891800695001890848) (lf 991349) (lf 991349))) (node (node (lf 112159649513604) (lf 918834388870463542) (lf 828752502127362080) (lf 112159649513604)) (node (lf 1466531) (lf 15435874390) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 123151745351744) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8560009900915381501960) (lf 3293449) (lf 3293449))) (node (node (lf 10268876947) (lf 1026937272333533268) (lf 1044936279760633894) (lf 10268876947)) (node (lf 96111964126363120197550110) (lf 131948912050220) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 126450683002952) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1026904284635545624) (lf 891817184522174526) (lf 1302559)) (node (lf 50033081294923) (lf 981884780365168694) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772434634) (lf 9150566961834990714964) (lf 15772434634) (lf 15772434634)) (node (lf 3309929) (lf 936825695689637900) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 1105992) (lf 792716002353086486) (lf 4630618117)) (node (lf 1053937981793255562) (lf 15704342586) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 136347495497786) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 1044943973456347206) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 125353654517818) (lf 891813892027105312) (lf 1302667)) (node (lf 34638307581975) (lf 136354475212896) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 116554004594752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 6494019600652427411464) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 1035951068926492768) (lf 8560081977201117233194) (lf 100615985504407)) (node (lf 1597507) (lf 1008918473160097836) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1144037459110920264) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 5903651734897633214476) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 1035911484024619032) (lf 999913472794427460) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 1116992771199598646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 1117015860944044118) (lf 69826572574827) (lf 69826572574827)) (node (lf 3482023) (lf 7010483405318030360596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 15435874315) (lf 936831191234412566) (lf 1122439)) (node (lf 3288719399) (lf 13690830920) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672326) (lf 131948912230458) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007707) (lf 5534689829625983565832) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 128652189450304) (lf 8191246169420499304480) (lf 3288473609)) (node (lf 105015642742935) (lf 100059450884140) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 1144037459110920256) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 1044936277747367944) (lf 3162407) (lf 3162407))) (node (node (lf 10805780631) (lf 100065759117336) (lf 891809487940780080) (lf 10805780631)) (node (lf 55531042054213) (lf 128649974693932) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 8265096220299510841420) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 8560009903114404757516) (lf 3375445) (lf 3375445))) (node (node (lf 123705863954585) (lf 9371927857734559154200) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362968260748) (lf 9150503894947532996662) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722695729) (lf 9371999951612480929882) (lf 62129722695729) (lf 62129722695729)) (node (lf 3187075) (lf 792714902841458708) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 10200743943) (lf 7453376399873705295892) (lf 286731)) (node (lf 15235080355) (lf 15435874348) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 8634103147273783115830) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 1044909888595886088) (lf 1007699) (lf 1007699))) (node (node (lf 614411) (lf 123151745122315) (lf 828759098794573850) (lf 614411)) (node (lf 11215908654132681342992) (lf 14227783764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066907) (lf 1080990361923141690) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 5903651732698609958920) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 855774093717782564) (lf 10403094675)) (node (lf 1564735) (lf 128649974464556) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 116554004594760) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 909801898902110216) (lf 3408183) (lf 3408183))) (node (node (lf 119857170497674) (lf 1053925882802307096) (lf 12348932164) (lf 119857170497674)) (node (lf 44535120453701) (lf 1117019159478976556) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549880548) (lf 8855464088253328293964) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440993) (lf 855785093665898508) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 1143997877296545816) (lf 720658411133599766) (lf 1597579)) (node (lf 1035923583015338118) (lf 131953610063926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 125351036977210) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 855777395541000234) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1008906381149601846) (lf 7305658338692754096160) (lf 647185)) (node (lf 1515699) (lf 17046683734) (lf 1515699) (lf 1515699)) (node (lf 761941) (lf 131948912115776) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 828752500516749320) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 119855827861590) (lf 891803990382641190) (lf 14295408773)) (node (lf 140200551833759) (lf 116553870278700) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425509) (lf 139646433149000) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 7674512144379207122956) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 1143997876692008984) (lf 7674737351848366751806) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 1080963973643714614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 9150611997831264501844) (lf 129207784521898) (lf 129207784521898)) (node (lf 3457387) (lf 675621312529612820) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 855785094336987158) (lf 9463472261)) (node (lf 26941055131685) (lf 589888) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1008918473160097850) (lf 14698569875) (lf 14698569875)) (node (lf 1144050661371723958) (lf 5903588682303826657288) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1433735) (lf 131948912001035) (lf 101165808074784) (lf 1433735)) (node (lf 11437512784544503578646) (lf 131956697071716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 1117009263874179136) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490073) (lf 7010555456314998652936) (lf 3490073) (lf 3490073))) (node (node (lf 819742003801809030) (lf 1053967666459263076) (lf 855777392252665898) (lf 819742003801809030)) (node (lf 5570617411) (lf 1080976068271767596) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 1117018059967332424) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 693631312992616460) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 1143997876692123672) (lf 8191264204709729747014) (lf 14966841503)) (node (lf 1679437) (lf 100061330079798) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1117021358502264918) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 8560009907512451268628) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 16107044875) (lf 7674737329858134196246) (lf 1122313)) (node (lf 4228243499) (lf 15033172040) (lf 4228243499) (lf 4228243499)) (node (lf 15101239449) (lf 1026940568519524410) (lf 15101239449) (lf 15101239449)) (node (lf 893021) (lf 6493920521460625080328) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 112159246352456) (lf 8560226086891635212320) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 981884780365135916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 1144039658134208576) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 7453340364479616499720) (lf 3309863) (lf 3309863))) (node (node (lf 10805780629) (lf 112160387203096) (lf 7453376415266868084784) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 1008926169741606956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 8855392030659290234956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 8560027917512914272268) (lf 3490133) (lf 3490133))) (node (node (lf 123156108132504) (lf 9371954879332323426328) (lf 123156108132504) (lf 123156108132504)) (node (lf 5436465227) (lf 8486457137089800208438) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510992432) (lf 9150612004428334268512) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3416479) (lf 792714905660030996) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 83565836697611) (lf 891794097462362132) (lf 548899)) (node (lf 1315075282931302404) (lf 17046683692) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62127843418129) (lf 8855473083357955145782) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 720652914447876108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1663115) (lf 126453166161964) (lf 891813891624452122) (lf 1663115)) (node (lf 16107577518) (lf 126458065109076) (lf 16107577518) (lf 16107577518)) (node (lf 122060489244826) (lf 1144042956669141050) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 6493974564656153624584) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 1026932874555457612) (lf 828759099599880230) (lf 12013723795)) (node (lf 69823350956091) (lf 4832362540) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 1035944469373550664) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803))) (node (node (lf 6241394715) (lf 819738699897421848) (lf 1044943977549987910) (lf 6241394715)) (node (lf 44535120453641) (lf 1117024657037197356) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173291) (lf 8855491109851092566092) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375461) (lf 1044936278015803404) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 12214951990) (lf 738672806824542230) (lf 7158066364012550996100)) (node (lf 1400875) (lf 589882) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 116553870278714) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800679) (lf 104465953628222) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 1080963975456096310) (lf 828759099197227040) (lf 647199)) (node (lf 12013838485) (lf 128657491050586) (lf 12013838485) (lf 12013838485)) (node (lf 69825498701915) (lf 112155958018112) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 828753600028393480) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 136348502523990) (lf 7674737338654227218470) (lf 47832447000599)) (node (lf 139650795946142) (lf 125351037042732) (lf 139650795946142) (lf 139650795946142)) (node (lf 15369781412) (lf 1053962166686400584) (lf 15369781412) (lf 15369781412)) (node (lf 3178821) (lf 5903633720499123699724) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 1026904284635594776) (lf 8560226103384309628990) (lf 4228112407)) (node (lf 120410416455883) (lf 918834384642506806) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 9150639019429028773972) (lf 7315742765) (lf 7315742765)) (node (lf 3260783) (lf 6272586620770541846548) (lf 3260783) (lf 3260783)))) (node (node (node (lf 11074117765) (lf 14630838362) (lf 999900282413105174) (lf 11074117765)) (node (lf 59926403964965) (lf 14630469696) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 1080976068271767610) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 6493884492663606050824) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 9060286528) (lf 8191210140623480274976) (lf 1695919)) (node (lf 101717107957927) (lf 131956831289446) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612319) (lf 139646433148992) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 7674638242969750470664) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 1144040758250029158) (lf 101166881472560) (lf 13745439023113)) (node (lf 15235342531) (lf 1008922871206674476) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1117019159478976584) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 6272613637970259607564) (lf 3391821) (lf 3391821))) (node (node (lf 4362346521) (lf 9150503878454858579992) (lf 8560289158177139441734) (lf 4362346521)) (node (lf 44535388872717) (lf 1035927976699035702) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567638062) (lf 8486511200076538052698) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3252619) (lf 747678906567671828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 16644137080) (lf 8560226081394077073430) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 16107044936) (lf 7449600047) (lf 7449600047)) (node (lf 15034122392) (lf 1117012562409111610) (lf 15034122392) (lf 15034122392)) (node (lf 14093884496544902529118) (lf 7674512142180183867400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14026940557) (lf 9060401224) (lf 828753601907441700) (lf 14026940557)) (node (lf 12416639129) (lf 1053942375476805676) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 1117021358502264896) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 855758703373565960) (lf 3244331) (lf 3244331))) (node (node (lf 10805780617) (lf 123155503644696) (lf 8191291214212866113584) (lf 10805780617)) (node (lf 56630687899719) (lf 1117012562409111596) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 1080976068271849548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424599) (lf 828755799320117260) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 9150666008041444212760) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1026920777310191670) (lf 5302214727) (lf 5302214727)) (node (lf 16175136976) (lf 9372063005305799114848) (lf 16175136976) (lf 16175136976)) (node (lf 3539325) (lf 936849887495585812) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 83567715745803) (lf 828747003898052630) (lf 1204357)) (node (lf 56628540137507) (lf 112162400469046) (lf 56628540137507) (lf 56628540137507)) (node (lf 101553901350691461298487312) (lf 9150666024534118629430) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 101165137043478) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 139646432804875) (lf 8560145018799807512602) (lf 81000834017446539126980612)) (node (lf 16107577488) (lf 139652204838996) (lf 16107577488) (lf 16107577488)) (node (lf 6510321755) (lf 112155286896704) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 7305631303900850290696) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 1117004867103031372) (lf 891813892429758502) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 123151745286188) (lf 69823350956079) (lf 69823350956079)) (node (lf 59930430972003) (lf 1144030862041055304) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522875) (lf 6124985642184786214924) (lf 3522875) (lf 3522875))) (node (node (lf 6241394701) (lf 83567716024344) (lf 1044949475108126800) (lf 6241394701)) (node (lf 57729259970569) (lf 100060390441014) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 9372062994310682837068) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 891789696731480076) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 524295) (lf 765694404588814358) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 14630469690) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 125351037042746) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 127555697860712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 112159514787898) (lf 8560081971703559094304) (lf 1187975)) (node (lf 1351829) (lf 125359358771296) (lf 1351829) (lf 1351829)) (node (lf 69825364451415) (lf 1053954470104891456) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7453232278088559411208) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546404981246148614) (lf 1026940571136852058) (lf 828759099868315690) (lf 84023517546404981246148614)) (node (lf 175926223028272) (lf 136347495497772) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 1026943867054456904) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 675616914483101708) (lf 3211591) (lf 3211591))) (node (node (lf 10805829783) (lf 83568655663128) (lf 999907975236206660) (lf 10805829783)) (node (lf 129207314784459) (lf 1008906378532094006) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 1080983764853276758) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 7305604288900155785236) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 15301927012) (lf 7674701301061115166742) (lf 73735)) (node (lf 11068532857727317475340) (lf 15704342592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916693) (lf 1008922871206674490) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 7453115184498247565320) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214731789) (lf 123154631229504) (lf 999887084515262496) (lf 2214731789)) (node (lf 101717107859607) (lf 136355146301546) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161129118) (lf 1117012562409111616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178785) (lf 101164197117960) (lf 3178785) (lf 3178785))) (node (node (lf 1261025489527685128) (lf 1144042957541720170) (lf 101166881816624) (lf 1261025489527685128)) (node (lf 55530236715075) (lf 1117009263874179116) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108013067185733798) (lf 1117024657037197384) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3211601) (lf 720652910756888588) (lf 3211601) (lf 3211601))) (node (node (lf 6510092321) (lf 1116976278525362200) (lf 6510092321) (lf 6510092321)) (node (lf 100344827939109294114897932) (lf 1144014369366540342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946225) (lf 9150612001129799385178) (lf 62129856946225) (lf 62129856946225)) (node (lf 3449251) (lf 765693305077186580) (lf 3449251) (lf 3449251)))) (node (node (node (lf 684626317392527492) (lf 3892674571) (lf 828750302701420570) (lf 684626317392527492)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 136354475966616) (lf 1080987063388209210) (lf 136354475966616) (lf 136354475966616)) (node (lf 17114775774) (lf 5903633718300100444168) (lf 17114775774) (lf 17114775774))) (node (node (lf 11879587985) (lf 125353386082376) (lf 828759099465662500) (lf 11879587985)) (node (lf 136351858475160) (lf 4295442476) (lf 136351858475160) (lf 136351858475160)) (node (lf 6913040483) (lf 112155958018120) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 1044909887320522760) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 131951596797976) (lf 936853188446388286) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 1080987063388209196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 8855419052257054507084) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 8560054939110678544396) (lf 3440987) (lf 3440987))) (node (node (lf 3422871587) (lf 524332) (lf 3422871587) (lf 3422871587)) (node (lf 7449731143) (lf 8265123229802647207990) (lf 7449731143) (lf 7449731143)) (node (lf 132506722107568) (lf 9150666049822886068324) (lf 132506722107568) (lf 132506722107568)) (node (lf 3441023) (lf 8191210134026410508308) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p37600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec35a87e70d3e01dc00387cea55302ec954813c86770b9c19d43cd812e0f329a3c06b04f603629a2c39d08354cfe0d9808b267d4d0e20384e2a6830b1c94a533f82120b1c96b533d8076027a99cc3ef00be0d3499c533b80be4ce61cb837ca66b4cd405d53378eba107299ac6b90d4601da35fc6bf01754cce33a832aa663017c0ac813ca65f16641d9532d858608b2995c6a30ec14ca61cc868f80be1a3a945c6b501751f3e94582228ddf1fbc3e786168d631ac43775327862e2862992c05f007e01ca991c303064d4c863518706a63f0564072826725294c7617b82eea6370cf4149531989ce108298bc0c101a619d42ec93158bba0a7294ac05f25721e1c37782210026001c94a52b980be1a9c36492b8a54f4a9c1125313862e2e9a391c7b90e454c462fa8298a533006405d92990d151be63c386f8849b0254126530f80d207340a5473b8fae1cea3a3c7270e8d4b0e96180baa61b1adc05d530ba5f20d1294fc203253d4c2635186aea60f042409d423f860608fa982c49f088212d4243527b80d649ea981c27d066d4c06046823ea5e7189c97952ff862e0cfa97ec7fd0e2f1fbc38b46b38eca1c9c35946b18f0e1ac297dc0f505294b2604880f525914be63ee872c8d231a443b252f784f608b232ac65525eb19c43ed87ef0fd9195e313843f0942195a34cc6990edd49ee13d927aa5e718bc32a52f18ffa1df63f7877ca4e74aac37b47158e2a1fec93947dd8fbe1f7235ec6bd01754bbe3bc879310051da63f78768a5db0cfc34ec69d0e294bae21485fc8cf718e425c867aa5d3159c8fd52e785460c9418452e581e649fa3fcc7fb0ff249ba971cb77097e2daa373c0f10dcd4b8607c81eaa5bf090405d92990de91bce3f386f2a5bb014c04152db83fa151411352d98fae1baa351c7d70d454b4603192d0a5af018405d92a902854b563fd8714a5a7040427c81f2a5a300f403946ad8fd21ab2967d283052147fe30b867123fe1f32966d28f0cf54b2e313926f251f19c48ff87f88f2f185c9478796a593015c05052bd811a018c0fe92bd04821ba4963c7e90de94a9e95386eaa58b018c95e52c38d6a1f9c35552a381c2096414846e78122013c05046938e8e1a4605d86930d7d1a2637386ef0d121a4434f874525451d0635c80ba8d1f02ec35a86b90d121a3c34f874125474a8c03b52c1869202ec1be86b9257f1f5c3a052bd83fa088a95dc34d08ca0e0295cc073000a04ea95bc053242d4ad635692b38fd21c12958c097255f100c06c52ada55202ea952d2a501754aae3eb86c4a5531b14953c7d70d714a9635d923102751c263488708a54700241be527f812249fa360c7e70d814a86030803f01ca0564940c07301764a0434f529f850601ac16c822c8da71ee43695291a5221b9a94ec1b102754a6e3f386e680fb019c03e46d18fd21b42126c20504991cf63f3873ca5331fa435b418d8126063294bc0c105291b1e36387b90dd94a5609d807325271b04948c7e70d3d4a3e3fd87cca51302549445227812e489a946c6910ddd1eae3f787aaa5171bbc05d86910d794a2614082488323024c0c8528783fa08820c8c11503214a16147928381761c0c940c7e70d6949fe02a80a0a4fb0304061833aa4f7080c116527985f219823e2c06b0506080c11746978d2e1f1293bc62f0cf249d68f88652866b024c0c84333866a034c199471381aa0cda34dc69b0e250836106820f0c49195e22c876f0cae1a6634c87e2a4e71ca41a0527183020682937c62f24bd494e92987148d2b1f7434a872d067d49b608081f0a4d718f41bb8466a4d3073c19b80d709c1499e3c886990e620d02932c209006d1a7634e8728a4c718ec33d52618e521c363fd870ca4bf198c33d525d8c4e195a92dc137059d1f463e886168db31b643b5c7df0ed51dee3bd87fb0da9496632186808d9f1a6436752578f061e4c38e52558ff61dea929c7fb0fb1494607f8294a49f1a5438882cea49b119c925c7670ee71fec3b952498c4a00c4019851aa48f190409b8468a48b0a04122524384fe091a920c3bf07c510e633186770bda1fe43fd87be886310c40628438a47f18ac21e8456a47b0814122523b80ce03ec03e408380ce020a26ec35309b948e604b840906a60f3291bc2910dce1f9c3815235818a03540f6438580da0e12919c74324631ee43634387870e48be2a685510c4948b606580d1006d14b6314852d245719c43cd87df0fe1082610382090c4948a603684090709489e20583cca44b044c2285223880e48860e184da80ff03e4033817700fd07d605f80cd03e107be0fa80c103dd487e2038436a43b0a7490dc0d303e1486603380fb0101485e0338080a42b03fc14e521388361cf43f3875ca423190c324858489bb025c20483c689b3137406a84d8a41f101421b520d80ce03f4040520b80ce10141c35209880a0e12903c671067e1fb43f7872aa40b086c10c8036a407128c33383ab0b6a480624286710ef647fe3fd87eaa3fb082c12251fb8c4e195429591f98fb61e663f78798a3ef19c437f87c70fe547d633384a30756122a8f9c49f090d47c63ec91ef8ff61fe28f6c6270c66195a0c5c11d031547ae30f861b0ab147a631386350cad479e224844b006d479650985b715b9478e2de82890be5478633482a306220c1a8efc2890b7a096a329c6270ca5) (ReplayFast.packedGroup 6 0x622a00c1b7058e04ea9ffc10f27fb06f40c453fb81c6011c1eb809ea7f306240c6811d09294fde07f9398a7eb03ec042531b84da07f418182c726354fce0e5814aa7e3040c14e53758a324dd29f7c48109b54fb620384e0a7d719cc27153e98a760e2a28dc51b0c494f9e0a993e581fe07aa9f1c0d303d54f86086930ea7bf192c33f53dd81fe07ac069829486af0d5c1aa8624a5234a441115307858e4c1c3638220a7b70b1c083934b0d8e04ea9ecc78509914f5e202838ca7ab1ee43bf8484a7a710fc242529781a64a5a988c10326214f46206838ca79f0fcc3c953cd81ea49fa9e5c069039603629e4c03b00e54e660df9398a78f006c05053c5803e01f29e1c50b0a614f060289216a6bf01a49af53bf84fa49429dec0d708654eee0e78330a6af09f40e79356a77314442d653b786920dea9dac27d05294ece39386f0a76300cc1c253af84ce14fc2f185d4a75b10341c553ab8a1616b29d4c1cb274f04340a553a5881a0e129d1c52f0c494e862ee8588a73f0144041539d82f207aa9cdc40508654e660b281eaa72f4b543f5539580ae0bca9c9c20904394e4632f847aa46f099c29f85e3246e088a9c7c46502854cde3c99336a71b1c7c30b538b839e136a9c4c7870bad4e1e258933ea70b072c0a753838a760e329c0c6a300ed4dfe029807ca6fb0d241be536589ee07c29b1c10d02914d663998670a6ab05dc0f5534d8ef21f329a2c2c306614cfe338933d8e660d0299dc1b50f254cc6039929325394cbe028807ca63f0404219531b84861bdc96c8220a633056494e42f381ee0282175c2eb0c3a0bca98bc0f303d51ae603586b8a5cf100498b46c581121b123e7c0630f9d4a9e03192a6a59b198c966438780da0e1a96dc0ef26a91a4e1fb86928d13019434452a183564a82965c06326c908fe046823ea57b03a49a252bb87e64c62945c269263549de047932ea4c7023c9a6521d84e64cfa8f9c06525b51fee1fc92ba8fef198c96547f581fe48723f9c1ab26c5020603680808fdf01b49ac47ed83564cc23f4c1ab263d1f9e1f8933a8fbf022499e47d784da4af23e8c66925cd1f1e33192768f7b198c931407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea2d1c6650b45167e332859e8b4319942d0459d8cca16722cdc6650b3512263338488890b199c242422180c6088204fc089013d09060468240830f022c0c3437d80ca0df21d7c08f075d0dee032837a870301941c0437f80ca0dfa113c063044d088e0318222844b018c112414380c2050a09ec061027904fe030813e828301840a0413b80c204ea1d6c08f07590ec604783b088bb18ac22e445b8c56116a22cc62b08b1090e04682428767023c1d946778cc619da183c669060d122e333848a890f199c24347bb8cce47ca186c66906190c2e334830a861319a418446598c4e196222bc62b08ad19e633186788cfb198c33e45298c5214a2295c6290a551ee63ef87d08eef1f7c3bb47118fbe1c42366c7df0d991e6e3ef879a8f671fbc3f647578fde1d5a37ec7ef0df91b5e3f786d680331f5c00c47938fce4a2a3a5c7e70f651cd63f3874a8e671cd4399471f8e6a1c7a380c7350e011b7639a86dc8f231e4c3c847838f261e0a3bcc7930ef11dbe3c9876e8eb71e4c3ad46db8f261b6a3d7c7c70f5d1e963e387a48eb31f1c3ac479d8f8e1e72346c7fb0d191ea63fd87a88e4f1c9c3de47898e4e1e223b2c7270ec91e1e3c387ba8f4f1e1c3d347858f721e12371c7b90dc51a2e3f4868a8e731fa439c46e58fd21b92338c7f70ce11fc63fa86708fdb1fb433847eb8fd619c23eac7f30ce11f4e3f886708c2f1f5430b47cd8fa6185a346c7cd0c2d006634680188d171a2c00c534b80c64d2a94ec10900c24a729bdc0f1009e01f29a7c405269d4bde03592f6a60b199c982467b8cc619ea921c0952485491604a9244a47b025491e520980da48221e3c097078d029e04880a6845b01ac11643c9812e0f2211ac06b046908c60358230845f01ac117423380d608ca122c0950489091e04a82468493025412451fd812a47f2125c09504950526034814882a301a40a8408580ce0212051c0910145029604880a4829701a40a5418b8126062a0c4c0930311063e049818e871301b41c4438b80da0e2a914c353245148660299218a6f303f495b5377837e053e034814ea6eb145c01b5373821a0536034814c8dff1f1c37f52d181ce4b42050c09101414ace13480eb067a0a3a37ad2b30de94c1e0d98063058e4c1a911c4f724454dc602b936f812203cc050536d89f210da9b5c1c303db13d40f6536989f207ba1c6c06d07194d9e0a9932389ea07ba943d2b90e4b1e1c39246eb84e6018c0d993230dd64a1a9b2c27303660c0c943832b0dd71bac3eb87208eab1c9c3aa523b80a648ea9b1c10702aa04ea9b0c09303924d5a9afc1bf01b14d760a2811ea6b7080c10e46bb881a158221cc56d087102ee35d80baa6b3040c20280d8a6af040c996c40701b11b16961809e8d73017c05d805f0d721f5c362932d02754d561cb93538bca10729a8c9ff13fa0c5c50b53398e7a1a7a349c05f011e1a4c99c47cb8f961cd43998344a69f01ac2a9838a8d6f02ec3a686b6a69b0d3499752a7a54e02ea9a5c26d250d1d363f4874ca693025413c80d88797025c1e546b580be)) (q (ReplayFast.packedGroup 6 0x1cec3a748c9812e02542cc9549119a4ee4464433b85060ceaac6c4f503e1562e3258680ab1308341164753875e17543c38752ab0f120c0c35333837609dc9995585836204240a1558380c206e435e558186b61892abfc49109b955f61368226aaf706dc0a1428b811e16640fe87cf04461f5c378828b0e4e1752a91d5230ba955dea2686589b7f1dac3964da5894a12bc6d24c678c6618b46338dbf2aeb133433f4c678c66182c31686092aea319cabb867eaaf31f543d7859aaaef0c3c259818106121c743c184a5090d55d631686808f031ebc3c0557382960bd2ab8c17f061155be035822f005a0362ab6c7db0f3214a23bdc4870ef6068aab5c6490cfd55a63188652aac716fcab1556786ce55962808528aac70d942ba8528aac30704a58555f86ce51caaaec3bf07d1556e3ea875907bd55662e285050b35555e18e8340aaab025c04a93b8a31f463c77483932331554e75b911d0726447aaa8d1152242166489447c38f361f0aaa7c56b10d1553627e91faa5234a4403b554b8cca54244665549812e02542e785ab1199551e3b3877308d1551625781232911550e18795418c921a02a9fc30f0d0154f612c8f76aa2b16d4a8a553b89fe18a48ff5539aa723d0c1e88f3eaa730f4c1ea9066aa6f19143305535a96613b2a99d1ef0cf154c604b809107d11f363e6952f8ede115aa96c4ad2891542e2e1950aaa5712cc3fb4fb99f8a3ee40ca8f24aa53025c04a85bf0b6a22549d58898aa4f12c42528910aa4b0fec2ec95238f0e1af2880c255049e3e127b6cf6d04a24402a90c097012210a41f3551f8a0214aaa8ec2391f6d3f0e04b8093099a12627dbc0951f6e54740ca81991f8554767db8091012a3c840c98f56aa37158c299550b812e02542db85c12a1554661d58484aa2f10fc22c5513812e024ca89525b8c82496a925c4af0c8204dc091846924961162a8ac50104720eac2d05513888e126aa88c7d50d2e17b238dc7af0e35543e3ea879d0a513ede048809501263d2483e819b1f6d229e18888a6a83f0fdca0f550da51e19e2a85c9192756245aa84c097012a16aaa74c66929d1541ea8385b90b662562a83c94f0b622542a7cc09101261a6e7e3869aa49f18d4a834fc7a9f23f1c0cc8f5ca1031c5c3874f4da49e1ffa34dcf4d21010b3e34d82ceaa0f0b3c92e869b8d361f929cbc181272e0c22a82c43707cd4c2601d807526121f7aa81c69908b13d4e0cd81931ea554063dc87fea8b351643e954ffa8ee115aa7ec6270ca61f6ca7dc7990f6618342954fbb82da05227a6cfbb03363d32a7cc193032a3c9aa7bc02b018e0542a7ac27f041608baa79c39f0a4e29c2a78d293027553be13d94e2a9db2a5453e836514d153ae33185b70b9e1ecc3fe94d8a9d316dc11c87eb25aa0c1aa73c21104261892a72c08d04ca1af2a71c203045d538627a84e0a9bf023c1fc8792a9bb03840758e4ea9b7164412354d98c6e19e2a6bc0ff03820362a6ac5f5052d534e07f94d183860362a67c279247953360e094a8a99700cca5091e702614dfe07c937ea99316e4a4549158ad615bc2b38d4c8ff31fe43ec48ffa3f2194a477c8ff11de0d9c48a48ff86d20d8c47f54c787a60f4479454c58c4e4bd48f454c38512481aa60d43d0b3952fe2f794bd8d2e1f82a5dc76b0f595036a06837aa5e34bc424342d3820203cc79742cb8596182c1694fdb84ce09ac7ed54b989060eb2a08c251282152de995841ca96b0a0c19854b38f221fc22ebc5990bad52c604a828101b152be2d49238a95b0a0c11654ab820e042478c54a984fa0cc2a53c11b0669529634586a0a947030c19852a980c24aa2a50c513293f193431246f584ca0a3c37a9300a93b09940fd824f0481526e1ff853d06f9526606b80c5045e525e0109216a92b17941495493838a04540a8547f881251fa956c1ab255a0502a48c1c705020cc214fc0f501450a5e14f80c3052d523e19291e923e2497aa46c43509f5522e27f852aa91310f422c548789da52163c88802a907191c2c18660a903171c33c547f86a60e32a3ec7d50d2e17caa3dc0f7014551e630c8532a8ef1dbc3f85475896e127c276543f8b6650faa39c7690f3214a430884568b3f16c42cf5471862e0c2aa37c50b28db0efc2d3546b888e1182a34c7d50f5e1682a33c61f0a61519615282c0a8c7043c0c4459f8b8e167aa30c50b0b4d517e1df8494a8bb1b6c3f8545b8ed212e43c684eaa8b31dac22c54578c5e4972a2ac50f0a1a00daa1dc4ab2875514e2238494a8a3186c24a544f838e0622a18c4a12861513697c8340a8970a2412e5449a5ea4972a23c4990c361a0ca22c1c727f1510e96a86d4a883142c299543f811e0234a19543d8fba1eb2a1dc08b011250e60ef81a2a86f4c143bf94358fba4972a19c5010b4150c621f848aa85f018c3a292bf251a50b63a0942b801e088aa14c08f07f61e4aa13c09101e60362a12c3030655508e1f583caa84304049b2541f869a0e64a0ec37d267201da996c1c302024cb2a0dc06108ca1fec9198142864f09a419e8326a8330104073839f00ed505e28885a6a82b09a419e86bd0e4a0c9aa09c0e107aa011c04f541181c20f5402386c4a81f01041c9837d281b4ce403a540b84fa4c42027c04f014550260128334a80f071408a8188891f123c0c554058bc214f42ea54038236) (q (ReplayFast.packedGroup 6 0xe44ae595c910e615d442f95cd8a1214caae5c06b00ce3aeaae4c54110c9571e06780bf0529228e06880bf0ea6571c21b85f500d6019c15d8eb70f2a3ba476688a303f20ffc2a280eb10121f3aae3c067205e571615d8ee2ab87163c2c695c18a1214daa15c491066940363a686e8a00b13fc2944fdf84e64d023a9d42b05761d4c7ef83930732402a7efc75303e60344066806d202640547ef8865107213827efc56f10e5215e432855d8abe18642ae4753a05e07cc2b18752909b0f84795475390e619643f1879109d6129c24f884d28d6215a358c0d1017e10cc21b806b1fae40342a2827507fe0f3c2ee80cf004e1ac4802834d0ea616442cc82471fbd1ac60358fd70bea3f9c073900d04ea0f3c067802707c23ca41228fdf04a24b1435887deab7f05e4454542b80da50ac7fa95bd87263fcaa15d42b2b7705bc454542b80d250acad283932b734144adbc159218950ae036942b2b6b56d41cf8393232d56d68c38399231950ae033806d205e56bc8c780d1017e10dc2fa85dd019a01ac034805d2b66461c8c5911d20a243141ff854509c209d407281ab0ce617643da872725b250ac35f55b380da01ac1c98041223e431c8ac827501ca01cc353870903be0a4aad7d1932b4f0e4c8c4559bab3600441c0502f80da019c817881d205e0aeca52817900da569c7e580cd00da00949e38f2b032a06247df53c7817e4f1aad3d02f2b4e0e7403691bf205e52940bc840f01a2033426d95af019a02fc03680250036028cad8c1891ea156be05f801b014201b41f384911ea33d4484281991ec13d460cd81931ea156b60ac90daab5718bc33b55a7a05e019c0368f0703e6034406694a502e6503ea078474a94b07cc23e540f88c2111c26d540983f2566241cc64910711ade35b83aca0f70c5c937502f871e0e5c0f980d1019a019c76f8efd08ea136c810c4471f5b0aec2304e8b869a0eb2734c5450bb1242e066940891ef033c066833891af0b1c95248b3915639ac72481951cd122ae4558e4f03323a3a455c19b03263932451c06700d23a040d581f51d311e5613a8ee883e71e540f9865f108e01b4033881d00ce0e5c420c38f1dbd20768d18ee08d13529403a41f3903a21040f98689026e503a414c4a709d91a2642088f683e720a442080cd017e20740a981f30f2a22ac074806d00d601a4816902920420fc42a08689114a228c11148a5802e001ca0e48a384ea40ba414c841019a02fc40e815303e601a40338829115639fa414c841103a20a409b88f69053033405f881d02a607cc03388a31d4a20a40338ea700da3a7c0358e950a82157c74588b29147207474588a2908320743ca806d00d63eb4414855f019a02fc0a981f300da214c432884106ee229403680671d4e0e5474f481d90220bf440e48a5874243a240ed07b01a2033c066881d2b52569c19c890b114a235c18e84e1230156a63218660903b0bf440e55a1808201d41b887390d41503e74588a4a64306ac3c951d780da475c1cb839d2005475e03680671cea0e3c739493380d2019c49951a3872e0e748c3513d8b7254d27d6c06d00ce3eb48eb83a11e0d41ee3ca80670cc220a4ad48fad872e0e547894ef390822042745c64705f256824abc349281d2536990829090530344066864309c11e5606880cd0f2a13844144933925624cc738806900ce24e60aa8e80926701a449580671d3124c6012801b026124ae495815902b63eb2495cfc502ae4092491c2270d8e050a414c8291262197c0a988a912460aec4804923925601b449149319052054c03488a91262415c0ac90ca9263019c772492382b243cc49190e6920301a40338e8b12023a92495c06d00d241ec83889238732211a480c1551cf1238e03480671d160b1c779484190b6078c42048a9819a02fc0f948299152197c3ca80d1019a01ac270912511521e5441480cd01a2138432f806d232a15148d148299152197c3ca80d1019a02fc47188290b0210dc270919c91c722a432f879501a2033423884e101a202fc8ce84370b02160c480892b129a0d9c8c548a990220bf423887952b4e54dc47188a91165238e3ca95372b4e033406884e108e2033cad483392302238c498863f06ee248a498c90b063a235a471c8e3063a255a491c0cd01a213840358939126224cc49184a709d61e2c8f786770a8a14f489e55a980da4652ad3c0cf019a01ac034833705d5567e18e87bd11f70cfc457c7331009228e45781e3114522ae47d881d03c6235a41cc06d00d6157a3cad59f11561e52419c30f24b11e56408885b1082078c27787950e66216c420881103c60be44198341062220e2acfc8ab0c861984acf85811022033405f81f3108e214cad2837710c95696036806900ce414c7708159218d568e414881d06ee208aacfc0d1017e10dc06680bf03e6567c40855a180d601a415282f0ab3f01a403390551dc6056486448ab88e20bf4ad048a9914a22bc455959f1151568606880bf2b4610dc0338ee300da464cad09188ab47190c33085810b0601b44298847109a219442f837706ce461aad0c393108d4d3631e934d24d5567e253843d24d613ac3b9878aab3b008411640098d4a1d0c1cb837b001201d2193c1ad064d566e133942eab33099c3e755978d12088aacad2610681564e0b5814aab2307e4ac7c27504454e069c08760aa93) (ReplayFast.packedGroup 6 0x1747708eb71d023b7c1fe885b037211941a485f5231e3b342a283810e8e39b47374889859201b403388891dc239de76f838f1dc5222616488889ce701b40338e9d1d460e3c74f4e6190be3bfc1c78f10901b0e3c76047e99cc20e3c72d46919da20e3c76b434f859207fc03680670d22203471c80670fd2019c1c8888909f23a9c1a78e97124f17d4493434f80ce01a444484f91cfe119473582bd278e0d3a444c2bb111139b6044826701c21afa406c691059201b40338ee11dbe3a641c784f91dc51a4634882c903fe01b403381af101a3b8476f83fd069238ec7368e6fa78e3962736c06700ba009404480df0d7e09cc76e8195289e3a4271dc06700da3b840348e8108ca0ff43a383810a8a3ba2406c2c900da019c4068e39857639d249bd3c71cb92036164880d03fd24d603480671d0a0e3c744488980ce39da406c06900ce222440682bb1ccd222603383910fd1203615c84650966074c27d801b1112197c406947b115310a4ae1488980ce213615d8e7a901b074c27d80cf069e4c4403382bb1cdd0d3e1a788888fd30aec7394691859201ac0338eb7057639b2164c06d00d60b243488fbf223d1a46348839f059207fc066806d1152203427c884d035e1fa47fa9463278e425c0ca8f928fd301b43f482bb20291fa607280cf019a01b403482bb1f623f640ac93111fd21fa49a093451ff921360368fcb0576431a406c2c9101a213403695bf05763f2a426c2c900da3fd4add90c6901b034445480bf086e17743488041059207fc036805d03a603940d7884d2b6a56942fa8073233256cc34f840104ea20343c9484d835e039406880bf086601b4034805d05763ec40ac8fd9202e1004039869f29be1e4c8078089109922a6348839d059201b48c982bb2021202e16387e88d63096404f469180da0b248c382bb200517c6284853086a31f8432c42c980da01a41c9839705920d442f895af20de41422f8c397072607fc03485f11cf2419a2f8c35105920e4c03484f905763ebc0ac8fc886a30b241cc839707261ac40a9806920a222a4adb42c986a20e641cb839303fe0ff406880bf00da01ac033805d0d2206e42328fd72b5e56d488e82c9086e17d48c791570a8a039cacd8f0c859301ac88e8e3b1c7211940dc83fd00ba10a427c8823218a11cc072893510163c5449b82c90cb252f42f84fd783fe0e4c348806b22d205cc7eb95c71e2a3f9a8b4c1ff07261a4489bc46510451ac615d86b0a00f571c8b446b1a00e1ac48055063898a1e24365469180d2414415d8fae86a307fc1c983970d220d4415d83970726034405f806d00d256bc8289063086641be0ac906989f243121a8c0691f5e11941a850638d220e5c1c981ff01a202fc036806b00d256bc828911d086a3c542fa915686a30ff406880bf00d601a402e90071f5e3f5c3588435037213e42fa83511f923f9c794815901123c32348c399072e0e4c0ff80d1017e01b403495b52016472483581730866119427c90e102b2208a20fc691083d404e06680bf27393f66035806d1fb209d480b5009847247827edc5cb0a8d3efe15d8fd89e2b0ff402e81b908ca202c786c0e704ce1e4c954869f000a01ca73cc46510a5390e0fe87ce9c8309b49624931819e033419848258ff24bca382c6e50e090d4600d947a869f033c0338027048a0d3c728824f1ca90d3e12882591d5507fe1a8834f00ce07fc41284f305763b92493c0cf017e0a72412c34f03fe2094493838f00ce0aec76f4927869e07fc03395c4921b3c341ea8e6091df23bc4868365124d217e1ca885e905f1284a8b482583fe019c0368e791dc107fe1a8834f00da01ac03481ff073a0e7c1c9893108de11b472091d3226e41bc27a90e501ca05640d5882d104618cc32987d923de1dcc2338441104a13344178fdf24bd390603684f305764652498c393073a01b472084f312624652720c06d004a006c7df95ae83ff0d441a781ff09e601b473c91a32311080686d839721b907fe0ff8201072e118e8e384f921bd080603691be83ff01b48df80e51e2a01ac034805d072e0e648e38fdb08de11b44118807105a472c8348e411c86462c899837706ea18cc23186530fb207fc100827304ce46aca05916a9fb7462c498c17312613efe0b981309e2b01b40348f15072e46fc83184f52b593c5678a91c720ce13d40ac90dc9e2b13cc27c906902b2437a780d18909e6462a73cc2bb069d216e77383911dbd0d3e1a7806d10b6475c808485b80da0d3c80984f306a113be7df8fcb032a3caa1a8c4ef10b50d3e277885b1cf20e4c1cb900909e6401a100c1ab0d7a4a3411382c305fd07fe10081ff0d190b262a282750e824afc1c0801506a20d3c96b82c9058a3bce329868d0fb139e60338e791de613cc73bd1d71ced3bce0338e7901a203340f9940e8ea751ac23a44ef81a2033403384e50ea607cc277940f1cf139f603480671cce06ac06880bf086e01ac736806d1cea01742fa8e6f1cfa3f6c07583ff0a8a228c1c08011002a4aa2451c743257e48c43a0800d027913be272875300da019c27782bb1dc1215e036806b0ac614f442b485f87223bea408cf1507223c02277c2bb0ea613bc03382bf1d5d1b3628085b30a5513be3a9902f10be019c277878f0d9a0584408817302de3a6242fc75303e6019c451885f1dce05cc779485f842a)))) (q (q (ReplayFast.packedGroup 6 0xa600d81ff020e07d440881210dc20554014878881a30ae429b402985ba11ec23084470052404c739402981a2019c01484f909e63a9443984651d2e24bc4858e8f09063a841e383e11c9e5374264478988fa0b76033865f1cc2103c73782dd07223a72370c01b10221b8416ac2d508f91b8600d81f51022019c370882d0cbe398441184f308ca3bf41c88f128dc3006c40881ff024201b403586512b4611ec230861b0c3e1582348c4a1087e115a264c06700d63a54133808900ba1394279890103720ff42328e6d25ae1e2416182c709923a6c33988f685bb019c7888e6f1d4d0b5689b81f2843f1a5432c40bfa96613c205cc4f327dd006e40481f502f2054c0ff88112b8e1a44370880d0172087c00d80d1017e10cc1f0806705aa0ffc0cd8e6485ab034405f843307c206ac083806b00ce01740cd8e531cae099c07588532549006e0a981790dc2087c05c810709e611bc16e801b00ce0f8416a83fd0336398a16ac06705aa066c72b42d5820e01ac033819b1ca61fa4731401b803651ec16a42dd835601ac0338ebb1da23bf413380eb08ca0ff495442d581a200a41e483c711de22ac285893109260b7416a8624843f02e4083806b00ce006c74a8e9704ce087c2798ea503720ff423292a929ba0f84a3d421f81a2033c06680bf08660f84455890b1262124419b82dd0cfd02e6083806700ba216c1a4821f017202dc05783ff1cd2238c72688d71d5139360338eda91c7019c77b48d781a2033405f8067004a0cf40f284e50336064c0c4843307c2393242dc10701a202fc035806700ba3aec74e8ed11dd6099c0d580eb067a39a40f284e50336216c219480d9022202434886e12b8e07d40bc815303fe041c035806700ba203472d83f7069a087c75d8e9d1da23bac13381ab01d6235a10fc10700d6019c02e821f1d2a3a5c74d8267036e0b1c95293c729b9087e083806b00ce01740d5821f1d9e3ad41638273254a037c9e38e56843f06ac1c8804b020e048406880cd00d6019c02e80eb043e3b1475c865f067a09a44448e6908ca079476184e5281d087e07581ab020e0344066805d04ce1d0495288890032087c23288e309e61384aa088649cb701ac033805d1d423afc76a8eef035603ac13382c7254a0ffc787480d901a07d2444c1ab01d64aa2406c2f712611fa60dc846501d6099c95446e1811202340678067004e4f1c1228e548d23202440880670d2202243f446919022202440680672b8e1a4413381f502f239cc07581ab02a607fc083805d11121b84033805d1df60d24025868b03f20ae475948898d86396c98646e19022202440680672b8e1a440fa81791ce6054c0ff8107004a0e3c44486e1067a3bac0c9944f1d251b8613380eb0356019c02e802703ca1b8473492ab011a500476492451dd51fa69e387e89d030b0ca484e698dc21b7c95587931cb70dd409e480d80d6019c4068eba90e7033c0338e9d07224c4475348099cb620441c981f502f201ac85695c71cb620244088399072607fc0fa817902a6041c06880bf21c242e432f92d104ce1a7c360874b10e63a14a00882521be13cc21b90e30bba0ffc7344e5b901220441cc839303fe054c02e8e5b126e033c73bd3c703363e849888f869cb720441c993c703fe01ac0cd8f72901320440ff880903e938ee24083ac926f06ac072810725a2099c34f86a30d824a6c3f6837706ea50b2499c45308e920261cb81791012571c05f801b217a066c0508f8890a70b0c498480981ce054c01e80730d3e0e5c1c9817900d601744048853226243741ba8267264122ae03388aa90b70f8472d4857868a13c43c8873083eb07d40ff81211266054c42b41f59022019c49b81f51ced1e5623781ea83eb019c034893700d63adc40881ff02423b7c1a481f50d921b2c91887870e8e3a240be8e99100e1e542798e3b1dc91e5603380691d0206ac408885b00d63adc06880bf00da017421b87950bea463c76683ff01d602ea744c81100ce3b7c1a480691d0201ac75b80d1019a02fc03684f9086e17743ca918f07fe15142ec83810ce61194a708ee483eb07d40338937102207fc0348e81020e04840be8e99035604f423294a500ce01a449b8e81102207fc090817d104611942798ee4926f01b4ada893701ce20441c99157126e0394408839301a202fc74485f520d210da744c93701ba20441cb80bf003602847ca493783fe00f4039806d126e56d2742c1b91cfb119409e49378d3e1b044088397072607fc034918920a2041c49b84f91e02431423287ec926f20441c9806b223a0e5c8c4869f0e964a6c06880cf017e01b40338027086e17742fa918f22ae0ffc2a2826b258a1754a6d91489023033405f806d102224dc73e91a3232613e40f841f589f207d273ed013126d39e614483449cdf13e4adf4e6b9cd60e741cf91d49cd746f41d091c09ccf06dc7ef488989ca222271cc19b03fd24de0ff80cd00da00949e395b09113139c817484d811a07f43454811909a204442bc0cd017e07aa426c06700da3b840bc881183fe019c0368e9f00da019c0cd8936869f14c4164c61f08c107fe036806703fe0b241a788891cde38e40338e67109a3bfc42b8810909b399c03383911099399e03480670cbe56fc15d8e671cd6119473e815308f939be068834f017e222421b82c903fe01b4035806900ce) (q (ReplayFast.packedGroup 6 0x2caaad2c62f0c623652a7fc5b329fd568e25884ab1b1136162558d84997712ac2588cba9b0b12c46c24d8b895612c46c5559b888e01642305597863a481a6d1c4a50956368a34ac6950ca5563e14285fc91ff16cc47f9564ab0f17043d95581aaca54bea97879eaafb10fc21e8dc0aaf31e1c3a2556d86d20d9c68453dba7b60f2a290c52123fd559e2df836929ad545e2019516aab3173c31b8676aa9710fca6b552986d251caa8bc429079553fe2db8b20a9c3502478f5337a66e1e7aa6fc4b90ced4ba627f863125d1537647d9100a9b7078c05f54d98c9a0bc2414c4b91051535e31594fe9b6b36d489854c9885213eaa59c5810cc1529621485f6a92b190c33f548f8c7e18a42b38654a8d34f6c1e45435881e17f2a19c057014d50b61ac9580a84b160c2fb53df8b664f7a9edc0d7018a4f6aa10c5050b9e166aa0dc5f70bf209eca07c1030529501604e825ea7df103c2ff4d8d9b1a17042df8b4c9b1b2e142e18d8ca7bf16dc2da8b48a7b70a5498553c7813a1fc43adc75b07b9359e25784ab0962359a9cec4b11ae132d62588cb4a68b077c99f43db881e0f6a9a0c31d267d4cf62b39568a66f1dbc22e53218a1215f4299530b880617f2983c40307914bf6a3b845ca5f712e4a9a52dba67a2012962c6650a0216cc95dd22b0a554ab633285010b6655e2945c56f159527a60ef81d713d149d631c84bf259949c6a4284eaa4c704dc927524b879a100c1f5524383b202fa6ddc4b91b7547f60eb918aa3e715c42b98d5ca3af18bca1a51d383be471e1888faea37b077c8c5c31d1f5d45aeae18538a2d3495c18651498c66512289bc1c7066d411e2dc9046a2674c2c92e51318b6650ca880c63b063a19e2871c35b07993bce33285050c623bca86ec6490a12158285ec45b215b1dbc3cf506f8c921582834c56b2ad1419e2e5856b0f8d06460e28190a0a3040421b50478ae240fe3d987db0cb140562bf8509202940eea2e81a4a06f13fc2b285b92a1d40be2bf85f0a05718dc2e58676a02b19142ac4dc5897e3712809c4bf2301403e0779336a00f49543c546578246195a7fed359068517a63c8873309e217a41a247f98ff249722d1c5050b9e168a414c67b290a20a27edc367247d3f661c285609faf1dbc3f192f29f7f171c3e34fb183be3ebea2691e89f13172ca6c4f73837a03627b6c06125593cfe33294689e2b077c05f4f138cc61ecc3ed92f29e1f1f6c32949b783b226da2cfd43d0b3d3bde3148ef68343077c0d04f018c861a0a77ec1bd03e13bee97e86789def19942d9850128d11dee252877a9ddf18eca474ee9839a054202ec56700b93b9631b8fda801303a40044edba2023db276bc0ef29293b560dc941a9da309bca124ecf87fe5012764c1b727b53b1613993069d870fd496d469381d21a4a235c63308d5235e20788d68d6301143584e6d80c639b2426c0631099217e1cc885e9d8306d4ac34ebf8b66559a75dc27d29ad3ae621e924a9d6b070ca70423f84de08fa759c0ed25753aa6075928a9d470fdc9314ea184e247ca3fdc0650ff51b861f786e09d3705dc26443bd83920ef274bc1c928553a560e5833a9d2716c4aac4e8f8aca5322744c31d0f7939de25394889ce7070ca1047f380c21fca040c0fb01011f7e06e87de83ff153c0ff4e6f850248f2734c5c32a513996334954a891f07242474e6384fe47f2730d46b0795396e0b392349ca7151445246998d3247b229ac57f0cc2156c14182d90a6a393e101822c9c9b09ec1194e4b84f64bea71cc203046136d6a1e925c9b2f05647ef49378be652f432c49358c460bc2498d29300e924be07b80a4914b2294acb492783fa55f2485c5710ad63212480c901121616ec2dc8d8c921724046fd85bf1b2d24062d885b50b66363a47bcb5b0b7a36d2235c43d08d523be31e86330c72381a429c57310a5238e326838891af0e5c73548ab8c9a14242ac487394f215ac539485b94e2214e2bb8ad0905b0da41b38a66904705ac9bd404f81e2013a408c20504392036223849690130724a314807894a49c23f4c515006d1e2631792750ced1b861a583d10759137e1059242899303e40424463866e4f7c19843bd8816124426f42dd85fa198216ac517077a169a100c03d01ce01ca0ffc6190c3e08340fac27b045d033e0428083018a008c1c240698b7e14a202ec63109fe55b432940298a8a563a00dc029003607d440881ff2b7e01741c993c700ce01a41008e7e80bb07d401495bf00d2019c00d881103fe01740678e7e8403066c72540cf80ce006c0348e39278e392a02ed5bf00d20e5c02e902b00d2066c9e38f4280bb0e640348e6f019e01ac813903b20d6056c493904720da099c96885450d3e4a6c9629591207e48f481b4029803620440ff802900ba0e4c27c8069204e0e4c034819b278e3cfa02ec06900ce006c9e38e4b00d2019c00d802909f238e473f40299022006c034893507260e5c833401b902201b40148393072e0b7400d805d040213d4264846280bb20440148393072e0b74035913103fe055c02e8937200d006e408802903fe055c00d82d485bb07d4737801b03fe00a40ab881105aa006c0ff802902ae201c40883990726033c035805d09e60b742649133126e39da264c1ff0052055c408801b226d0b76035805d21be42b487081b907fa11944938f0d2171) (ReplayFast.packedGroup 6 0x24c04b849aa8b7129ca2d56eb828a0bc2b74c61b0c3a047ab73c50d0a61576e25095daadcb188430c82eeadc710fc22d4993862e264aafed5fd094e12b468156e18952579ab6fc1bd06695a1eae296871bb15aaeb558cfaacdf143c29b48ef91de59bab6ec2a5294124e6b6585fc84b708e412d492b92563a6449c8e70adb70ddc6e956d9849e0cfa64bc6690cca325ab6bc6670cd231e2a9ec44908c131562e185b718a932fe2e185b7197d43ee11b85a8a1f344fca9e90f89db73b6c8a08f7904b243ea573c31d062e2b9ab6ac31706115b4e05e80c905295b46914855cad9f09e412456cd89c21262b5fc0d72d7d5b2e13c85a8ad9309e412256c784720c1ab10c0c12c415b160e2814aad8715f42fc56c1ad2a4ed2b5fc0c505295af6102824aad77071408a8148ad7310cc2fe56b7838e0cd2b5ac4b310495ace06b8244ad63041c09e56af86b20f1a9f9c2f127e60bb2b2bc0c12cad5ab6141822ead5732741888c20ad53189c81f56a7862e0d02b52c23904bd5a8e1e29460ad434f5c2fd42cf8c5e0b3ca2b569194f22b1c2088a8aad131934b488624acff59fcb44569fad261892b4ec317173d53ae31594eaad371ea42ce568d946629341888a64a64f5a349938a1aad330bc4b4bc1190c495a5606180c1066d53ae18b94eaad270a9c1548036ad230aacb484ef38c4e3bcab48c2ad006d5a3e2038432ad1b0c741928a34908f006c42356258c5e5892145c27505153c360318f0cad17182422b568998660c945e3568789723702b42cc950b9e3242b41c62305d93bee18b8efb06152e9618b831d1749279e18b8306935f0c444d749dd9dba3fc40ad90c293b7276c4f184bf13b927864f384b513c15a0625c84b715412ee66138325177159fe18e8317176159f65f98c6523c23342b3dcc2b097e30a2b3cc11102261892b2ec62f2cb959de0e184e0aceb070419b487390e629dab39c3171f1159c62519274acdf18c46e6552d8c4e54b2a11c44d07910ed61f39423076a489ab36c43f0942585ab35cca3176a04dc4d850a78a02558a81ac5010b35202e757903521ee43fc882880b214d59a62ba857114ed599e23782feaccb57dc329566389663a22b30c31d067d597e3149046aca70da4b2953df8a024f7ab0bd6170fd5597631c863b17f5596e4578678acb30c7496d9100acaf03142715655acaa12842518d70acab369c2568d80aca70d9c68651f586d247d2b28ce8f19e547d61b38d00885710fc2208da0884710ac21180d88f031e048fa55e78c4e4522977c6650946579a3f4c5130fd1475eae4803688d34bbc23447f98c5e1fe21a8c3510a551ffe33d91d70ffd593e259867eac9b04dc812551f8b66547a6dac3a51b69592ea1e9130ac930e94242564782a60bfab22c5c10b662e4ab1dc5c12c754b162b882890d291f06ab585f926ae17da1a8c79d06a117be2e086290f661fac96287c10f5217bc127922aac87159c56056418b8216cc5ad551f8ca647e4a8f563f874a44c2b1ec36906ce342a3bfc4410efd54ce1b495328eff1dfc243553386ce340a3dfd5330f7d537618e85c729b9131605d878509894bc631c8441097e4bc492f563b8c52530ab1cc4b32599521ea43925eac6f19142c082fb0cc152ce32382f9296558d620a80be97232e442d885b70b662e1a4edc4b70972276a915c5010b391f2e332922b2ac91c0612f87010f4117ce3e585f2ac670a248f19623067d1dfe3bf8468ac63102c26d562fa8621e042cd562d806a11429efc64123fd36369ef8d8cac570d5c1c656298c524b12ac0c3692b0136fe6df845cac4f03142705625a4ba47c433c56238d2e1cbaa1bc633286d588606a84328a6b142429a561f89665252b0ec119029920ce1448833240d586e1448a56ac33171caf15617a4aa121aa2dd45b247d1f263c887c8ac2b12ccb09c30f1e01491e22084b5248d584614485eeac1f0a2452c46778f661ff433b560d8cc61994705560b88160f22b04c363247d581e33287b2a97b5784a5e9068abd70814af5560589661a0ab01d6030b8616d45ad56039ada16dc5a05601887e1eeaaffc60929ad527e284949eabfb33f42548d129bcf19946f355fbabf616d42db8b46abf7361c2e18b7ca983530432948f791ee16c42db8b5c97df18d43188beeaa0b024404b80bd01965412afcc3850ab957de31786350c62306aafac40b292957ce28285c50b3951263139448abe3031426d55efa4ba18d43198bbaabdb199c3328de4a497492c1f455eb84f2091aaf4c0d709b5579e3f5925523e9366e6cd85b50b6e2d4a6cdcb950b86366aaead5d50b6e16c45cb55e5abca16d42db8b50abcb2e4c2e18d9891f723ec33c55e3a97e4bcaaf0c5cb0ad617b2aefd101063a23eaaeec5c70b36181c33c4de78cc6199c6f355db8cce552aaecc7b30e560d12aebc35b0a61575670485bd1725574e1bb8ee4aba3119c3bfc7770efd37ee6fd85710aee352a6fdcdfb0aea356a5c8cb910b7a16e45c24b919bf617045c855cf8c6219520d0c4ab0341572e22084849b7712dc6dd4f37826e3cda7b0c09d03ae3d82ae4c64d0a2b145431255c781ea0282ae2c4bf096e371aadfc4ab094a3762addc7ad2b6f1f7499e55b18c3e186cad855b5863a4b32ad9c575149d56c611485608cab189c32a4dc3897e370aad7c5090afa14c2ad6ccc5013a))) (q (ReplayFast.packedGroup 6 0x576641b88e10ae223aa4b1c837118e15c44684955906e258c2b88954a9f320dc43885771091530ea89802b003a04c2956c0cb018e025c04996cca4f30da4b824fd384aa09447e950138c524ab237dc61d0c42156212dc25b04725a6c37d4f518b7a530a1efc09d07bd3ab696a91e09cd7430c0ac904e9caf055c7f848558ac60e64735483790ee49e441e8855106e211406480c706220cc472b8ead057a53e2756c0c7017a5bea72bc0c9018e0cc44228837062202f414a97c51061395606580c72a2611b426d48558ac656a433097c1018e032c27180c90672211441b887b107a216442a83112025257e255866903be576246ac8d50472257a4a0c8c104722502277cf5109dd394672a8ead1ca2093c72b4ead84a209547564f1589563c52be2c091012a3b6abe1cf1d0a4e3ca2be0c0970126186c24d52798c8e158c93c57bf90d620c411c883c9d8f226c4ac823911a13aae06480c70661395672a8eab04b23b1abdec6490a221562bddc0c9018e0cdabdcc86910c615a442457b78cca16d425887b28a2b192428a5717ae2e409262fc4ab095e317abdac033089a5d7e24d975f0929332e2558ccaaf6712942578c5caf6312942558c6c9bb712ac6ed44cb8956129466c43b7876e132c24a53ab812a025c9d557af8cca16c4a2447c38ae61f0ab2dc3172cb65a9abd6c4ab0f655eae259945eae3b1244910413f820e04fa99cd3392e395ea697c933c8f2f1e5c29457a784ce088abd2c69f00e51cde39e8736af4706dcb5857a18b725e7e27f950eaf3b03a4b8349ef862e1fda3e5c5b30f95278631a944c93b7276c4f089eea50703bc941579b8c76198c192950caf0b5e142fb57998b065094bc2d7850bf1520e17c9482a0b3449c82c82c72305530628285c50ad65302bcbc32f02955e561ac848d07995a6617682f103965a640a548098936202424a5793aa7e0cfaa39d4731e1d5e463128561041a0a0c171822caf1f015405356fd8b025bf2bc6c29722b914d629a9258adff15f4b7f85f6af17102ca0b57898c92156abc3c3a30e921a42382c05f0e093a1e5958b231f122c9a382c06100ca3a1a10bc0e704ca07ec01f824f051e1c1410b5785a92a4d5c92c44698c7211a492f554986960ebcaa48370ad07015ca3d524da47e10f49265519864a0a8c183528f8882546283fc5110b513d2e947907f1e951b9637486e5042d57760878113092d52b621483e2a51f066c7a54c318c365a0a5e1ccf518620c945e14e5384060b9ca56467987fe394a301c0dd00ed166e33285b10cf21ebc2cd95dd0c064a3a33cc8010faa180433c5783880a0e2a976d1e106224bb2bc0c36500d122be4579556aeff18ac25787b29ebf15c43e54f4f9e9e06640c98f5e9e9f3d3c0cd9082aefb48240119216aef73ef40ca8fc89e973d6c0c98f4aa0ff066483f5779aef22b44570856515b15de6bbc8acf0ad62b2abbcc5670ae22b5aaa7d54f10e15dde2cc890285c308cc11782e104195dd6084813caee7539c1225771a9ce4912bb7c54f0c495db61a683f706f95dae01d8074aed316f42dc8b36aecf18d43198bceaecb030406a8434aec70e9424a576185460c22bafc1c903115d760e6814ea50709ac9418ed68deb07ec12786f4aeb7275c6bc813717cd4c6e7938f171e323c7c98d8f20a50b0234132824f25095d661328292aeaf447c163917caeab03f4042575381fa10dc373843108060fa2ba8c5090afe14caba7c20b04fe08b2b62c1152d894f160a7814d01824f12ba6d42f06fa5d2e00880170f9d5d260ff94ef0a6d5d1e2de85b70ba95d1620085daae87018403182d0ae830efc24d573f899a125a4a6c0e7129a01dab9ec3ef08395cee255953488bb048c22e573985f25cde32386609faf10f47eb8458a9fb18a4a7e86070c0a4aeab9ac62f0cc65122b99c61f092e126c1ad960aaa03540492f573188160f1a3e1c41306ca17b43e18068a6174c2c2d3572f894a1ecab96c62709623c4a81fc627096240fab95d257090d584e3d995350e5612ccb098340ae5319a4921572794e629d42e28a76ae4b151429f9196a55f06f40498101255d4d4e0779352a66b017c99a5723841a08c2b90c353247252bc288838cae3f025413f80d8ae3b0fdc1a6837a8427092412282130b4d4e3e0dc938eae3703f4279968eae33142c2d447498ed21d22b02c30f2c095c5e32f902c9e9b18e47a6867aae2b22bcb535185a30a15148be530583024c12085c10b020e1162b89c43d08cd47261c991c8ae23055c0aa8ea6aad312bc32a51f9a91647e4ab45503aa06194ab87c2a306220b32b86c2c90a6d5c2ea7382469daf09ac76b4ed183663b42b84c1552e1140d62d99034a45716cc9154da3895e368aab2c5b32ac91ac607086b0adaf198cb6b4c978cc6325aa65c03529954b9e13b92e6a27b18a489e5525811e5492952c061254950560d694149147018445145358c8a14d2b84c1ab2d615c1e1ce804100e9503637686a500e6001c111400982b200241cb92310fda0054002940cab0f18a4ac357058cd2129c97ec62b25f953ee31494faae07144c1c2570183ae5bdab7fd56b2a8215f49ab85f8adfb1f04aa05609895a5822b7dc2fd03d55136a268652adf30a241a156f7894a10fc09184590db2201ab7ac4cd09f55bce0ef84ab09d95bc625b87bcaddf16a47318560addb) (q (ReplayFast.packedGroup 6 0x3caa4aac003001e4a424a8c08f07de1ad21ded2291e590cee1f8833b0f6a4afc4a5837c867709ac2f280ef07e217542ec85910ce60cec1be92bf0ec2108427283bd1e3206cc0d88f271d2a3c5a19dc1a7068e489c2488f19036606c4793833b1e2d253e9d982228e171c2c76b870b0a7a0e5413585e501de0fc40328e111c260a444a5837d0e8a4afc3d387870ec215e42bd8ecf0bb25d1c9a984210952561c3f587fd0f5250fc3a08321097649ba4a5c3491e511c2e29e839504d6179407783f10e0e1c0c38592bf0e961d94a4d837f1d9e17649a98421068e0d3425c8591079e3cb4b058f309293072c4a3c14f128b05b47924941834e250478d8165029d25060d48f1902da5aea49ed3f71e3524b6011920c925305a47924925810e17842f18f2f1e4609f43f749218a8a0d241ff8380923b05ec96e491981b219fc20385fc919b19944664917931a244e2e189d2922317042df8b52921f16fc4c448ed9e963ee2475cbc319260c4460d48e7982a33bc1888c8c91bf237c5e08325185d237e18e831717551ebe5e1831d0f5d237646e8ae915fe0c9459548dd95ce2bf41888b1491b722344d789ba911b22344cd48d9acfe5aaa46acbbf064a30b2468c8d104aa093c79e48d19e72094481948cd8cce19a463948c9ab723b7a461c8c320320f5479748c387ae0f4479648c181d24e0444c48bf8b1617da45bc023071922c608392a4915b134433f48a788021e4a450c0dd2611226e1e888990b321d7c3a683ae91330f44b9e489784ea1ad242bc4012541175e13885d686f712ac42b4015802a0dea446c993132921ee446887a91230c5c18e8ba8911b07640eb8a58910318dcb2d487b92ee077c4b5484b909629ea434c27b0529218e0bd975490b303f4997484b863a5a72424cbf318ca0c44668484598d62ff41888cd6906f075cb2c44678882119a410d6cb0bf1206e25584b11a0520662df8b2c8f5f0c5c5d6449f872e0e3c77f43db81f60ea60bd8084862711cc26c41f3aa125e14a4a85f7096613cc0f9409b895e12c46b54087a9f2021c04d95af10d10a6e2da92ee813720dc2b78848810f211404394f9106e218c2ba849f0ace0a6c3338627012a5ee483f87eb25aa20f4bdf809b03020c2a14dc0950b66170444c907f112d02fe39992fe810f021ca89885881375ee418783172a8221ea043c0bd01920a54a988e69010e399441b890f01360a6c05f8097012622344408fc31142126418b952a8537237446d88d91f8623b4317952c817f021c04d890f2a6239a473288370c4e032406380970126158c3d987d50ffa1d64a8480bf1f860cdc24c84b30626027414d88d50fee56ac18b88c907b617ea14dc091012a3de47ba833d05350c4e45f89ef12410a6e04880951eae39cc2ff40bfaa62244404e80be84bf0bdca3240bf9182021c732890f106e189c3ea86ff0fd64b543d78091012a0c4c4a091e104be22b410a829a8137026c10a8087121e54c47348e65106e189c3f592d50f5e024404a8831017e237c4a388c304724784458829b85ee43e205fd531010e243c73488370ac602fc0ef8844817f399405f409baa62021c4878e651cd220dc31387b30f1a158c04d88831122077c9f784f0813754c4043890f1cca39a441b86270faa1bfc2b1829b013602fe9f78627017d0c4e9d5881a8537244c4a388c3013a5a9204dc1df11b22064a024087aa6221643d78153106e189c06480c7017a20849d5829b119a0cc4a7b889b109620f442288310472025c0488087012a024c144809b114e450204dc239228a423481e8f7522820ea40d8810901360c4c18892a4913724b448e88eb11a222dc4ac889b095a2396151831129d1233605e80c905364eac3d78091012a0bdc466891d1d8e226c04e8f76919b1ebc17b8095108a212c4188289107a08e489f484ba75621aa410c84b122e12b44b186691042541c41b86272bb21ecc3c688e5119a12b404b80930932126c259843b09d6535c20a836912a123964109507106e189c04b80931f86255424c862f062e58e2466c8cd106d23862549634919b252c2b88944918f08e445cc28925d92146418951d12911ebe3d794f8909720dc496857112512086aa788368f5f5a6c3d794c31042212c40a883d106e5a6ca8981d710a2530ca8986510192031c048809302463ed4181869b066e3f0c23c484bad361ebca618fb6905747a492991e090433edc40cc8b910324eac47382391105206645c8095104220c483f823911cd1ebe49295311032206c73288370c4e39a43ea87af1062212c415893f118e209c4a7482b90b221aca8a883c904f08e449e4821906e23842b388e49037025483f97b890334eaca98969b104e5a6c04b80931036280c44c881911020eac0c0908703ae220a40dd69b012e02444108919013a20ac40d88cd07563d8c0eb88b890575a6c0488093030208e47a3882b03ae239a48cc8bf04722462410c095012624f445f8821030241f40eb88d8927b025c0488095012602747be8f49075606044664827812202544138911111a02744a08f5703ae2372492c93d2a26243e25784b10956243ca908924893f128c24f88f12a4223f249ec4ab094a549ca90893c929321ac9d58862928f20dc04a8949275641fc4a28567128d541eaaa9506922f20dc48e8571122d39a6a858e6914055a6e06380bd03d5) (ReplayFast.packedGroup 6 0x6940df8f1b01ca017c0e68f3103963c9c0d380730d460b5cba78f2104de215e2008f3485af31cc0d2c1a501820b5c795885711450b5e61680d31d9e08bc3268f2501aa0b5c90ac3570709228e61682c31cca3c6c79a8f1729ee3c8c07588a304af2fcc79341d18aa608ba0d2cf351e2e392403881d11e36070479381c31e6206f478c80d3034a08bc116853b05863cd494e840104ee1b24ac2878701ce48520d2cf1b03823c9c0de8f191c22384c101820b1e3a3c84181896903ce290425581a50dba19c412b89fc83a33cd4724815901ca069c4cd81d12662000c002803f254a3c7413582711e46533c790533182b2074407281a7266201cc00694f0a66301c402f81a701ca074499892811e3209dc0e38f26985b03040698c2ca4674c447914141a46605024c9c0c10109215e0a9808480e3215c0388f1a90af054c06981591e2e3c9442b92a11e3d215e06a81531336264c79981591e2e3c9432f80e5034e017c0e58f2704ee071478c808b01761e1435e8787039a3cc433a88572e8a16447988f19034e035423e847b09ca203426384831e5a54f41e652e7870a11ec7b6c35508c1215e29d854507163caa038c99b13263ccc02f80d3037e06f40e181c11e2e3c647988f2700e23c7c42b92e701ce03a47b68f22a5cf09dc33a808b034e035435f921d0e4e11942ec92b9a7d23caa4c9cf251336054c06989931e3e01c478b92a185be530a4c9c53f04ea069c9508f17037e3c6c07293ef13254a8613a81a702b23c6c0de81c303823c647988f2701160b1c11292a70de2039c3939215a5ce3c8a038c1591e36070479381c31e6219d4030921500e21a1453d528788ca0dfa90ac1c11e4e09dc0e18f310cea10040de8f190116069c06980bb0d7e1c8c39388570bb214ec11994f505863b44790485781aa030406985dd242a3c8c2f2936d1e5d074616180c101a608b4ba782031e423c74046827103a2215ca4b8e4883a30b0cba78f2104e20234069822d04063c7401082330182485c72481d125423ccc1ff85531e553db69888f2e9147069c13b83ff1146119479881c91e3252ac04592a49147228c7b6808d1c9f004479083810a7653d20e8cf351c92039479381a701a655840e88f1903923cc433a92b91e46178c9438ea905861c1c72786a3264a3c7295cce4901ca074478c81c92ac23cc420092b9058649ec78e92a126535d3c0468f20a5733c9c7988675080203940d392b90f0e4b9c29d868529de21e49508f1ca50f039419e928706510746ab081a71c92022c0e88f2b0a7a0ffc99441d183a604cc0bf81d10116558406a8e492b3a00d4107820304163c741c68557254208341fd951d1e595676ab08e492b0a0fecace8f2c8527178c149559d86a603541c255858212022c0d380d30d71558606a80c101a6033472480ad04e209dc1358f211e4e3c8c10595610396071c78d8f171e320564a678f1d007e4cc4aa7c2c3045954ae02f82750a7e1f3c3c980072f492626036808701b252c4131828304fa3c8478f8f2303fa4ecc11180e70de21c9c9d7859913123cb24a8c27507da103420284090bb23cc47978f2d074203a44a884bb0841549e074933490af07040e78f1b10ae3cc2a8ec5a92f29542e0e58150982b541c793926f182a3c82a83c2771e6953e60a9813b035605e478d54f781f621a2a70c0411e51530e1168031029950161f7834b075d4fde0bb8084a7df0e7c79453b38a7e3cd24a5c53b27023cbc13f8f2104f63c8c79a806104c653941378787257e40642ec85e31e66154c795894b0701406606b80d30ce619d480c8f30a70309fc790808d04f63c8c79a806104c6035c06980ef07ea179435f930d0e4e1b442ea85d90b3219cc33a8f2d1e62138c24084911e3252ac1818186802706dc03082c712461d0496b92d90026089a491c00d001e248a9b5c2270d8e5612807c5e5201d0a2e1fd828aa613093c50052ef9e2e0b9c7935291822e5a5a937c2711e69494e796947f1e5548de0a9815902923c5a905c4651e714516496920aa27f019c07d80d8a10f06b41348792a0fb062478c426f811a09bc3a0416582ca3c92819c3f51e69406627984e09f730d5c9044fb786a648227dac1b71efb3c9416f8f169ef304540b5930e9eef0f6c7924f6382d64fd27abc1ab03523c5c78c89292d893d2e9d6853b0aa653827a4c26b1e693d1e79180ef04d61794a7a8291049e3c8279cc1511e2d3b3e0108035070a031490b4ec782ee4daa74ace651c9139a607480769ccb03e404281751e49390e1c78f289ad7093c1484c9397523c7c10180ef0f6a4afc3c383ff00ca31ac29d94f529c63c8414194e51e4e06dc78b823118e70b7c7924c6b92961f9a616d59d242d306e1ca8958828f051c1774c15ae9e2fce16c8f2497870d2c7944bbf811a390a5d5cf2129223c625d4cae71c92247648e8f24802f005c0144b5382f63c92573c0ef04ea27be1cb867893a703ac0d78994935f26bc7908e410de21c9c2ea85910b323cb44ddc491247126be20681cf00ce52c407c8f1b0356501c78b499b87fe0fec1de8f2a932b178c29f8267132a02340078f2104460a0437882490e4e16442ea499584ce1f3ca0481fd1e3a39bc79049938a7e255444b4989881201b429f94b11e4207f472092372536093c34f8f1d1e52506495b8e4892c70454a274959a452))))) (q (q (q (ReplayFast.packedGroup 6 0x39220eec08b254e0b0c4a4401798e63c7c3a880171e42045478c811907663cac20684091e6212747968f35036a120c2cc81dd156d0ece3c28f2f18e63c7c3a880171e423cd40fe83ed022a3c6490e801f005215143788bbf0e8e06d41d98f31069a102c79647858ea2005c79083ed18e63c7c08a8f19243a10142038f2b1e6a3cc42a281b5177d1d460388e7d1e5e1d4472480e512623c6a3a8ce7d048f0b5c7974017815e3c9c00b8f2505b6250200bc3ed18e63c7c03181151e32022c90e801f0d7a1d0494692bf1e6a091c20484031e563cbc2a280170765131e98a85d4876703143f38e4902d601f2123c1151e3231cc78f8031048e07767968f3507da022c90e80630d7e1d543a092bf0d7a1e1c2c881dd09063cc420684071e563cbc2a2834d0baa0df420983ae83bb0fb45e183b2815f045478c81b318e63c7c90e8025005600c40388f3524a6036c73e80d91e5e101420384031e563cc479685450cea120c05787b70ea25d147518591048e3c82057ce7d1e5e101c79884031e5a120c0578785098e13940ee8e5b1e35494e79a92e7022a3c64045921d036631cc78f806324a61af43c3803326d63cc4960854507123caa960c675243a5d142c892c0a6d7494c01993d11e563c949b5816d2eb94dae6398f1f0a8a045478c808b243a06cc16192a6a4a70ffc1fd9252a5cf3cd46398f1f00c6045401980710a764b9c324864d029e4b0491985910a763cd478c81b30116487435e80bb0f0e1b4c37185db0cea3cc4bc5815303660414012802b00e2036427184e1090213940f481871e360c5c0f252c1822a3c640d98c731e3e487401892c0a5cf14ec79a81151e3206cc6398f1f0232045c90e80310c4a1444960c2471e422efc019923387ea0ffc79792091e5531ce63992328aaf15542ab8624a56701c40a9814ea43b487479a5293806208ba90ed21d04c600c411682771e4e2fcc90e5233806208b290ecf1f04e63c9c1368f21006249127efc67f1eaf18642d34f398376250416d8f269837485c7244951806a0e22113c53f04ea088c37887650e4e2542013c03100e23ce41fa8e7d0a7600d40308f57004e3c7c10585531e423ccc04682710bc21af43c987870eba17542c885991e5a10241e483cf18361072013cf571cfa07dc016802700e209d4113808d011e3c847968279040a102478e913f01b2392407f8f1b0446056494d869f2649089e13a806107ea39f40fb80710e824b6411382c729523c9a7abc02d004e06e40d581b71e623c6c793840d1d753d2e15595b12b913b1613a84650a8a4daa709c3f507fe0fec7978f2b1e5a025c3f7400d836e018473e81591d8a1a7c35186c1027600347094ec59cfa3a56b838f289c273cd41fa82770e8124f679381b71e2e06b449e4d97811e0ef2498c16725a524b61c792c0912f123cbc84081a74a008c44b8f33241a008c0408f2306a63cb40478f2f07de24767328f1b01d63d5c7a5891d1e39225e9d283531e52225c79783e511860e6c5a989bc912f24b49d2485780e2098c135913f1e450ea69468926834b3ddc7914071875206940388f2f0d6b0e7479441a580e23cbc0d283ef1e5a215c4ac41a5834a39245a98d97034b1ad478d80711e5e39f40d28f1f112e022c001800d1e3207140e38f171e4e05644989400912f3cd40388f2f1cfa384c0d28f1f034e225a35ac0711e5e39f470981a51e3e069c73281bd0382392478c8f27011609cc35a4e7d81d203b474a4e138a76215c795899381aa0e2a42bc1a51e3e215c78b81cb1e4e09cc0388f2f037e3c6c07689931c920e5c1f888a51c23151479a499390ae3c5c0b58992914f0e3c9db485780e23cbc1f881a51e3e069c42b8f1b01da229c2328f31039e07247938f19295609cc163808b254a054c0ac8d9793263922453c0711e5e215c78d83f101da00241d4ce4901820ea4792485780e23cbc1f881a51e3e39940de81c30382392478c8f311e4e03a4232921c80e301c472482d790c63c92038c1a51e3e018c0d382d71e6601c479381c1038e073ca4b8f1b1e323cc4072808b10ae502c7918f2904ce0104940407185ae3ccc069923300e2365c78b81bf1e3603940e28f190116073479881a701aa030419e8e1103ca139421b81a51e3e09cc03181a70bba3aa479a88a70e0538460388d971e2e06fc78d80e5038a3c6404581cd1e62069478f827300c6069c36f86e30f2650341fe853b26da3caa038cd971e2e06fc78d80e5038a3c6404581cd1e62069478f827305ae3ccc2078063034e03547088e1302a601c4792865f25ce3cac1fe87930e0639f479192b31d5216f40cb95109cfb034c9884d97a986069478f82d71e66069c0698fdf01ce48ca16bc1a51e3e365c0728f1b037e06f40e08f171e323c9c16394c305ae3b1491880070d4a228a6cbcd97034a3c7c0d393e91e5615041cc974d04e63c9ca4b8e7d252601ea9f4d3e9298701c479a54978382072c78d81591e2d4fa69148f2d011e069478f8d97034e54ac79a4d97815e365c42b8f309b2f069478f81a7039a073c0e18f171e4e365c78d536d87f24cc6a3f8f2ca54303ac0738e959d2a3c6a73ec1a70396071c0e78f17295639f4798429384d60a4a616c0e72649228e9f7807885af06fc0de8f17253a3c620d2c1a505ae39246398c2c85af069406982d702a64a8479242d7a9c2) (ReplayFast.packedGroup 6 0x248c96b40a981523c6c0ee8f2300523cac79a8545015e12cc05c8f19002e3c5c90e8105003e01c41618f2529220ce47909495011a1b4406d80e518351b460dc84652c8e4aa2054c1dd1e4600a47958f350a8a02bc00b8f170372119490e80710da202a449180130586384a368c1dd1e4600a47958f350a8a02bc00b8f1700e21bec36881f4815f00a479580171e2e041413c827d1e423c9c16380af271d1bee0148f2b03ba3c8c00b8f170372119490e810500e24f9c95446d18586390a181c545030d077695080171e2e06e40148f2b08ca48747088187a85e5d2c1c040b99e6a077478f80171e2e06c40148f2b243a15141ff86fb01723c8c9508947058e1e1479340b98df6035c0148f2b03ba3c7c00b8f1703620414038827904fa3c8479381fd06060b1c7628ea1128e3cc43748e7d0da23cbc05c81868df700a479581dd1e3e151400b8f1700e21bec4dd81f51c870b1c709c3311e4d26ee00b8f1703ba3c7c4a382c71e4e1bec3db494780523cac1ff80171e2e06c490e808b03ba3c7c2a292a68df700a479583ff03ba3c7c2a280171e2e06c4045921d05864a9c0fac0291e56005c78b8105004a00ac03880db1cfa0364797840708063cc476a8f2c83bb00c437d81dd254207d479141dd8df626ec0188e1304fe0a0c13d8f211e4e3c8c0ee89469c271bec9494c73880e2fce27984da937700a4795894987fe3cd237dc0310df62506141893197e608b237dc6fb1e6624c473e92a11e5e3c8c13d9310926314ec79386fb1e66153c49880291e563cd41ff801702fe5ba478b81b1011648740828033003e00940158031254a054c4a08f2325ee0ab4b4482ef23ce4e424a0c0171e2e14ec79386fb1e663cd42a7893100c200a479583ff0362487404586bd0e4a25040188947048a3c824a3c0291e56005c78b808b0362041490e92d708ca3cc4952815300c20c0ca0a93231e3525060d8827f27023c8479790191da124c60148f2b1e6a0ffc00b8f170362022c030921d020a00cc018807105860c9c79192a1045a5d3c98686bd01ae3c8436887870606061c24085a9079a3cb42cc8ec10bb64fac79846fb82fe00a400b85632dd21bec2ac861f023d1b1e2028f2e8767046c08e85568053005c78b8033005206e49d28f308053005c78b83b300523c7c1638f270ea21b1c29d82c3243a01c43c283308f6f01c4198478584fa0a047918f2125422efa014c7510d8e0ecc16180171e2e0184018855325ee5d3c1168f351e663c8c79082830bc64a8479381b70052539418887092eb11d464cd8f348e473c9ca588f208e43005c78b8025005601c49ab81031e4e4d1c1638f1e8def179479a46d3808239f4460841d1e5a0f3cabf46c780660e221d9c03307124ec42068f31002e3c5c1f681b9080a3cbc73e8105243a1024796808f25ae4a940a980610d7e1d9435e87871e6a031400f853b00fa392479283b31e66197c23d849d889611821d9c3a10bc2108425c85d886574b4c78d428b92aa4a9a057c6c7124d00a604680171e2e4874082802b00e206dc0148f23015e3c7c13d828b268e44fc07f8e491e36056419392a51c263cd2193c27b0062553a145c0291e4602bc78f827b002e3c5c0db808d00c2487401883ed081a102405d86bd1e623cb479a87230f0e166499986750586176c29d8234815f005c78b81b7011a018490e82c7015e0fb420680bb1e623cd43919332815f005c78b82c703fa06dc0468061243a00cc05786f70e421d04121832b0ba63cd2014c0171e2e06dc0468061243a00cc1458f2d00523c7c16383b3015e1c843a0832707de0fe478d8f2f1ce63cc21d9c3ed081a5394798849d1e6900a60148f19023a046c00b8f17036e018401885570766035c1f6840d046a53947988f35058612763929332876700a478c811b023a155c24e428b80523c6408e811b0066102414583b31e3d0a2e20480291e32005c78b81b7011a018490e8105006607f416380af0dee1c843a08243065616444dd934b1e621bb426192312af502be96c9383124d00a600b8f17036e0c3c11b810502fe00a40c384810da602bc1458f2d2472164498d428b820a005c78b81b70052061c24086d3015e3c7c019838d0a760a2c79a46d3881a102479884831e5902be90e80171e2e06dc0308237015e53943c38f35093a14ec2aa8553295e3ccc79685e30b3217520eec2c3046102be1f68f3507f65c847964029802e3c5c0db808d00c2487436980bb07da4ec200bcf35002e0774791827904f63c8478f80af0dd200a429d8e40805302bc374801703ba3c8c13d8f1f04f23c840fe875100523caa3a8c01701ae1276019838c815f045478c801703ba3c8c13e8f2704f23c84181827b1e3e07f405780d7243a041401992c70da2090c0c385910b3212041e68f2c8767155c1c641dd83ba3c7c79281151e32005c1418f2704fe3c8418182df256605b44b441dd806648cc95080af022a3c64045921d002e035c0198071070a3cac2a292a70586251a057c01701ae030c08a8f190232045c0198025005601c405b81a903663c6c7938e651d760a0c79a8e491e463c7c0578f2b15ce24c479740af80e226241c38f32802f00cc00b80af070a3caa057cf3500560094038801701b2036c0578f2718e63c7c08a8f19243a15141ff83b31e3606a40ee43b381b639941698e430cf2)) (q (ReplayFast.packedGroup 6 0x26520b4c063046a3ccc043806700121c1c38192d92852088cac88f2d03ee3c741a98053006d020611a8f33010e215c033807101f64d2489f8f2104fa3c9c04082c71e4a3c5c0b4807c81033904374874d001201c41708081259609ba040ce410dd24b1c0fe8e651e360c5c12185d3177e078404042e1801201c4375826f9e320cd424084911e5a0fec5e19276846b3cd47bb8f2304de0b5c11a8f2e84df365c16b8f2f07ea3ddc791826f123a3cc2137c2d71e5e39f41fa826f1e2e01847bb8f231e92399478d81ab0bca139c20f83bd05ae531c79742938aa652641c5426f801201c4494814a84af0fc41c7937c846b3cac2f2826b1cca3c6c1f88e7d046a3c7c5d485451e3a564437892d90e4e1c1c2ea8ea91ad6164479392891e4108d63858f33046a1c1c95f8b5307e2021404180c31e5200841c78349045e14ec1be42358bca399478d8ea91e4e3c9416c81dd8cbe05ec17f40a9835e06e478d80a91e2d061e0dc81bb25dd0036a778f1d007e00342048f351e5a061c79981d1874217844608f28830f25440e8400d801a01c4ab7416580e200349a3414382b23df2006ce4d01fe3c6c0818f2f1e4a0b0c16f82d91e2e0034793413585b20cc205cc50b0a6d02be0b3814a8157039478d80ab02f23c92055ce7d1e5e01c4072832a800b39240728f1b000a02a60b2807d801201c40a5400581ca3c6c73e8f2f00e23c5c002815325a500169508f2304f63c7c13e8f27058e3cd429f82791e42390494d869f0dda48c4055813b000a228a014c55312a208ba012c7930362513c78c4017866a3c62009c39929350046038806b2e3e3c8435387090d3e1d2c02f808701b24d1c1418f231e6a3c9c95085e307f650a414983210bad00260148f2b12923cd40088f31002602a409a80b91e3200a479580171e2e4874082801f004a00ac03880af1e464d8479781431e3606ac0048e49227e03ec205807d1e5a054c04792a88287004c0088f31004a02bc791802b2d7e534a057c0291e5602bc78f854500223cc400980a9026a005c78b921d004a00ac0c381ab1e3639949968e4915ce3cba009c135015e3c7c0148f2b002e3c5c90e81431e6a15140098f2705023c8472086f10e8e2484794414381ae04d40578f1f00223cc40148f2b002e3c5c08280ab1cfa4a847978f230e4209e40a18f351e421b242a283a8826b02bc78f80111e6200a4795807103ba39f495080a91e5e3c8c06b84f30e4209e426d8f351e421514493900d026907760148f2b002e3c5c0578f1f00223cc405c8f19020a009401581dd035604e478d8e6509ea39240fa8f351e5a15141a68235265a3cbc57387e71e461d0ca699231246a53e4792423589ea030c77e41dd815e3c7c0148f2b046a3c9c0ee827d05023c8c7908f35011a07f42a2959883bb077416182350f6e3c9a11ac0171e2e02bc78f82c703bb3cd40ee80af1e3e00a4795921d0a8a4a9c0148f2b015e3c7c2a280111e6202e478c8033004a00ac038808d011e219c7908f2d081612441e680d92cae169483741dd815e3c7c0088f3101723c640148f2b006601c406b81dd011a023c7908f2d09220f3479a84e30b4a1514837886683bb02bc78f80171e2e018490e874125b23cd40148f2b243a151411240af80223cc400b8f1700c2487403880af01ae09fc141827b1e423c9c7918f35011a06dc95086bf0eaa04d40ee8f1b09ea136a0eec0af00223cc413f8f211e6a023490e827b1e464a8400b8f1700c20a0c79381b70d7e1d5409a87930dbe1af439287412556035c082801f00e20cf40ee92a90fda054c0418e4883bb06dc26d84e309ca19cc0f28137065104d605c8f1900523cac24084911d463cb2057cf35026a02bc0148f2b002e3c5c0828031046a39241cb92930a760dfc3a19231045a0b0cabd8256826b02bc0088f3101723c640148f2b002e3c5c90e803103ba04d479a82351c92056478d84f503ea3cb4137869283bb02bc0ee8e491e6a08d605c8f19023a00a47958033003e00940158031045a08bcb44854f1e6653dc3858f2283bb005c78b80af00223cc4054921d020a00c40ee86b9036e3c9c018893083eb102cb8e41dd80523cac1cb80111e6202e478c803300e2023c0018f2d00ea102c24883c70d52136c1e7876509ca106a057c0111e6202a405c8f19002e3c5c90e8105004a00ac01880711e5e4cb42038f1b01b206ac07e8e4902b213cc26d84911e5a023c35c40a9804a00ac03880db1cfa03642038f2e802300c40548f1f015e0a0caa780a91e3e02bc14180171e2e06e40148f2b08ca02e478c811d023648740828031271e1b2c3a381dd25ae023404780111e423cb41c0853b09be08d42d282e90c49077601881f4815f02a478f80311e4e02bc0ee92a11e4609ec0fac1f504df14ec11741dd9e4e07740148f2b020a005c78b80af271e1b2c3a392ab01523c7c0dc846501723c6408d8061243a00c496b826f00223c841c0827f0a7608d479a82ef0c9619d449d41dd80523cac08280171e2e02bc9c786cb0e8e4aac0548f1f03721194030921d03ba4b5c1378e4e83bb02e478c811d25423c8c13d82e10a7607d2057c0a91e3e0c9c79192a10586005c78b81b900523cac23280310462252c11640a9802e3c5c05782c701523c9a057c1dd1e4600a47958f350a8a02bc00b8f170372119490e810503ea) (q (ReplayFast.packedGroup 6 0x204724805f0026098c13f82831e6a3c84793808d00223cbc1fa85e5004e3cac1cb800d1e3a324c03e853b0bb2175433a85991e623cb419d892d1e5101f60028f3500223cbc0138f2b0e163ccc1428f250cbe17f42c6402780223cbc009827f1e423cd400292a10102392403e85531e5251fc0138f2c80fb3cd400280111e5e179414280811c923ccc2fd83a114ed0036046805f007e093c0fd80770d3e1a9c3798709293a4c04006828f062a17243c94011800a004c79a807d1e66178c0408e4904fe3c8413192a100223ca41cf941902921a9c0a18709052208e451b4149a0fe51fc539853d1e55050e0408e491e520e7c53a4011800a0204724801304c6035c796801128323ca203ec07d269e3caa03ec0811c923ca41c9807d002609fc7908005028638e49848f1c828702047248f29072601040098f3507fe09fc790808d05063c9c1318005254202047248fb5266901f679a83ff000a4a840408e490a763ca4020834907265072035c3931e51004e035807100263cbc9588f2d028601f4795414380263cbc0358071080a036401780871e66154c9eb407d80263cbc0358071074a01f479884072e3e03647908f350b3216ac435407d80263cbc002800900e23cd403e8187035e06e478d8f1702ce052203ec26b069a0fdc04792a10102392402f800900e21d0495f807d0ff6091c1c0407d84d64a840408e4900be50a434f800900e214eca718f1d264a054c9698f1b028648da009c0130102392479983a1000a17ac2078285005317ec53b401380523cac009853b00fa020472494e102c901f60408e490d3e1cf4635401380523cac002828501023924a718f1d007e059435387091e8e3cd2006c2651ad500160408e491e46001479981a503a23cbc0098f1f04f6154c006401383a23cbc8198f351e46004c03e8f2104da07447978e7d0102392402f81e1011a1d0496c8927058608d479281a500da002403882271e5a025c06c827d1e4e0b1c7dd8f16844f3c8c009807d1e4209b40e88f2f1cfa0204724805f03c202343a092d9124e1af437c86bf0e4e07f4113859904fa176c12183251e4d078679281e11e4508d603e8f2104da02047248f2503a23cbc73e8f23034a004c02f80d707da10342048f311e5a3cd41138f3903723c5a113c599011a1afc39384c680fb01f479141ff80820e7446041d19e4600140e841a5800a06940e8d4d51e650696b5f8f2b00e23cbc0e88f21012a4d1c78f81a51e69074611b81d11e5a3cac0408e491e5e0e5cb5f80051e6601c41138f1f03fe4d1c2d797771e69089e00980811c9209b43498f2503c34ed449e41d1ad7e01c404b93471e3e3cac79a8f2f034b09d40408e491cfa27ba0b2c3971cd102ae207839d118623041a58e690b8a1a7c39a83ae80270014799801329aa3cba009c01300fb09e414a4039a46e3c6a009ce7d000a3ccc79a80131e3e1514795853b28fe3cb40408e491e423ca4013c599081e0fec020839d11860d2caa4889b0a3a4e82009c53b00e209ecb5f956e800b02047248087000a14ec0098f1f02ca009c795853d1e69009e13d80811c9200343634013a76600160028865000a01b403585630ab9001679a80870102392403880131e3e09d4113934901b23c84002827d1c823c9c94d869f004e01ec0a9807d1e2e06dc163899b0515009e04093ef1c91004e0f08f35010e02047248071268e0fb40138f2b00723cbc2018407182a3cb4798801324f63c74055826e80f3054c0a44013810239241a680130e8e1aa4047839900e2061c0d2868f00f203940a993e51e3500e60408e4907323ca412b80410e8e1aa4734402784f6021c00480710fde10241c18f2f1e5a074401c922d0452009a0e8c0811c9209ec04380710fde074479741e1810e02047248071046a3c7c0b2827b29de3c740f0826f1e561fbc0068f2e85af0834117426f810239241cc803f07da0024038941f00ee3cb434f840b0e7a3cc41bf9287048f3df490542359e6a021c0408071044e4d2406c8f21000a390494d869f010239249f780811c92538403b422784ea021c0408e4900e2035c1f681e1046a3cac3f78f2f0bc2089c0fe8f21299e07e478e4235873222920f0c081015639220d2c08129c23922040cf35046a3ccc040853d1e5614fc78f853b034a030c767822e834b08d479980810a7614f4795853f1e3e485ca4c88b682d309ac3a04081848e020479582351e661c2c0d24081810205a47918e651e36103479884051e5e139c0f084fb158107862048f2d080a3cbc11a8f3324325f0c1f294c72b9a2a0a0b4c08108123cb40478e651e36103479881af080a3cbc27382351e66178473e83ed050a09ac2fd886d298e107a040c2351e66021c03880811e3e05a479180fb268d05a60408f1f1d9e399478d89411e4e06b419e82d71e5e0fd411a8f330bc60a1479785fb10de21b49414081846a3ccc04388571cca3c6c0408f31035e0784793826f1e464a842f181691d5109be0408f3103c23c9c33a8e651e3606bc20082351e66021c42b806700e203ec9a48f211c822efc3788e7d0e4e3cbcba285991f6e3cb20f0c401046a3ccc0438e651e3601c44e98f2304fa44fa040c2351e66021c42b8e651e3601c404080b7035a06a47938f19124a26ba040c2351e66021c42b8e651e36020479192a10bc605a47548f271336) (ReplayFast.packedGroup 6 0x381c70685c51c151b967358edc808b07e412c80450dc9215e2d985c1164920b60d781ad1049201e06c84d50ff74fe424c4261813a12c48fb82608fdf192c176979705e11fb6314862b1a291f9e2e197ac8f9f023496f47b789f24c7a35cc6b911a23cea3c2c5830a651d5617782f105060b5a3a8d0ab2072056475b474ba6e65932392c18103ae0c4440394432ec11c8ea0382ee8e430604bb0470b894e18ac3348ffd2c2a54d2384ce2126b11c1e18786868ddf19a415186ee8df70fc420e46f780fa187cba0415f80c2017c0af46f1a81e17da376c3170cf51baeb1e8d1b06ca35ba30bc4ff0c7a185a369c447077e202423046d18c9222b2363c189031e072424a46bdaa7241922ebc5d70cea2a0a35cc09911a240c412c903c8d6b026412890f88d3b00ec02280471d611a4e010803102611a3e14193ba8cf3030c9f14675a9da175c1b18a708baf20b4a7645d38cd21eca2d6d68b24b9169632486828b3b072ca5a4599987a078c61144c786220c94659440988060f1a1dec3f929710ee602f826725010ec60e094a303e10ea63e9860d0a510e0e2ce871b060d0e0615296dd23ad0dfe02a947a8677043cb6f433980aa028a195c35707110ca6227844d24090c9e5d28bba86430c448f0869d06850c5618a85650ada29c218aca730ae62b2a181c569159d0ba632486430b150b861df85aa85a715c43e3429182e22162145c031003e087213fc669289109ee18881d713c109e61b4806884df187c10d853684b718348fd4247854a0bdc09582c08487075c9c3423583ae55da113c6090c0a12bca2c42258c662a820aec65902ba1b3c3f14221896216ec3e941f5895e07d2105c7dd0cb107d6091945883db025c20594d0801b00347c58f6f049e3dfa0f0d0551fee055c77141d183a247742f1917683a317842f29178834b36f425c8dd6830f0724b1841698c36188c1774165896219520a4c0d3045d050e70a8e17207504e61368bbe826b170c9e340b78b6257ca058c58f2da102ae11c9518815310f41b484ad08ad02060e784e080fb0efc2d64079895e12ac6d5407187c601b617983e880d718acb3640398c42186417640278b7a1714282825a804b0fcc0dd8792803703ac0b44011911a236c18e832513390036006914704aa440a006c25904a243f2004c0ed279d001e1dc9416800b0014003926f1e41001e0048f27000e3c7c10592448013541c0024007800a09d479a40058ea2001c78f800d000a030c03881351e49001e00d8f17000a0204724800702b23c6c16980090d3e01e2004c00d0102392400d8f17000a036c02f800925360094046808b001e3c8478c8e810441001e0138f23001a006c78b80050102392401c800703563c6c169806b0d521d9403680111e5501b6002801b1e2e06ac78d82d303723cc40d88f19010239240368f290dee1b4a036c00500363c5c0d58f1b05a6020435a8e4880d7001400d8f1703563c6c16980db01023a547244007804e3c8c00d8f17000a036c06280811c92017c3c9874125023c3434f92d9000e01ec1118377257100e600d8f17000a036c0408e49011a022c0588f211e323a0494a4027801a006c78b800501b6020472480ff1e3606ac94a82c3004e02340458baa804f006c78b800501fe3c6c0d580db0102392402f94e12501005e061822c801b003400d8f171e4e06dc0408e4900be001406d80170f261a7c79480811c92010400280db010239240048071004e01cc1698038802f003400d8f171e4e005c78f82c71069005e994800d801a3c9a009c4f503e90036006808b1e3200240388188801b0b0c00d8f17036e001406d80811c92017c3c987410d3e4aac03c801b1e2e00140408e49001201c41698f1b263241f2002c0131e5601ac002840d01523cc2002c06b00e202ac78b81b903563cc478d800502a607b2002c0131e5602047248005001a3c7c03580ab1e2e06dc793875100e201b479a8989002e3cbca588f21035601f434f86a725361c249a58e411dae04e4792853b28fe27844b98f2d07ca531c17e8d788157005c797875100263cac002800d1e3e099c0408e49001201c40a882c300fa1a7c94d8221044a001c29d947f1e5a3ca40558f3480fb005c79780811c9201e60138f2880d7005c797875100263cac002800d1e3e099c0408e4925423ca4020839d266a2554047853b2661009e020839d1cd1005e0098f2b00fa009c7968f3500263cac202807100da01e403594b11e4216640068f1f03fa1d4400282670012390437486f1258e1d3439382430baa177421a83cf076212040c1801680f3009c796808f00263cac202875100da00140068f1f04ce4a8403880b7177e01e439140b780263cac03ec53b2f0501e63a88005001a3c7c13380811c924a8402f800900e21f3c953800705860b1c94080791e2d01ae793840500e206ec0d68f311e364eb427b954109c1009e009895880370024038802680270024038801b016e004c013c9450295006e0408e49000a4a840068f1f04ce384403588a480273cd4013853b01023924002800d1e3e3c5c0098f2f04ce4a84038867907fe0c0c00d8bbf08ca3c8479884f3080e1384a589540804f3c5c002800d1e3e099c0408e492542017c79a854507fe0c0c43387cf254e1e4c00381372f49004e002800d1e3e0204724801195ce3cd2006c0052542)))) (q (q (ReplayFast.packedGroup 6 0x18947c5c44f089a00da4a2c945216d3b2660f8cf9062232621acc3592db91af6a9c86bd1e820f5c83a4ea18d02138a733c8ab26b5395e5708a150512298a70ac3f50bca1082435d3f101ae21aa6f8c66709465e8237ac6310b8a4cf46f891f912461f8437a869701de17b26f8c6312981370e06a83c6985b10bc2fe4c1b8cc619a464e4c0786ee13ba5faccaf03be350a5a9c46516a5249e72b8edc90d3022c99d484d97a6301c1bb8bf48de7030406a84368d93370c6f843b3896e12d46974387a3d247c48804375a0d250f405b4017802e485a10bc4b11a090806257939c83c30fd4807411d9fa60012021cff70086501c84c811d03c2519208ec043280e42647fb811d022e0b040f0c37503323e5208ec043280e42647fb8193219206fc0a84043823a456c021821720aa4dc49b786e722160b04a32801f1dc6078430e93fd213208048bf8333076208fe27a867e840330b434f86f301ce399c8918e63229a07ec127823e823b010c10b90551fee4b241609465054e1b9cb6481e1229a53348bf8ec925ee448a021c2171fee3e5402182c105524ff41c340439fee3e54021821720aa041c08e915b299e03fc434914d224608041d9917f058e500436186c9109a4a341a389270a765afc1c691a11d42464a1d9c1c104fa306c19882a50c960bc2100c1532476078208ecff71f2a022482a80e1023a0814731923d248a448c069826322fe46840db82c704020e1e0cc90988403085c7fb9055020e063470a92a507f610041c3411d9f2a3fdc10b8199213206f470a8201229a09447fb80e10d5e085c0cc909927fa06f40c6905500c204748c983b31efe06e48ce84912336504c8c443b387fa0fdc1c3d19d0922466a08ec11b023a00cc91493f927a210341d983872bf108063518f8b04023b8a7c5c1bd01f24d5270ac15325c2078210bcff72192085c0cd8f94842f43243738ee306ea442c1609465054e385406180c101ea0914198915b229a45fc19e82169c2b0dd416082a90c3a519486486e702fa3fdc82a8155014a0f8c0c990992806071c74b917f0d0600421bac057014203cc8648ff706ea4154a038e1486eb030c06080f522b603cc8648ff701e23b8c0ad813302fa0dd44d8819303be0cf484c89c322fe0634b7a913686eb03cc07890c91fee3b8c07a915b01b6031406080c300ae0acc91e914d011a09941ba8e15832642621bac15b00be06240188033023a0dd434f92d122460874116949f045d0dd60d586c10f265c241ba838523250336a018e15019a375cb494073807a03940ad80729eff0234132874090d7040c21b486590d621927bec1d72cb506860d084ab28b93dde96d8f889edf1874310855a9e933d246c885c317113d262e085bf16a13d1eb228b890b6e37f23a4c5c10b7e280a1d1d23f0e920e8a79dc5bb0fd53ce62b484ff2f013cd626686829e6712cc9014f31877e505a797d2150ac13cb622084b526993cae156935c9e531634a204f2783023a02792c6290b72174a3e5c6290f951eee38b877d061218543dd4f2383920632790c43f0cd2516238ac3110e2a3a025e0cbc10b7e2eda78fc6b1256a4a8a78ec4b32de53c6eb0090072de53c6607c92b69d9f0c5c7674f17813235aa789c4191e293c3613586c49daf0c4475d4ed586222782768c33704fa17f2767c34125f24bca762d5b314b53b062528c2a9d7712bc0c0843f2e565d8249ac169050624d2758c0dd27913a8e25593449d2b12ac2e94e8b83be555a740c3112ec139f6bbf878d0c560d8c20892fd09e2066caad4e6b83be5a9a734cfcf2e2240b2732c6210ea9396ea0192490311393e0ef973a999712bc66542418b2a0902726d37b2eaa0faa724c6370b9e596a721c53701725cca720cff12186055482748e7838e500a46fc8df11cd388630e86232e15385e08b950a9c2b046c0c74bfd8c6a18bc5fe4e13acba19046104dbd888257446de4e118b7a5842490c5bf12410c0e2b683029c070ff49434deb8c72537a24fc395093d375e1dd97b49b7b128c9474d9787ea4d4a3e0c7c12a8135ae25594389a7b0fdc74548a787a250122cec3f1114d0b9e173859c815f06fc0574c938a225e22635c0dd2ed5180e01d8602983709f4b3a48ef8ca223ba60ac02f29952f0e3319340977f18ac8a447cd8c561f325ddc5b32b0117be33285ee907319147ec47c190721f02477c62f11dd0aae15595c8975715d49454ba99a4234f425c8d3096a7418cb5841878922061a573c05924c927be0d89774926b186c49a481d903a464a4e9c6190c420caa4ddc2830465230e27f8567118526be314895e933b19a47fe44a989520da4a39499bad4e4be4a2b49958c2a0c224c4c7990c4e12a4ab185bf0c1a1eca1bdc1df06f5256627f80a90aca42b413c4955862224c24a8c7b308321e34b2784ea82bb04dc0ae494b864a419a4a4c567128f170432a44d589aa19fa461c8c3247d25162f290ce928343bc32f90c8927b1d1c12b493b83be22ba498c2a324b524b6315945892530d9c4618fda924b12940c09616924752fc3294921895a54a20fac62b03e924763138f1291b716f43e948d185464e5a461d0ad0a51230625781230d32522245bc1d723da4be4b5348af915e3a22452c4472b364e4a451c4cd2929226e2d89618911b06046f5486b90d638142e78e0890d7171c2e58e0290cb) (q (ReplayFast.packedGroup 6 0xf1c01a924524b10e9e3cf876f0d210c1618084dd060a34046868d0b19fa34142b885b91be218c41d38d069be312843cbc7c90ca90c1618084dd060a0e9e2c797bc860b1f246f89779202e1f24251902d202e0c141b495da860b128c81143018fda0c0418283a71a02342c67e8b2d0b7a12842eb8796874f4ee43e48df10fda0e9c53484a3202e0da43cbc7c90bb751dc34845438f92235c53943a7a02e1fb459b8d4d1952128c3e48832860b0c049dc87c92ef20c146808d0d1a1633f45968d070b7a1284ae74305a7721f246f884a3202e1fb43e497790b0a408c81684a30b2219cc3e4843f06d2454480d90a1238a0e9c80c83050b5e473427e851704e21e5c9e891c10a86176cbb6501986d2311c62088c318710c0680c925906013d563e488d68603505c3e483011a02343467e8b2d1a0a341c31884a112910c0680c94170f920c046f8cd331a2234e469a91f5095a235a180d017282e1614bbc87ed0946408c1808c37165e060404e90a121463d541e8892f21490c0621f8369235a42840c08df1060140b668e95cf1a2d176eabc85da86031f246228d5f1aaa0c0431884ff0f2d37c66f88c40a0475de480b87c91a9e573c6a4501ba396471424190a0a0330a0410950178b7616fc6a65011814e0154230500f814e015c05c466d83be19b2806c3bf288a1262803c58d0a61400e68e96531a9d3ff630c95749fef077c4e14ff3908e4dd27f7ca771fcf0a2450048078786201a7f2ce792c4638427f0c5172e613f3611b97189f570c5453b4fa7aad631023e4c669146d19b633684f10f92478a7d2d26709e11a2602080e50d113e3625296169f0f329c2668cb29f03199c9004f75a522052a7b9c34906dd3dae302860f2a053da621e892c9ecb16e4bbf4f59887e07d27a2c17f1d013cf62e28e10924715ac4914f118c461182784c3112db24782491c6310b6217144914e7f863a20a2384c7090689399e1878684895316fc25446998d32394e257923e8a431484a6b4e21aeae4172704ce7f072640a26fdd10921ee151488645ed8b6217142f64d77894a174a49ec51120dd246ea36861f28bd159627f85650a51235e3149036912f12ac32a485b8b4e3632429ca7915a215a456c449f893e3c448e491d48fe70a0471047458aea290a24fc8d7093e3c223a1d75d270a3c0239bd22928c1080e28782030a651b160e7956b06651af600b94648bb317640cc81951f99176600281931ec9155687090a10326402a260cdfb1bfa47cc70442e381263dca149cf9703364332132c2652cd2216c567426595c2214c53c4141849e3daa09dc0c50709005e0298203242e030ca71801705261554029804680cf060465240478a62087200bd2dd02e204ec37392dd002e05ec7c94017828204ec033826500a6485c06194e325ba080c00b8e670a9e19340a982c301b63c6404480471f9643ac08383f5254a06c40db81b9210a434c44b90e6808f050409d806700c2014c90c921704ca036c0d5819b202e400c7f483f507ae011c36282511cc63f820a0c13b00a6485c96e80fd1e321b9c7d290e502e2066c808413b80a6080c00b92dd05ee014c90b86e701fa04ec7ca8053242e030ca7192dd0406005c7338f1901b603f4161864d0a9e0994033813b02e2054c04481411f9a43c408383ff254a06c40dc8ffd2112225c876414181124b7478c81530406014c00b82c3242e03f406d86e702820ffc7ba414183564a940838ff68277019c1328053242e030ca7192dd0406005c733853b02a60b0c06d92191e321b9c26082e30d7a0e3c12b81410e861d14918878702e2158c29d815305860874002857f2b5e041c3f9813b1ed206dc2f285d9104a357a35ec2e30dce4b740bd8f9085c7080c029801725ba3c6490b80db0186538c29d826500ce0fc4733854f0c9a054c161808905c605c40bd86bd1f92041c95281b1036e06e484190d1112e437a35ec3f103564a940838ff285c70b8c28e935a8983014c0b881530586087428e84c1000a3d647c3893d0fe513061f8808905c642e47f381ab1161019e96e92191e321b9c729806720463cf40b8819b1f55019e02992170186538c1018f811ca614ec07e86e7043a147403390791e8a41b4171c3d7008e0e3c1a482570e6e0dc2033c053242e4b740bd8e5301fa41547c083ff00a6485c06194e325ba080c00b8e530bca3eec0338053242e030ca7180bd0406005c733821d2b5e15fc1328f811ca601942a7864d01fa036c06286e705c65e447da843b23ce11d427283eb2d5e1af46ce8d0b1ade35fc48d841f1aee18cc1c786910982551a7c0d2dd1ca605ec8294e5382d64b72132c2651cc64b740b58e5284cb014c10192170186538c96e801724323c640998fbb1f021b9c1324f818406491249ec93d0d953dd68788fa702e2066c80d426584ca09c413590b31eea066c0b88fdc84cb3e341328f81216a05c40cd8fe49f1b3e34860817103363fba729d2191ca64114132904c9ca7486413b827104d640f472991409c07380c8ba82712285380e132826b22a505060dc84650282380a7fec1ab036e43527f8c10f28551236246840b2d5d0bee32382fa9fa70604978459b8b8e166a2ecc3f504d617942ec4bfd8c5218ac6d746b38c662ff204fc3ef07a6106c359809e9f9f479c2304fbb8c9a3ede152931c85f70bec15282ee9f6b) (ReplayFast.packedGroup 6 0x170459a81811e3612d45984487aad619fc3258bd686d732a469f81811e3612d4692423b89664cf4ab58d3480d710fc3e4806b196235140c08f150fd619c420792550dba122c1b58d6a80d71f2411d818100d61f4c25987dd07cb55ac99e8caa847710fc3e487d30fba4cf411d840f124a3c54259956b1a8108ee3e486710dba1fac92a8181124a122c25983a52ad60f9478b8d40824b105c11d81330fda0ba4a9087c9024a1a442438d3b1666089425786551292158c3e08d348e0f008c91346918b8216cc59d44878f92060438342e988520b542fb85fd090e13441c2858b05d212f628896ee890f13ec342867f0c965332092cd331a9e2cdc0c084a1087e10a41e787c90e0e16dc2fb8d250ac618cc32987db0ed21df44178691090e122c09284bd2a911c1e250843f0fd6495424583a52959105e3f68c3f1876311c61184a11602170420b8c3d03be1c1a20bcb011876128421f8c3f0b8230ec09987ed0f92105ca628b9e8e0f1f243e9973b0fba12cc99e8fa6847708ec534435b8f9234cc6548b3717aa12841888f50847708ec3f6835b0e0e34cc69c8ca516660a242dc84af1e4a1e3492c9495061e12cc4ce96f303ae34c423989c08e0f1c1c3bf8b3d0b821c723cbc2a30f92140411c830d0e321ee43208ca28eff16e438ec43f0f92587c492470789421f246a68ca9166e5da441945c986223a8a1adcc3f1876311461185b909421f244198b00860b30fc2b88c4484bb1bbc2918690847729a409987ed04760d6c1828d331a7234ec6528d37095e16e42b887c90faa1bfc34b8b33051208e48f1825d1dee103c1b5c099074a0f92182c26514f208ec53884a10f920c146ad85b32d510c163f6830514e10d6e3f6835b187d08ee3f6823b06d634e469d85ad895e12121b5c23b06d615962dc85438b822cf21b5c26506d512365ed857117b90e9e657857119610dae3f6823b06b60e9c1b544898f925aa2242c7c9208d0c163e48304882f211c32595312b1619fc196832f0966108c7c083a507c50e9e325843f0f9219fc259892486d7128421f87c906d61ecc33887db0e3e0e9c20b8cb10c6a194a20bc7c923c208dc1ec907f1aad0f6631a8654874f2f5ca0b83a5091a3e021b5c4a1087e1f2427f836b054618fc8ff436b8f92573c5ee435b8f9230ec6228c47060b1284823423b9a6630fc6a6823b1a925da43e481810f2d08ee6998d4d1a9e12843e489150c625da432a41338266299a0c1c3050502084c1ad9770826729a40c187ed02660dac53641339a6610fc099956b060212cc9018d4a826734cc21f84ad0266352c7999494826735246999495060a08dca7a81330c7a3492099d4950966190c34081cf061e30fc21f87c9047604cc1d3830709fa1c742d387832c9104ce25982a105f20bc40998d2503021dfa182c5ab1fc216a211dc30f187e1f245ea833105460a041d384fd0b51060e0c187ed047633f4680843f1a0a30d43e483052ad612cc1808d090b662492180d5410c9214441809416860b1f246868d05087e341c1828bcb11e2162c146c5f9051a17da1d3c7b927aa1c641d28307046e16aa182c63109fe0a8c182423d8ace29ca11dc7ed0f9208ec6998d111a7647d42df84ad0fa61f743b585ac847708f43f684a314e216fc11d836b1a320eac2808f3f04722cba1b5c5bf0f92159211dca710b7e128c11e87ed0f9208ec68e86710e3e0d8468b956b282e550483f84b3074a0c3c11b8f810c2a0c1a1b0c7c92b6e1f4a180c4dd06b65e4211dc23b14e10a6e42385f70bf254247ef85a726ae1864340428d908e192cac593570cfd08f661f8c3b186e08ee1b485bf2bb506162b187c08307299c536818503061fb411d823d1a3608f41d584a30f923cec92a94950966572c687423d8756128c1b4843f0d221d9c92a961f090908ee1808a74830b0c0451b87ed0a8634520c1ca67060224043f687c9074e344461b88f51a32346c4798d151a3a0eac1ec8d170c9232842b883ab09463cec7af8ef72026495496a836106d608f411d85c9051a060c14d84890c2a12cc38383088307060c0c29298851b105c146947c87b3346cadd8e92874f0c0448087ed0f920e9c2a183d91a72159621f8369095a535a1ecc7ed06020e9c2a18369095a24041ec8d3b1ebe34da1ecc7ed06020e9c2a1890106d212b43f687c91e761f543d4879d0eb2159426083ab206a17841ec456586d2559453a45439a9634cc21f818105350e9e2568c43187e30ec6228c47087e15c45dd430186020e9c2a18d0b19fa34142dc8d0102fe3d522a1c5431942150c1d38d1b1a22405c3f687c9205a2cba2a1d01706020e9c6aa901906d2150c69c8d350aca1e7c3b780a91a41150e80c8369202e0c041d38d551f5640641b484ad06020e9c6aa8542a033405c18083a702fe34cc7aac7c92c3e01aa6aac643292a144424781c9294e18921d3d019074d1e5e035848d896655aa1d3d7790f2e5de480b848d202e5de48118f5506d234e46aa83a720093d561b484ad0f923d54aa58d34a04712b4811503186222f5a816c4a31065406e018962ca033163cbde8df189ba505a3cbcd011a1a342c67e8d051a0e18c425085b90f2d12366888d1d1a2e18c4251879686b7186c246867e860b1a343ec933c86030c0418295f5078e0d6c6f885a89f573554348876d0f3a3eac8024df1abea))) (q (ReplayFast.packedGroup 6 0x11c423681ee82cb1f2453c8a6714d618cc0b24e5f818a03540f5470ba02e1c2c68247958f2a07c2486c90d07a20f5c72f44d389a61a0a470c9970f922f4c4708bca9e2b0cb4aa04f0f86223a0484089309def30fc6548d3f17aa34944e28e938622078c6b5d5951261356e61f8d5b1a9523860f188e09ab735346548bd5118e2cda47ac5b9188a357c47a8bda860b0c146234d559a9e32a44f08bd49a93187c3118f2e9a6b32bcabb8d5e9a5334fc69294371a65343eb9d96151d45341e07a80a498cf136c06296bf1231211e4238fce85c7211c1714c15908e3ed25e7c8471f152b9e4238ae68653211c19441ed908e07b23f4c8470fd12eee423969e8703211c1c04b3d908e4ac248cc84712312cbe4239688932b211ca2a4949908e5bfa490c8472f31245642392ae9203211cb494423908e108a460c847182922fe42394d2900f211ca1347cd908e481206cc84701b100de42380368f3f211c8f343618f920f64a4783608f1b077c73c470b8b7e16e468541258b6616e46ad406b899a517a034ca6914e201ac09287ed00d2228c2578a6f0d22293c3e481df2c2516b60e38189089e396a099c4cd2e7e508c24c4069908e29c4034806b024a54240f982e12dfa158c40c84af0fda1f2409944878b862cda099c7d30f361dac48085d7200904962438d1500d601a409282e11a3216cc68e87ed19421c2c68984ab0265121e0358069024a0b8438584af146e1fb43e487cd090e32c46a28d5d0b663c5420783e3074a3bdc11c8b3e890f12bc3e486910fa61ecc3ee878d14de1e7c31985ad090d1e7e6518f1d0f3d121e3e486910fa61f7499e86330a421954243856309661f04a9a81df19551f360358069024a1c2c25787ed0f92353c6548d3f1a4a230421e8633138a0b8459b8d4b0b6e3c54a2c8655298a103c090856317aa0fac2ff92c904bd1c2e26684292ad622fa2d6c0870ca90b861df82e128da084c30c84a785021a02092ca3700d61fb42538d1519fa16fc68e8ca10962174c3ed81251a2604ce0ef8132824b13340924543a4521582253ca370fda150c2d6870b094d1e7e99e91e9090d129e3e684af0f921ecc3c687d30ed61f743cf933d120255ac25984a7122a5bcca99470b8fda01ac51b85ad095e5424403870a922b1f243e994d70ed61824a24879e8e171f2440c870b0fa5201e42380d7018a035440348198b822062385c76b0e161e7e3cf8d0c8e171dac3ee91e9267a1c2c325877f097a240668380a91a4d20ce342867f0c3618643258497292216a22d6c4af1a9e34146928633166e170c13f4543895e28dc03587ed099a148cab58d8d0a8616b23e6c5bf0b6634222a1c4cd2ad6148c3d485428b5b363426682171a96352459b850504723cfc1d294512ae9150e2a187c90fa61fac3b592d5094e16b411c91e10e172f2c0548bce8b5b34240548d288a871f2459f8b39291e2baa291c4cd2aea3ff4342861b0c9616a4a48973e80d329a453b8a4f00d2148c51b87ed2ed2150c500828903be1c2a2a1c4af0f9220cc59a452380d2228c03544a7993e02a4651448588761854ab8973e83eb10f40fa4069946e01ac3f68a7100d212146af85b91a3a1f2465885231a8a129c3d9878d1e3a16e43e48d1d1a8a129c3d9872b0a862f743258683061e2cfc0ef96f88a871f243f592d505463a048f0817f046e125c37b8d2d08764f7c6ae4523996216e468e87c9099a12bc79287eb0a461cac96a862d0c161a0c1878309044e064cb7c8b3e8a4b13341df8ffd28be126403e861b29221a0a291ccb10b721f243e987eb25aa148c3d48bdc8a471f241518e8123c205fc11b973f0dee10ec6ae85010f711486319843d0546148c28fc5210a3e14943e645238c6610f432a86530fb61da43778523247d121624285430c6634aa2a1c265090a346c3f6806b146e29c403485ad1a86129c3e485430ca923d6657831117ea3eba2d6ccaf0b5a1ea45ed45ad98ce47a43ed87171d0247840bf82372e7e1bdc21d8d5b0a021bba242c48514e215c42dc87c90b5a344c68788f38c66225a2d6c5ad0c6623cc2538d2291e715c42dc84888b5b15c42dc87c92ad112160358a710ae228dc3f685ad1942121447986331a1d23ce32987db0fca1c5c39986eb179a1ea632595748dd73a041888197068116b653887c9095e597a034ca710fda01a468d8cfd1a3a12c4242406994e21f242d695fd00d21ea46858d5f0dd6405c417d4d70c1251223d4c7ed0f9216e43d48d0d1a8a105478a47a98fda57f42424069993e32c41d38069194d16b63e485ad1a16357c63390172a5916b653887ed0b5a16e43f687c91a1a12b43e9876b0f3f02a4696477f854a4852034c4ad06d212a430386092a5e01a238ec9211e1d01ae0358a688dbb13fc36e406b80d628dc5368a4f030229bc78d84b514d51b76151863f271a3a02035ca3700d629b42398a4f2e0225b220bd6d30bf10f9610285a886d7187431082a70d0249142d44361830a3502035c7ed0f9201ac6888c371a2a347459785c1094a08ec1b08d16847712943f592d5030255acaa084b3061e26547c641338f921f4ca9a87dd0966049699e956b1a2d01ae0998417024a368c3f687c900d634cc69d8ca5166634c42e097ad03be1f6c11d953480d71fb43e4843f06d601ac6588b17194e1704bd689250fb612cc1f2406b80d6) (q (ReplayFast.packedGroup 6 0x16dc6828d4b05c234cc0c08d2885d312ac3e495e71a49026610b862701321f244d889c51386261c2e097ad0fb6189c3e48ea3267a0c3caa089c6842f01a4237809900d226fc31989c511c2261c4cf8217094a0ba44e089c9099a514c11c8db4842f26fc319827f133d02660a9847d013212c4252815302ca085c69d8d0d099a3ceca6442178132129403484e50ce60ba410b8cad19522c5c6118ca504723e1cab5945319560e94b25933c842f026417484b1094a01a40b28217060233fc6908429088e5bd4b9f93ff08c10c060eb863323da44cc3ed82850f564bac25883b1186a2cb468484cd047258fca2942e982ca148c17483b0842f075c04c84a500d2059410b8d33187e471c21482e9088e1334b7a8bd52e7e55ac0de864b1cb502662f388f500d2311c2d28d2d167e026429184472e7e13343cb956b17ba192c2d6409980d2311c2d28cb103ae34b459f815302ca34ec22083011aba1e5c3c08bdd1a1a10a41f58099124a12cc3bd43019a5a34ec2208c47196218a40b287c905d217a4180864b1aae1b745ee45ad8b5a1a0a492c64b0d065324197931691eb179c47088f48f031e04a8a48f58c521f243d987db23da4cf461c8d2704761924aba8d2091c323840b245e78f92353c69286332892059459b85c30b6e179a3cbcf0f0c520a8c2728673195a1e5c11c8441061a329438c8f870e221a14187893091c3206417486908bd3148c17481838d02060c33f45e79a0a0ba46a545a582fe06046958d3a8b3312ac53743b1894a12c468043a78c921fa4312416580d21f241d3847108da05946548caf1362329c31485b903b2587cb9d416580d20e9c0b2862908da1f241d88bf51a86159468743b188da1f2453781df09560ec2260c1d72c990ec62dc8629227a585499f41659a9a5da403483a708da34fc0ef81650762388c25584711e650e9e3e48599098232a46578cb11946329c1d385b911e51496096825e898316643e485e70c5213046af8d450b72077c7d3973b1d46192cb0244c184ca166447085e7076213040b286590fc61e442928bf51a86433469a96f30b0a0c3c25985a48a4b19643ed864b00d218a43e485b9208e5cbc2558d311a46111c31985e8898313043e488f52ece3d7c32986550fb61f9429287170e661baa2f4c12d04be0a9431282152a99179e3e48d4f1a9a34fc69285e903be12ac31995e70bce44ca470c47d0b330ec40b2806908de23843258a710c521f242cc8caf1f1a32c22ccc26511c2192c5388599124a272c0eb858f2199249631485b9124a129469b8ef691c329c431488e1195e308c6588bb52cd657bc2dc82a30fb6493c78b830f15d7133434248e194e22384182848d05460c447aa8571139a34b40eb8d6a91c329c42cc88e11f16357a470ca710b3218a42dc88e1094a34dc4cb89c106225bd4575840f2c6534de0eb8f351a6d16664cf859903ae3cd690890cc87630ec417c8f349e671f243f88f330f220c3c78084b32de629ba79ac3b105ee3cd423e44c18c521f246228c470982411a2f4c7c91a9e35346548d3f0cb2077c25587e30fca17a4b544f358762192c03487c908de3cd46548caf196218a47c6d047094a55d46524f3584ca192c53885990aca18a43258925094a34dc77bd575138134dea9f81d72aee55d469d4d2b888e5cfa492c7c92d521ecc4e68d2d0e56075c1a0830f0d0612cc2668d3b088224922ccc6290f923114623899f208e08d461d830f1e690ec603483b108e211b477b8a4f1a5618a43e485991a6e14941888ea314dd34ae2dc8c451a56350c4e58e9317b534de7d587c9132e2f4c0eb96128b331f244cf8c3d09821664b0943b1876234dc1828f5f1a9e32a469f91d317a93d7e31488f5091a0e9c7d383111f1934de1d887c91aaa18a447a8fa72d5213042928d370cb21f6c38b8d5b86223a040cb95769aab30fc6548d3f17aa0c440ef8d549a6f12ac653452589562f4a260c4ab18790ec603483b108de14942b19779060a1b447af8d5b098212341d382a306223d542b889cd167e075c11c832185120c82292c3b100d211bc0b2881b0c522bac2b288e11a6e308c65895ef094a1f6c65287ab099a1494a298cad074a08e48984d3788de23845758faf099a30ec5e882a306223d5414492ed1a6e08dc2d4861f1f5934de18887c925da0cfc11c872b2e5e34da7d7c4fb081e408461d8bd105460c44b198f559abe34ac93189ca97a312945e84c3b894a30ea470c7c90fa65aa43888c47139a34b45ee8f551261206e61f8d4f1952271413d8bd4876301a438583b108e211b477b881b0c5228dc52788e11f570c44799c7c90f661cac43d834091c323845ed4489839e57a419843b19e66099438583b10c523e9cbb3925d09121f6c3f287170e6612c461a8c9f0dd62f2a7d3c7c9196235147aa8ea29f1b3ebc2b88bf49e2f1f2478b4aeb96022c5c59f8aeb04f6261a7c5c9cb04f62f6a799d66700d13c5eb978ca487631f246a7903f1a09059603481651e6607bc1d8864b1e2d3d7e16a83852f793c5e0b3816f04be3edc9b881c10f2a04041f543b180d23c5c7998f5f07621a027afc6492ef229c453c8a6f0aca12ac2444f55988e32c41888bdc9e7f04942d88d4a9e6701a42378f329e7719e478d4f338cf213d478d4f2f8186486a0b2c0691e2e1c2c13281649e371a140e084629e2f) (ReplayFast.packedGroup 6 0x1e7c31247978182589a3c0c4470c491dee29084608e8b05e40b382f08e170a942b1803905e2072c98185f88df3008c46046dd8ca211f22f4c65108e9148609785208a87150c32685630bd2158ca0d449b89c2072424d46918aba156c20697028bd315742ad8513241217da2f3c745146d16b653d857515a5169618b8a368b33073c06c4595821e063a28fc4af087a147a2a1c65104c909862e182608a4304a401b44c5894a3f4a156c2ad2dd50e065e7838088ff198ca86443f821a0bc2167d75f09b50b36649826d9cc641fa12ed58f2cc109063e49587140108ee19296f1096e06043dd87fc80fb019c5ee80691ac632c403e8d45127612e4696407d80ce353c03e823b00d2358c6588c470c522f7448289070f920b4c1208d3b0a863472120c4af09ca18a4192863b05a62f0c903979b0fa64b340e981d503b609ac200876b09661314a649653247d07f625784ab1a25049621f825c80cf01a41d8812503fa090403394570bce1f6c3ec87e50e2e12343999761030232947358d3080cf07f403483b128ae1f6c3ec871704da1234bb0806728ae1f6c38b97610fb212348c581d7030211bc4e0426d88de1692120c06914f507f60348bdf173e2ed44cd81d703be265c2378bd2824b01a41d8807d0b3218d4092925d0fb61f643f287170ed21c34399847f02a616b43fc96250802179c15187d12a320b3cba182cd011606c408481fd04da1654120918b067e39ac0c981971112522468942418c6a49743ed86270f92332c650827f2b0e1484120927313dd179e61191bd187916b66598fb11a8d11fe03e847f024b166431a806907621f242d694570ff258943ed87d90fca12cc20087170e1a1ccc09282a30fa254641679743059a06c40fe826d0b2a179c8c5833f03b6065ca72827f2b0e1be412045e78c4e1f2465084af0a42328a2cad4570fca1ccc3fc962508021f6c3e48d1519525dfc8c5833f0b2a094c0ed87ce824b1f2461f8c3718465dfc8c585bf03a604922d6c62700d21f246248d511a3e12bc2908d2e8b4b308c8fe899e8b3301a41d88bdf17aa2e7c5da8bcd0c5e1fe4257899b096609fc0e981df0b7e2f4ca648bca8acb2ea425b84bf1a450496a648c3480fb01a43e4807d024a358c6a78d5f17ba311c31485b905a634ec2a1c48d0fd62f7465884ab1a8a0e1c0eb846f1399123619291ef25aa12343de44c7826e3d32246c4b306b65d821c3c8af0e2a12cc1adc17f10190c1625b88ae824b099409242d383021294244412580d20ec4092863505a601f432987db0e2e5d840bf830506b62094259880d070e060469c43878c4e16e483381391e2d0d6e38b97611ac232cc792819713c10c1640d846f1aa904960348bd5091a0ec45ed85b917be18bc3e485430caa12c409242d380fa01a461f8c45060a16e46248b9f0f920ec41ec82d3104a12c461d85c7096630d4223945f188504d6ba796d0824b3efc83384c680fb1fb403487c906b601f46b18d1d1a9e357c5ee8c470b7218ec19281250e3e1f44a8c817f046e12bcbcd85cb0b8e355c6ae85110dee16bcb298d0d074a04d459f41258f9220143388f89290212b46ab8d5d1e62343203ec26506b61fb41c385650c5e4bcc3ed87d90e2e47bc2d28125179a346c19295190b72252ca4085d3046e345c68c84b10a2201f467e4125a5e61f6c38b862f0f921c742cc87d12a3205fc11b85ad1a165dfc37b81248b5b4bcc3ed87c91ec9169638b87c91a2a35345ea87d12a325dfc0bf82370e161bdc79f45998f923d945ed456580d21f246a88bdf1ac2347c31a85b92ad10e1e0348c3f186e311462485b9095e247209cc325054618bc1c391e9238e1f6c3ec87e51dde06bc38b870d0e661004a8c82cd25fe03ac09c44c797b22f5c7988bca817f0a2405f44898fd64b543e8435b84ca01a41d88565091201a41d887ed0f92131c3ed87170f660d6c2dc8599188a1c8469c459997b62e7c5e88f2486b71fb468a8d4d06b630fa2b2c7ed0f9234746a78d5f17ba311c69d84af0b7223422a1cbdf17b62f442dc891c898f194c979863517bd122e2b297691a99122625784a51a210ec64258bb51096131c61143018a86505a174c23905d10596a73824a8287077c04cc09d028501a603481650132190c1808489088e0ec4452847105f20a94b9c94650b0204a40a5875489130264034816506021664538847109121a4431487c914de29b4535887b096a5cea244c6432a121a04a4a832f065a319a180c0690132190c1808a710b3211c433f84b309120b84245448982ca0264321859900d20c041d8867f0d020cc4061827d2d1e17f2180c59914e228dc24483008b3301a4236809886030c045364489aad61224aa0448b8c521f24537887b14ea12ac2d995348763135c78081c710190c060c0830086c3136c33f43018c521f245278a1d14d629cc22086dc85d30eac220818122d2122a11dc5c1167d026604c8a78842f103490a4099813232a410b85c1162d085e10b8099194e12ac3e495e71945026604c821705d208ec2e088190d222cd458082e116662cc40c0943684771664034812d0c4e1f243d987db267a0c0412f823b2bce3a8caa18d268477192c03487c9187a350411d88a51a610c060b286270f921ecc3ed933d06023a8c187954120623102180c8fd06c22f4a174c217166e30fc69f82e90b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26364f48e80924712acb54490794a61c745284859824612bc7b5977e8deb36c46b68f391a3117b62db85b1164d16b62db85b51631152e61382391635152642b977e88d721641bcc3931dcd0dd62e184ad06c616b2162c43d0c6a141477983770a960b1423543238ca61f843d285050b8a152403186970bda248c07783750b620de43ec870d2a3e1bd4942832312611ade58e8cd30ba316dcbd643798a0a17441bc854686bf14dca98835e8bcf3154587435f920e5c320aec2a3163232dc11c8c4302b9057e033813915aa194c3ed871702be0d7c1dbc98d2012269a1afc665027209ec0eb823523160c3c58585e7191a2bac61b415f82722b5432987db0fc61b3c3f287331352189cbdb86650f561c5c3cc86cd0b660d7c3d984a50a0e057c4d289a11346111c1db946b0852329c1bb838b26f60aec40e415fa87e075c11a834502be0c6c18c86b7061e23745758b0693531c5c4d48b83201232124d4c6270bba19943d587170f321b342d987b30a0e2c344d4828783ae08d41a2918b02be0c6c18c8287049e44c4a92922a8d6f0a1c127913124560fec35b49e98326471a4dbc9e9136e338a3bdc6230ef5214e11e8852995b03bc70a4cab8c66384a12dc60504b532a6205951c90bf187442f4ca788520faa5fec62717f90b961728e16875318a41d44ca58cc64cfa651c05f250119d625597288c03198ca8043b981ce0ee2113c601044d078613581e08cd70f3c33a46178c52185a12dc66b04b51ad614286b48f8703ac8434009835e0022281c5bf0f850d7e1af85030a5132868c69197071e467a647c61b1a9131ee8d98ef5072646b263cc62305621182444c7bd07920354a31888890bf188c42f973e8f7719243dd4c6791be170446e4c49863a460a622c345067e075c0084c43832e0c323ddc7e90f7531062558da8987f129463c4c3d894a376a5f5c4a50ca9111625784a517d5088e15186ef088a088a61dc4a5160d30e63f2873305125e4a61bc4a518dd28662558af08ef70a9c3bd44e9a3c613a473c46e9aefe331a346c4a5096235f2345c4ab0962361a283ce81032e471a221c969143228fc9238a3c85a3323c2b38c8884e712ac63d42238e1a04dc92d82d103f209cc11186e90d16141c221868c980712946014c35940a0a245294c23895e12c4607c4a51ac92fe625784b11ad92fd62588a8297df080c517469986d21a625f6c6330c6a2fda40dc4af103615c42588d6e97cb075c5e14be38ace1eba364cdbb0d9123ae18f894c8f5f1ebc4754be18cd219945234bdb97b651225efc4af10352f7656a944897b7182431a863117de2f94ab38c0c95ab18c456a41a5834a12dc6e24bd994b6159c52e4bd797d233141888c5a975712bc2588d72966312bc65a4af7895e12ac5f64a7d896212ac54047ff863a1ffa4cec99d15e616cc57b499d8b6e1704607485790ae53fc674492583be2672439c4b31d7115be25784b117c1150e2578a7c83fb12bc2558a92827304e4439856f140207f453384b10a8629d459687c90c4e19c438f8a4f201228da0fec563294a080c09c856f17b22494598863103fa1f245008bab14e92cc60fe87c917ae2cc4a624ad58c6618d45fc49258ac624922b7c56f0272080c56a8a2b141e29140c28a5c97b304e411e4b2399e216dc59141398ac604e410186510be201f25eac31d1ea12f4e22587cc965b2f4c59685b516752f4e2db85c31a11019e328806691cf12c42528d7e90bf133442f488d911a326a42fc8e70d05215642a885f1df20e6c7824bcd896212945f1482f964233a411c8c2e8e172c8467480ab185d04e609c82030aee29845098a2f15ba061452445e78b6e53122d6c457105d150e1018a1c827356bc09c44578c1e115a174c2a305d1061611c882a827319441328139010e061209cc5ad0a763b14101865100ce15d42f381391451080e38582030a86021c2b196e70432086c59bc521108d1c2e2a18b3710e60a3438548ab8cd219945874147865e051a101c20310e617a438585430ac61b44325877f1155261eb3c81308407021c2a1870b0c96158c101941b0436261c0198b3917992f4651a818114ad080e2a180870e1625241018bcd8ca211ea592ccbf140616d45924bcb865a562a5daccc10b862c9a5d5c5b728912e7ea1084b32ec51c2e5cf870b10e52e7e2a185630be129f62588a7c920f1434483429981820a624e3c6190c42187c3aa810d0296034c0e589c690e72e7c3288872973f15dc2b78ad696730bdc15687cc966f1424a8d4b359cbe13ea599d65709f5133e26784fa924b5b9c04389249663354c2db8b3896030ae429c470b8ac6150c298853905721c2a4e4c87b09e225da101c2f70ac614cc1238202938f143c11780388407021c2b18203028a26524e2d62124d926fe10d8246840718841014987810e158c4ca85308e17158c30c941b0e15080e30c82029297158c29c4925869e14c4483c50f0a412416a2d8aa684070bc410182ee91fb12e4b7948f5843614e2101c2032d5907c606280d503e123860a582ee89a7192c19784d291a310f4ab348c186c6170ca6b428d810e158c14645438a8608f2457c0350046087240dc4b11ad10b5e40d8ad282d305a416b46c98d923752444c80d08161ef240dc56715b51f3ea7a85190b5108f65d5823d175629c2109c2130b551ef622388088f77) (ReplayFast.packedGroup 6 0x1342378bf884e70134111831b04ba09cc0778a990c6a04e432987db0ed21c5c523831915510c6e077831b06ea170c54343758c6a04e432987dd0c4e1f4c18d804d01de0b1423786350272194c3ed87690f922a641ba8a8686370b1402680ef08de18d409c86530fb61da45a68b5b16ce582459d42c5844603bc02682c50d1609742578c40858b03bc31a813904e6194c3ed87e50e2e1ccc16283d9063631f45be8311090a478218dc1df238e291a12ed531025a152a111c0ef0c6a013409c862704e6194c3ed87e50e2e1ccc111825d170a0c6c643831123c2174c242c253067d0c6e257846f1b590976077822304e6013412e831b08de0ea62578a9884bb18d409c86530fca1ccc3ed87170b8236345c88b0f08520c44740825d068206045ca81d32dea2dca18dc0ef02720b141ec422384e603bc56686350272194c3f287330fb61c5c18d82230dd612ac63e431b827217045be8b0f03be3b52111c6350272194c3f287330fb61c5c11194fa858b19a4523427381de297a127c6530fb61f743cc83a8824b1da409241858dce3ada077c0ef04e60b142578a05030a28ea077c2730c6a0b1409c86530fb61da438b80ef049e16dc2d888f716d252244c68b1081df03bc1398635058a04e432987e50e661f6c3b487170cca0c6c214825d07b216dc5028485162a0c645b644858b6e18d432987db0e2e27f41888e810a92060421e848516c10c6e09c86650b5a0f6218cc98d291103be1398635058a04e432987db0e2e03bc2838c5e81df18d432987e30f221f6c36b86650caa5ebc2db85ed0d6e077cb79943b238e55dc89984f107e621f418d831901de4b3a35bc5b716c62c2421e85488bdb2c148e98b568a9318d431385488ba3188429b45ad8c6a04e432987db0c4e16dc2da960316862c0c21e85499056165c3774273809a11bc13943078b6a2c0a139c04d025a09cc183835f2a620d4222ac21b108d0c1e1628307058a04e433283d90c6a194c3f287330fb61c5c31389232f6e1bac62743078b6e16d4afd91d3160509ce026812d058a04e418382730b6e2dec8e98b0a84e719941ec82730cca189c0c283111d462dea183c6350ca61f6c33286270b6614041ec946b08c25ec421d86ee858b18d418382c5064604e432987db0bda1b72162c5ad08aa56bc31a81390ca61f6c33282c5163a16dc37442c58c6a04e432987d90ee61f843d2866514a612bc32a81390b6e2c8c1628b1688ab11542d68ccd027218d432987db0cca152222ac5b30b5a199431a81390ca623fc3ed8a530dd2174422a86548ba31da425794888b5b0c1c191c46f00990c1e33286350272189c32987db0fc21f643d2877306460c1c66586b70caa16dc2f68b1b162e0b14ad78b22860f013409683070b5a199409c86548b5b16dc2d688830a970d7c1a8d53d17a61182191c1390c6a0d44665866506450d4631a804d025a199409c83070647215c32a4307a8d6132a13dc6650ba1093e31a86650ca901360268a2d009a25f4026824f009a297a127c13904f6291a111ca111e12291a026c04d12ce013409c830704460c1c026865105fe093c09c86590fb6199431389fb0b6e5edc0af8a1f0852329c1f18a232b5e4dec9148a1d14560ddc40e424f8272267432c87e50e661f6c3d586650c4e27ec0af8a2903ae5edc2808351068a287c12784292c7e0f8a183c04d1435088e32c87e50e661f8434b8a2f13f60a2479e889b067e28acaa18a3282bf248c513404d82be0c1c02681390445013618385b1009a04e431a86530fb6199419186350ca61f6c3ee86270cca27fc46d854b094a0d7c1868a5682bb076458f404d809a057409c897914b61c1c31a86530fca1ccc0eb8e7914191c1e13d8c8882bf057c4b546dd8cca0c8ebbf8a52809b04e431a85b302ba1994026896b06465ebc31a86530fca1ccc3ed87170dd625a2191c6350ca61f9439987db0e2e26ac37583d8809b04e4183804d044718d432987e50e6609ec0eb8e7913f9013631a86530fb61e64ab286cd009a1eaca1f85010fb21994313883f14aa28d419182228a975edc528430782720574530827b1491057609c815d060e057c31a86530fb6189cbdb866504f627f42db977f07b2129451d8a39147e0d7c186c2bf28d50c1e09c86350ca60c1c3ed871712d627fc2db830d10b2294a186ca35054602ac11c830d14ca05fc6958bd0860f18d432983070fb50ede15f8460860f19943138a590ba227fa0afc969030a25920aec6350272057432987db0e2e057c18383b704f6290a183cc2f105e1c2c1518307061a33bc187817f0302336cb9f84cd050f186c341415f82ba04e431a86530fb6189c4db815f238e290a0afc85719c63a54617415d8cca04e42d9815d23d21f9439983d902be0a1c2a18ca7085252b42fe8285252e03d49da8c4527ca02843838684850f152c62f415f8272194417f863511fe1b7403389a3027218d40ae951f23d21f6c38b86650b660f6436e85070fca1ccc3f186cf0f561e642ee806702be429c29d89a1050e2c0a2a5c87b238d05762d986350cca04e432987db0f56248c52c815d120e52b41d291312efe152a383d6f50e0d268e6538429295a4dec914881d071e0e4c771415d8c6a194c3ed86650b66248c52c87170c4e5aa4bdb84a514ae51ac090812f02ba329c21495c70bf905764d9815d1849)) (q (ReplayFast.packedGroup 6 0x2eb66ae8d0d075634ea3cdc2891c224bfcb3085cb17591bd6bbf872a817f02fc6ff8e0d0c521e6a05fc8d9183602fc7008c6f173502fe3cd86290dea322c5c48ced017e20123cdc8d91446306c61b8bd50f661f4c33886370e1e1cac3fe879b0e3e54347c48b9719f2307c64c970f1e1214fca454c838966246a5eac66319e6381460c8bd5171d31f61b490bd04f12e6632987db0caa561c2dc8b98986f310461b8b8891a3080446840ab809a33dc5e38b29015630ca63dcdb716be318c5f89009199d31de33892070e3e0c2c6194c6fac7633ea5a4cbab16922cc2627d47f0b4d311677a91ad073a46da621c9cb002131066768c13063a380235cc6b902ae394261bcdff1ea233b2614c61f0c3635242b0840d1cbe101427d4c05894a30a46708c3f06223012614cc29063a0c947604c29a6262ef2613cffb1dd6056c8684ba1ae5a2e8254cd05b1d060e4c82e49f99ba62a644fc4c0f875220ac1914a99826e3082511ca99172e16e45c449cb9446272c73d4c0b9dea43640ad900097a315945e84be397c631ea5ffd6cf0bf1145ea3f851704252e565ca88d897c72f8c7758399234d2f8e1cf83911dd924a649483b0972b59943ed87990c4e1ebc46f8c67172a3ce42e9891d18b52dfe2e085b916fd2f4eaee960b10112f467ff90d7032642725dcc04d173601347058c9d19f64024610438d89fa0e3259ad3ad2f062c5e59a838a9253237c3d78b171092319c5a3832709fe24a25dbc4f90dc92e865d08325063a30925d0cba1062e2eda5d4cc8b04722e225d2c1f120a12e8e1d88327180e1eba5caccbb1b1612ac4484b5796ae31625c3c357245a58aa5c2c39f074246a2591ce99164643125c1ce09204d2d668a7910f04aa3e6a5abccc317ce2d448048d98969f5a1464e46dd9b6e1b7463149058a2624142ac4aa995522d3c8d3839b235d2aa68d98b57236d21166418ce70622302a28bc5170b4d0c9e4228327064a2e9461446778cc619da0d2c1a515512d065b9918c9033198c3338c04890f2d642df85c116810f1640c84871a090d761e2835c96fb3bd48db839723652dce5be8b831b5d2d665ac85c31ad12c0e02688d916052d1e2578848968b12bc2528da6863712bc18d46f5991637fc6768e012ce637e2296c6290fa658a4296879b2ada1bd2424c84917720c5c18e8ba291a336dc6cc88d11b9d2c0e6458c131bfa0a8c5b94aed8cc619a470e8c5b013a2c5211dc5c1122216fc5818aed168e08ec5a24b8386c60d9c6c84b7d86ca0d9c6b84b73991653a45c44b6dacba5432489c5c112252da60ec81d719c9149e29389b696c7237c5f188d896c327b40ef89b896af0e3c8d64b4f872a0e448d44b49863a15ba59dc5530dad2c8e1c990c6963f31645f38d810e4a330a58ecff713612c5e3d7856911bd0e3631492ba84270e34a3f80d7042516be1c596b30b5d2c3eabe892c961b199c3348c769613199c3348c6e960b199c3348c7495d719a46464acd959a16f42dd85b916912b365668b870b86363a566c5bf0b822d3a0d2c1a51bc612d46e64aa9834a37d254cc5bd0b8237fa493c927209d291e3838ade944739a40ad81591f65269651189a507260e748d74a23a3523bac1cb91a6935326a474648b389de22cc1c98f4f000a288c0ca8fbc947f28fc0ab80051fd609447f14a3f9e864104128904a937b28044de85c314cd288e7e483931f9528861f1947f093d27ae4f5841108322a224f5cac508262a024f4d0e11dfe056483549c78a12271a4eac9a314dd27461b3945a93975c447464135a82e04d483f482f930220bc51849bd94ce29e4b968a7a9367272c4de8415138526ae27c849e935341dc1ce906a934f12c4ac349a59dda0e3c7784907920e27ac20989d08b5f48a42d74811902241fa4d1c4b914f52686ba79718931b35e46cf84bf1b0124fe9718b9a9247277c4f284bf13f1241e208841913a9241630d835c9207549c99a80dd1f2914f629e853f0a82466229ed11f0a7a44a247fc097012a20447f9853091f3204404b48f78c56098204bc5a90b56025c7f948f1824629a2374c6e912c922ee28282a31e591ba65068a110dd2281244dcac1152e241456d4855af0621549044885920623c445d8885104e23e2441d15922ae0e4c76642c7a302415c163912490b32b5432a41318066008c09848578aa2485242ac55106ad15962b28ba90766351a0f2c0e503c9127e42a849e908326045568a31103a04dc839481d955a0ddc56c468b8d1620741d0839b1dbd2076773839d23191b5e40e86d72b4e3b8a41fd3ad292920be09b8aac8fd3368409b8bf08e174e14bae86828e0f2a2c1d58aba8dd71da4aa246e9895e048c1b393371d7d1b7611c8b5e8daf468c42046b7a33244a42a091a48d17467c771839f231114a631587d50f3a0d9c294861129ad17b61bb83a28b5b52b41e692271cbe53222a5d70d2a7a492c02b80a1018a03dc1e683e28a935edc6074485896212945a243a9896212946264375894a0892191c4b1094a32e218dc4a519910c66a8984a5127d0b160c08ddc844f12945584223a9421fa4597415f844e1952026c04d145a088c0af804d095e28820afc32302bd09ce2528bfe82bf04e402682230cde19940af4223809a04e433296a90b6e27ea077cf110581013602680ef044609cc162825d07510b1613982c501de) (q (ReplayFast.packedGroup 6 0x37bc6768c8b1826077c19048b998fe1fc43b78c691fb601a2392cc95145a27d43928de48fd3330c4f689d68e371fa44ec46dd98c62fc46678b5f1b721b7445c40b799da247c38d80b698335b6c6b141478c96051a5eacf4717fa31fc03c8c6317e2333c36e8c60971f489c1e694c901ae3c6a492cc2b19d91c8658680790fa61c843f8479d961a1f54338879d0e3e32e228fcbfd14461f543ce851f19da33cc7478cf88a3f2ff451187d50f3a3244338871f17aa32d44928e051ba2307ca45863d0546147a492ce8f18322e3c6f983110512249265acc130dee2392648cc9119163a3c64c4bd598c62fc437b8bd48e431dac3c18721196a3c846e08e771bb132d66d08da7260a36aa390cc6318d239dc6404617961a38146e88c991b7237fc60f8721087a185a63ecc7d168a2c340348cb511ae0d9c6318bf11e4e369a65cc721197259446764cb9997231f2390cc991d92307c3908de899733a3c65a4cb780d25de45a28bfd161a1f543e986710f3a1dac38f8cb719da33547ed8cce996f31f4a458cb59916304c7938dde963f049c0958fc3132a14da235d197231a11ac65049b3963e2ca2253c4a713652e7e5cf9558995f127c03443c990120f24b0580d528c6125a62ccb732005250e3068c588edb2dcc1008991128610acabe845b0eda1d9c3ce92d516ae3ce463e4c8d9c8614dc0498994936726cc3404bc1899a2f0424b861b2ae932260348b730b0931f66488de11e4e3062615cc8b0622304a2c2d7790b0a3e84850819502de438205bcdfd1bfe37e45d480b691cb33b46fe8c8b182623945c44ba9975237f24adcbd52c12373c4ad8bfa923f247c609495b96d6402463449439b2237f46458c131bbe2e241748dc8923f37f464590091711234e0808efc86bb0d7401b489d8cce19a46154889911250b43de414383de050a413c95b11a6227448f88271285318675687ea98b3199c334860f1612313463e8c5c98834cfc6308ec8983b3d3cbbd800488572c345f88da71b4236cc6d78c6317aa10ac30bc2a30e3e185a5eacbf11b6e2d7c8048c62937307bc5948bc717aa330a0a1c14313712f5666a8bd5013a3cda58fcafb18822e0204ccb1f2b4607bc0eb809885370a6c0c18c1d0c3216a24f6cd8918b22f9c7498d7893232ca45e38cc319aa30cc1918cdf05d233da0a1d5a31322275c0a189ec990f186cb9f4c7f8cd2199464a4c7196522f1c67b8cc319aa337c04e813707563d02636d2890d01317e06183310d011a1e122924501a6035c750868693ef32644fb8c5f19f13186338933f0e6639e4589831115f52dde5948b1313222bec3928b7698bf307c3928de8838f06340e381c90d050a069228281066200d46e14c578b8616f46ce43c18782169a4d9d3bb0cfd241e48389b29897492c02a82f301420f8c06290e281371524318809a8a93189c32a865317f212bc2a487da987310d436b4c37823a3f42617c0a101ea30b25c5d5210852192c5e584d3115a0f8c06c942d03d25bd41e64039af7600e21aecbcf06b90f1645983c4922324445c54c2582de13ea5c6cb8d030617f430c96c90b5110962148425182e16a430c8681271619fa60bd23d248a034c5edc4db0d092e360c184091ead2dfe7f98b7b0c4a00d49124b7b9fe600dc5bad42d0b4d01c6a16807096e3544c61b4b47968e19625aec5b90b822e32222c6050cd22dfc64442c5858a16f42224b558b7217040c08b74968f2d1c18d8b4f187236925a7c4af094a2d525a3c7dd0fa6199c3348b05185630e45834125809a189c5bd881b00d60a1c33789ad12162d1c92e87db0fca1f7438b8733024a2c4460888db15e52c4641583111d020cfc129844583022dc2092c5b90b822d745ba812515f10a1e026881b00d62c44bd98445063647a48e387db0e2e0a1a588cb472891206e566881b17b52bde5668d670f65242e57b85b90b822c42168c2d1168e4974a2487db135a2d3c48591d3182d0b4616886592d521f6c4d68b4f15ed1e36333866916121e34bd48c7097ef2b545bd85078c4e49743ed877d0a0e368c3d989ad169e242c57b91d318024c145fb45078e2e013431385070f6626b45a78af7182e1bde74086f723c12bde58585bd1911141e62f8ccb0a0e2bda5bdc6510cd20b442c28e3e8f1b19a43338b05160e30ac3c68c6c921737b42de8b7a91cf36144738cba8cdb199c3348b05160e31346158c6d05a2105433642d192160b4260ec5f90bee5b2401a84089783518c9ff97652de9239e24288e707522f045e64c1795e616f46084c0d8ca215d403e4bc186224b1240dcb31103615bc32c87db0e2e141c5d0c4af0962312a143c1971d0101ae266806b201a0a1a5bfcc5718fe318416884a8969f16e4ac38b271622471c57c4b478c6218d460686050c6218d4b2f8c16964f077c5bf49ad935a16f42e08cea935b2c9c2dc8b20906f5794b068999106e2f0460e8c1903ae392241bcbb1169e20da4ccc9ad132226644fa89d7054608e42588e2f29d11b4e026891d17422d1c3698c049783075c1a087150e561cb40c087172efe1c44a8c86dd12620e1c6e048d5850a17e2448cbc12a3230bc2df8c24908b211444888d498832c4c4c88e9316d51bde11b817f0ded2e2e6c985c3171527c66c889f11c0233b46208663048532163318ea298df18a4bcf4c379fe61e025eacb691371) (ReplayFast.packedGroup 6 0x39cc92885fc858b2ff410a85872ef20b145fb8a2300f21e7471f851e858b5de42c382c5153a2b845458ad915a2256455642c59ace2b3456a8e3f0ca9009e013946b0205009e145821506360b14223975f077e009a162c2c514c6288c5868924863751ac10a8acd06362b44ad186290f390c6ebbc8ad50cda0c6a1e0c37b01a20b042e483c31036142c1e0946d08890f0e06882c10436086422a825d078651ac0268827108d0f0ea84884686f70344160845506f60a2c45783c30a5a10a4426957518565bd2426c8bb171e52b2296c45501a20b041bd83c3115e0a2c29684cd0a4651a4a23975e8a5b115406882c106f62bcc1e1c215078614b403580268a5b08542378125144632da1e1c215109a11bc1e1804d016e080463f8acd2ef214b21e1cffd099a0a2c2d383c32aea186cb9f93fd03120304a46484d959a5de410a846f161232da1bdc0d1058211542e4846f06f610a442696f526e20faa426c219109a013463f8adf14c62b645568a31142a292c54e85050c7a0a8c804862b2afa4e32426c50b13d90deea19837b1f8613341948523092a0134b5e947f10390dee50c82190a162e34b8c80331cde0dec34280c301a624e495b815109ee05f22e4c0d1058208541688027809a009c57042d18a16401a143c78d14c5034622a828701a20b444af82e1009a3d1c63f946b17fa1724026807918fe2134531495f85a2115414380d128d612a22e4cafb16262ca42e48b8091af341c49785fc8953359c254850795a22ab45258a8b153a10f4334956689532b54283925d0fc61f943c8873311ae2f645288a5b0952294a46bd6f303be12cc73383408a0f2afc5408a932c861c72168c2d108aa0a1c068850704ba2276170881b809a2f8456f8a63142a01e42db884c8a0f03442838ac714c628c450a8a4b1516077c33483110b861c54751834102fe18ac3988a9d0f223c744064507809a1116285971928c20f0c1bd80c3086624e21bdd23d2cde0912168c455050e0344168837b144611121bdc37b2ef22b542c3829728d6141c3348e35149228d414489fc86f72b341bd8445958e2b445318a4b1cae26ba1bdd77915aa194c3ed8627159a51ac6b38af70ba6111451c8a43147629144ac8a3c85a3115414380d105a201341bd825d084d0dee0268ac714c6395c53c89eb06f5109e531895f15c10346240815309ca1334237881b0a46013444e8427085204cca4980d12f063164429858b2382402c8e5906b07fa06e45a940d19ffa034244ec1792de9207656f8a1514962a2c53c881d047202747bd481b88de227440d806b00d21b7602680b70dba0d9c63f8ae115b212bc46b481baef2161c14b846f00fa206c5b98e5722d9206e03e817902f6206cb7a8e0f1c8a5e0c1c98e46913b13342c682b90a66186433f42d185723ca2143c28705a22274081492595762b1c5688aad0c522492081c58b0bf217dcb5f929702064ed45ed4281943200d60c186190b52169c140868508165cc426d803501a6091244ec2d1050e227414382d115e722ec50cc04d05d3285455d84a505d122ee268889d8b165292268c58b05350b46143845505a2134402688cd113a09744738cdf199e2f1c6798cd5186633946588cf70c5622ea492c4b51c9d239e55d8ac7155a12d43c6489d85a20a1c268804d2b7e2854174cabb15be2ab45188a4b05d22a2a268c3c101710b46143845505a20ae405c81792992134429b90e329591e3655d8a9d14623b5c52542d188aa1e34168846f142a2d144c895e5161a213656f8a9d1462292c11c862b18c11e3602682d18a160342143cc09050e2c3451182d12b7e28b453180692ef22b8451184190f1a2494b198b888f1b18a40ef8c4085a30a1c604845508de185c5318b4517fa288c58686710e3e31f2143cc09050e0b16bbc8ad50f1a13a4026831b05aa194c3ed87170b0e0a5c10982c505a21954bd88d5b18050b4633782d089d326b42658654858b2b5432987e50e661f8434b87db0e2e0b1432a97b11ab628642748289109a45ca18dcacd11ce1952143cad508aa3024bbc8587052e11bc1438da5160a0c6c4d68bdc86372c146d286530caa1f6c3f2890b0e2e1ccc18d85c116aa3a0457c431b96223042143c6270ca61f6c143889d063626b43d942878ca61f6c38b82c5050e2d3c32a86670cd22c1a143c2891c6a0a1a162c90b0b720b142de8e8115e52c2656a8c230c1b194c32a87db0cce18343348b090f32317413c8c4c92bf2b1c54e8a151496395c31585bd12bd009e56f8ad9142a292c72b802698130ae48b544559812305c22a48f9851623e2615d3fd190d305ea35847a9813024c04880bd018e07ac17f88ec97e3158c9e181389753315c5a885bb172d28b65868dc71bb211046048df3190237bc31f82a32a7523fe2de85bb1405115622a847c87cb0f0414588af07ca28b421280210b1623fa516c5fd25920faa1e0c2190a165c6451683c1182d21069bc83ea87cb060c5c6861907c9115622a953d08f5115623d845505fe0b045d4828b029a013403e88530b160e244204ba985fe2d7e1a882c088ab115423d4a2d971a27b621285a9127248f222ac2ff058227b422a821d0516014c02b818f08c2186c195807d047e22ca22ac2ff08aa0b024f6c2ff058200840188205012d0e361608625042a0e3248fc5730a510c866ff8b891752)))) (q (q (ReplayFast.packedGroup 6 0xd4605b9433004e134c092828b0312192c16c86d1054a4b7490a80692ad613d44594125812a5c640928027012a0b64b8c87a92b5e1b4405b864b054a4b7423d921506a202f444282b918710b6623e82d9090a11e401342d9804e134c05b84850516062416c864b054a50cc19592dd00d226ac45942d9816e147c16c847a890b147c05b80270c96187c2698f7504320ae430f82a52d3224d411742d9804e192c152844b0b1608645e5822f0b9102de23e80b7004e147ca3280272a820b6461440b788fa147c013852d016e11e6269864b2a6201a42c58e4d144213cc211832d0d0502de013864b0a3e134ca3282a5016e22b460b962b031614b4034858b08f25d541ed85fe88f326ac24f892f116502de23d80270a3e14b456682972ef2161c325861f09a63dd404a82a5088e01a419585a9119a11e49bd800d090a5aa405b4479852e5de42c389ab093e272c49784788c2f152c26d8295019624622e4c2b927e516162c585f88a970304af84125824a11ea28fc46108f511e60068964838f0ddc6de4095812a009c3258c6c812b009c28f8095088e1ea423c4095804e147c04a861f1cc6192c34380210a9611f401385851926192c0e38b35010601a424f859585e622ca2c2c0270c960c042c5454b804e192c0f7936f09f20fac0c14095812a009c325852d040a0ca4343452d8c3e14da28fc64b2ee2562a28dca8b013a2852281c8d11bf9115656f866508a90a1e50a8a9d15c20a1c5314501824e04ac01b44d7a8fe16aa268c04f2d06127a254c1f12441129e1b183771f3d1116104851a88872a0c55f96e1154910ae02b829e884f110c520429b941a280c38e8a04850f18ac7a8428198663a8c64041439bde304c6ef8181013233b203cc4b1094a3602013c29b004e19240a1956b2a82129c755868f20fe2524026828117aa01e4348856317fa01344728f4718fe14a403e4281aad61924253907f009a12cc266828682870a6c140814310350ed62de85b914190b1630f83290a6d0a6e16280272a8255ac0e7833101ae0ed426d829b07cb04b4a35429b85fe5d7414d43b588de009c324956b099a071c16282ff0e160dae5258abb105e060480f4281804e19241408c6d058a55d40e38321852e285456f8a4b1cae2aec11c818121190b16140804c85632afc4798aa48503009c32484a720fd050e0138649059a163ca308103a45212f205bcadf15b22b445708a8b0a02171428180688133077c38a4027804e188c0a1836b016e0ac4013809902860dac05b81030c460a04158cdd72dda1dec40d4281809a0c843148c7f1e8e56fc55d8a2d0fe21e0c5259305155902de1b5804d0286009c30e885f016e0ad411f8f112992298c259878c816f009c154885f031e0dac04c804d1e8e0a5c2c39779016e298c55d8629142a0a042158617168a0a2445c818121210a06013885f01320dac0268a632ef2161c153824b1e2204840969373058a1c920a1c099004e18741da836b1b1a0a0426a881b009a0aa4311975f1cc20ac4096814285030a041dac02710be286401382a710be187434386210b510dae1b58026824b51ac2a54099804e0acc2e8802680d7013404c8990806b2dac04e8d78804f01ac01a8125113a04941da8027024201ac01a83e51e922b1c5458a4b15a249e454e43e5809a0b8425443c38b82170c6ba43b5824a00d40358027076a206c1708444876b0484213804d0a1651b456a8d6706f64974a2487db0cd2183c3b4845914750dee47f8a130b862a2214dc1ef10f620bc8124143936607bc9b981212f1e1fa40a189b903ae02747ad4035806a01ac23a4099809a239a01ac29b00d6009c0968035057e0d7c081403582425e3c01a804d13222ddcaf2809902850a6e035837b004e0484092829b2ef22ff41da8bf714461c821dacbfd1b462b344a188590e410a6e092806b004e04841da812b024e0f0c14d804d2baa0f9214dd3ab05aa2dfc3e6829a87870494035802702420f0c5d483e58e4218ac54e43c385a201321dac12500d611e214dc58d28f10496013806b025a11f2035c3b506f6009c09284cd00d6148c026829b08f63094214807d10a6162c5a0429b88de2cd403e88530b1611aa035c027024a0ed414d807d178201ac36e429b876a5de42c3812506f6009c23787bd28fe11ac03e4125824a009c1e1812d076a048403e858b294a0a6c026876c824b009c1da83c3025a0f9403e85870256049437382f31441049601383c3025a0dec1da807d0b2a04945688a9d06ce16121f2d7790b2a5e3c5668b0919110f0e01382bf08f60ed41e1858b294a0ed4013858b10a60dec090829707ca01345318b7713ee0a248ae43e5804e0f0c16a8389076a162c429807d06f611aa1e1c3b50786134450c43c3804e5e3c097812906f60ed414b85872ef228641e18a192ef2161c03e85a728fe11aa1e1c6190a321a1c7f983c1801a20c21dac02707ca0f0c15f8b1f0782135c2148c25076a4f342fe44d7804e0afc8b543c3804e0f94093812b07820f0c50c4455953a2a2c72b88f714290f9601383e5057e0d7c23d43e5804e0f0450c84cd08f6577409783c3857e32321e0c027057e02e21bdc2bb004d0c6e6f781df19d90b164178a15149608e482140d1894a12bc548402788aa0344160837b0782009c162881b05160f9441988f909ae014c0a8817d1e5e) (q (ReplayFast.packedGroup 6 0x11c5e683a9064641fc11b882a824b37c425e40478d665b5c237944918ce244411d86c90ff100b6023801d0c9e00b405f812502ea007446c8333057631648bd4175803a0ccc03582bb0267175c8bd4125803a193c0168047017259bc20b8023058a0f2205fc12f0f023fcc44440478582011c00e833305fe02fc46c8086817f007401682c128d6011c19982ff016f01ac043c01d0c9e0cac03e858b02f62f8a035c8df18ce21245b1806b0da60da45eb406b91be319c3d7832710922d244614047805a0074199864f008e013446c806b2cde105c0119469058a5d7a035c2971cae21948b24047803a0b04327900f0a1618942d3832b09260ccc17f817917461a6a016c02d003a193c023847b025628647f980be808f00b4097801d0c9e28647f9845f0c4900b6160802d008e00b4b8680b900d5011e00e833305fe193c0bd807d10a6162c1958b9517c500b6160804700e200b450c801d06660bfc0c784d700fa214c2c5892917c6427c37381751f8d01c605c8a18808f0074327804700e2021c01680b7017f18945ba8450816f021c28c96c90b09021eb67858480e30074bbc8acd005a308c05f86b30c19011e05c966f049500b6b3382c0803b01c40138047005a01c4043956b004e2f2c15282f7028e192c30b802d010e01c4ad780b7115e009c5e582a505ee051c14581890c961b44237845127260074095805300ae036410b81e9245e0d4205bc02d010e01c4013864b054a097c1238127016e13543d492151e960e0405e96d32a625ae205bc02d00e2021cad78027054a192c17b8217016e097c0968147179655ac30b8b8b1b1a23341468121024a31645a28503161e1f2c6d741259b1a23342a483752d5102de28884bd0aa602da043c027024a021c099864b0f52229423a4133804e192c038802d024a097c15282f7028e518c099812d08e904ce26a84cd0a4604cc0b794c8824b01c40168087024a060c013864b054a08720c1c0270c960a94456962b05ee2f2ca7182f1115e0a2c237816b08a2162c0348209088a127c2128182824b009c152807105ee192c12f820f05b1021e01380711796021ca718125045e009c32582a505ee0bc40b18752845f0494013864b005a0a94038821d85ee051c5e586170cfd049604382bf004e01c417b82a50c9600b445681471796021ca7182ad0312086c10c83c10e8a049426694c90265049603880270c960a9417b802d1796021ca718745055a051c0c48125259223b2092c64b054a0bdc45681470cfe2fcc2fe4087804e2f2c043966f045d021e013807105ee0a9412f864b05b100b60138071005a011e1f28422805b021c0168017004e01c415f82f70c96562c33f82e702fa13d4254402d805a0afc043402d804e01c417b864b055a021c023802d024a17c44578451043a00749c9421d804e0a94023807105ee192c1568125010e00b42f888af08a2324c5c888cd042a0e9c02b924b01a2115409c821d071a0ac210ec047005a009c152864b0da248542ae4125804e011c016864b0592156a016c087008e009c152832106c200b400e8125293e08721b0c58f008e009c152807105ee192c15680870f9a0d5c86e4321804e01c417b82a5010e011c3258321005a007405e80cb2aaa087412e9215110a485c61c4321804e01c4043953d0c962ce42c74087808e009c038825f048e049c14b832106c208a47318435010e0e0221ac0472b82163a1b0c02700e20bdc12f82a508690c86013807105ee192c28a82a5028e011c12f8479025a0d84093824716fe57045c88e6328c60c821b0c0cb06c1145623c8e63008e570414b858f010e01c4023802704be0a94ae084790b1e1b44114864b0a0248541ac890488f3009c152807105ee011c12f843582c65362023c027008e10d43e2958a886b009c0388047041e097c0968422841f097c096864b041e0b9c340420f85ee0a947db875520365ab2064c20f132a032411742d982c60bc2023c0270c960a9403882f705e2058c01382d9084601c4013825f008e22bc16c82f7054a192c176832d247a051c156818908a24e4c222805300ae135c3a2835088471ea423a4417932a3052023c027054a192c03882f7055a1d142c6825f0436086428e8047132a214441e43c1a7562dea16cd46b05b10d46459806885b30b642c3802700e20bdc152953d0c96051c178846f0cfe4f4426d840702d632ba16cc02700e20bdc152825f2a7a192c1568b390432086c12e80bd01964eac5c384350b1a221490b849e810f021c16c40958c52536a038c095057e01c423d4217882e1f02038c027042e02541528129025e0d441af82bb0fde11f401382a50c9601c4a908037045211e21a8c095025e04a401382171796192c15283511112108cab595410df20cbc1e082290a4248b405e84db052a121627985fc88470254013864b17960f04117845f04190f0601382a50c96025409482bb27e50d46097812916e2060a10bc21708f50c865fe832102722d1a10bc47d004e0a94325809508be189414b812f0252085c2888515293e1eec636821d04ca163c16cc0910781085e04a8129004e134c0a5845f0c960a9415d8754824b00ac0178450816f55ac10b906e812b11f416c80b70a3e04941a8847b115e1b440138f1509a6187c04a864b054a111c2d485ad25ba4854034858f0ab6127c9ad801d0845) (ReplayFast.packedGroup 6 0x544c2238b2e820712b41b18102813f038c04f420f8b7a16ec58c41458cce2de2081c62702061f6c32986052bfd040e3b481028193186431082ed02f60514064420981ae1c4a0bdc61f1cc9059632684df0492059406b8d4882eb189c317950c8287247409e96a8825f12cc935412589620f72089c1df193d040e22b87b28073570401c40bfad7e17f201cc1250ca2007429b80bf0a1e143417b825f048e049c28080c9007102fe328847b2b821944092970d025e04a4292801d0a6e0a9430c89950192031cbdd9572816f194400e8a65142e28cc5268a9f095e18d433483110caa087c129882a81634eac02640ab8b82280a054cc510b862c2a053c749014d011e2f38c55060d00b602380ab005a0804283402d815602a4023802d05520a8400e80b72b4611bc05840b7803a23647a4965d183602c423780b70c52304c6458ced02860c6c1c340b78ce24b34140871f09665a1c1ad830881632364199814d05fe20bc82740ab8ba200b2054c04700fb00745724071a5e61f6c3b4866f090e02ac7eb861107862d0c22d836916c9011e01681250062011c0388563009a18847b7974f0b5101c600e802d0c420494018861d00e201f4043c543123901f654f8ad3151a1a64557406b8ac604d2023c621054e013400e833300d601f42d7804680e3013400e833318ce216c043947f00e1029e50685c3150501c603e80478b16214c5548be310c6460a018c1250062007401682a70c421874026846f00fa011c04386b300e2198c53e84430aea2472043c10310b501c64888d8b04fe2932023c04d0d6608c42d78853008e01c453e891c80e30ccc633807d0b16214c8d9912d0ca61f1c2a287db15962a144c48ac0808f244416b8d8b027a1952018c47b005a0ad417f80ee805b00740168031003e029c02380a90402306c0388127058202c45fe8f490fa619c43b5871f010e2ff446c833318b201f41078f9b016e41fc5ac8b0318f63f6c5b540b7ad9208ec12c8a14810f007446c8333010d02c600e802d003e029c05480470402306c19988d9016200c499085370a16092c00e864f014e0cac40e40b1852e395c5d48e31240e3e14594809d198501c6038810d003a087400e82ff0666043446c904f13f2007c05380bf022600cc01880b92642092ca348bd3133220dc63840a9808e00b400f80a7003a02c4093804d0582049405b851102ea41fca0b82372e9e0824054817b0ade2cc44158ba082eb2b340ba40b7808e00b409280b1024e0b0400e8333016d082601980310b4e16a42048939048902c6023847a8157194c7eb87db07861e645b28279168501c617f82c0808f00b4094849c805b0074016804700e202c410480ab045d08ee62c9160845f23641998c5902e645ea055c01d11b20ccc60d8201264202e414b8e57175238c4338871f1772481c0554209803a0534104821d9e922ff419982ff11b227c48bd904f2eb60da438d4209803a4c8405f40b180e2011c0168543009a007409080b92f1e0134058907f2e9e08dca0b86b32da205ec2b184871fae0f0c14d417b80fa5b442b1817a81632eac48886b30c4e49743ed87690f6619a4307845918c901c6023978f005a0074096814d00e208740588ae514963d2460d833305fe23647c7904f1c6e5d6c04e84b115f612343f540bf86660bfc14b8208816302fc058802d008e01c410e8447025a0534bc7853b003a0ccc17f804d021609b4917939f00fa11f436b918f2aa613e42fa880b1106564499380451f1d02fe058802d008e01c405f821d0c5a111c096801d05fe01340858563245e4e7c03e847d0dae194c27987db101a1c5c5328a331e8a2932058c02d008e01c410e87bd009a09b4058421d825a0074990833305fe0a5c09282099cae23648aa412581720132038c02d008e04b40a6818f00e204920f4c4a515790496096801d05fe0dac02686b305fe5e3c092907f021608dc2b186b32dae194c3ed87e50e2e1ccc0f48655181e2f320f4c33318ce244444890931f1e06541a0412586665b5c56682650b1e19546029182808f00b400e82c1008e0494ae081e90411083e62c910e84132ff41008c1b1e921fac96a87d30ed61ecc395820911b20ccc03e8c59221e083cb2e92cd16da12cc20088d71f360874055895b16ad08762ee853b0b22144483f82372e9e0c04895861b04ea125c2ea817f03121c9c63b81a71cd9083e6108c9d19f63c245cd420991b2306c14341e9809a02a40ba907f0216235c11b856300fa150c0bdc6b30666247432987db0e2e59f4aaf88df15da19520bac5430d66099432a891d027b19a452640a9809a14441998c67122241fcba783010c3602a2085c5110bf2208437840a9809a2b3483f8237282e1774243866f0b220bfc0a9853b00fa04d491485630cb21fe4b12816d02f61f6c3f284b308021c1454c87170ed21ccc24b81b9021622440bf8341067e0c2c13580eb0baa1ed439392ab0d7e04f446280a911790496023801d066600b4b6b818f1846570409288d91e9205d446c833311ae31647fd8f9b0332426a092c02d0582011cae08c23031e0074359804d024a09b4b6b941709ba15742b18654830715c45714125809a0bfc566941711ae13740bc817b0789011e016946b008e118430d812505d105d614b8e571c62481c66f8cfb19aa59c4661404785820bfc00e804d2e1a))) (q (ReplayFast.packedGroup 6 0xab20bdc61902f50c8e60e84ef071e176484485d91ea63f02190ca5d14a617b452a431bad5a496218cc4af1ed1083e1078bb486174a5cb5f84e2838f27cc4f289d7038e27d2184d3ad28fe0e241aa84948497170c12543078c6e521a097c5bd0c561fc43bc812e85df12e4177430193a614c2177c4eb290a40aa174c5cb08710b668f285bd0b6228420a2c64d02890b5e2558ac6814f11b4a8980cb018e191c05384db29290b4eb808a48858b191cb1b8163010f0a940438fb6856b294c1b38a4e85630a9412482ad85820a2c153d3f30f8a538c17780d302950a8614582c084bf25fc4b486691e2504f6331813c84b70a94323847702930524094845f041a4fca124c69302930524b56843f27e5052617782ed02924e9a113c5b90b82284a0b4c64702d20baa08ed7550bf90016002811d04b23f720cbc367032d07a618b81e8843f187c311969884270d943e541e98f7e38420d2c5690a5106762dc891e832f0ddc31e964f249904bea4a843d025d060e60c8e0682eb12944ba4145a9b204349f940a98dce2102053c2a50056031cbdd88e0810f1f14178405d81ae3f62018cc831049009e01886510a3a01342c88027034a01742b8856703062fbc530886d10de021c55c84a502ea170412440878ca21474798977880bb065c328802700ba069431496d7010e029c31a86530fb61c5c05485b903d21eca054cc9b111a3a02053c05d0ca2009c51940878ca2009c532405d832e18bc026805d0a22194401381a50a3a029c043890b123a301461d88252cf612949628c74814f065c97987db0c5e069405380a9028a300c96289fa832f013402e851128da00c202ec651004e01740d295f70ca61f6c38b804d0062299451981972dae2e646ad8c3e832f194c3ed87170dee29320a2c651004e069418b82a6815318a45de8bc5173a16e46bb40a7834a029a02ec05d0cc6194401381a52bee194c3ed80310a3a06742748197063a278415a8b27015205120cbc1a5032e029a0cec6632bee01341df946d0c3e517cba084b30392209412d8897108901760d2851d00ce089c3318651004e57dc32987e50e661f648f785870062013419982d50426017418e96611d12440462489e123660ff40d780eb058a44b41698b5d10ce50241ec9113033a0af4800405d844e087c3288027034a57dc32987e50e661f8434b80a70cde300c3cd805d15e9089e10f86630ca2009c0d295f70a3a161c4d68a1b052e194c3ec91ef009a0ccc32a8c050542458c252961b19b9087e018804d28da187ca2f84f3248106960d2851d1819069615885dd0ca2009c0268031034a41fc11b821f055a08dc02685110a761944013825f044e30f432987db0e2e0b5c8f08b152dae561a16bc8192b0e2bf212fc04d0b22198c97987db0fb21f8c3f291ef0f221ccc12f9661010e0c74744910104d60d0420081af0baa03ac39382b510fa21fc35f42b58156561a12fc663032e561c12f42ad8996194401382ad19c22cac1138667128d0ab626592f3123a1f6c3f185c10e2e1e4412f951915fd087e2888429127217f49288b33052906961588651004e57dc32987db056a06943288027187a5b5cac38a16834b0ac415a82ad0ca2009cafb8653043e1f9439987d923de14742c5804d00620c7474491012cc20a1416a96a1058a0694328802706660b4e8d9854522590b163e78230855b194401395f70ca61f8c3c882ad04be2bf210fc651004e087c4ff42b58a3a19442c594a500610ac60268031077e4904aae82f3003e169c30f975e843f1704532821f14b10ab632880270b8228cc10f8a26854f5b5c5d78bb3174e16e43178bea85432cac57f8e8705371444043427399063a2212fcaf115d22bbc25b96f284b7319cb5a87fa844f18d4519421f895624720cbc4ab04e502ae2558226815312942558b6e814f4bcc3ed86632b0e24742dc8af8810f4bcc3ed871721f65462038c4472f5500c628e829b05420a6c016821504b60134328801d014e00c45f483d9175612949748d831b2a566c4084031805a247415f8087094a51ac53f402d805a00e40558a82805b00e40558bf50062080c01c80ab0ca20074016891d1b9618cc0cb865480631944055803900e22f7c18c803080e300e432880ab003a065c01c80ab005a2fb4a24402d805a194400e85c3015600e459089110c5e02ac101803916ca02a445b821f0a4a097c0908070849f1f9439988d5067d00b6328801d066600e405588df005a2254b6997c4832f198c57540ab8ca200741278a8d0156065c292824f0406294451c8ecf03ae25ba055c24f032e02ac328801d0406021c6b98bab18b619a45df8d7a815702ac127c4b1032e16fc101824f06ca1f2481f41978536065c150c57514cd065e14d82a1143e18d452886530fca1ccc3ed87170ca2009c546891d2aae065c3e88a38854300e4053429b8b7e0a6c2ba84b10ca2009c50e8a7b0cc6531214dc4b10b7e194448e8027146604f41ec41758c4e198c5e1831d240e07540ed81750fee09ac2009522849f189c12786070c0a543a02ed2f30fc21a5c3d284ff00ba57841c78ee4851b13fcae942878c3e32a2140c473003909fe33482d284f3017c344424b895a39f2066c0930199060e0c18ad2849328342b88a1284773abc1c99108828b189c48e81450f6508be0108230843f245c489890e843b) (q (ReplayFast.packedGroup 6 0x190438b87690ba61bbca8c960909fa0a72158c62b06220a8c21e86411d124b3475d86010ffa25d427e87170ed25464b04829d8b2e07364b7946d12f9020623682c301020c3c18880951e0228f44398a3a810311b4161865f039a1d0c04084c1151d02060eb81231f8a4e7c04041cd85860ccc0eb90c281030b0c0eb9025026e28f454796f706222a8437288a3066501ae035829d010215f40e68a730a1616a4a7a82b121550e8639983a08103020453c806b0ac601a453d92f30fca1ccc52783a1ad4e28da158d0cf28c251fc2a290c6839b29d404081cd02d229cc2e790ce839b29d4035857d14ee073453d85c7219d0736040801c82d3007453d406b810229e48668203027201ac0408a7902d229ca040c1cd14de12ac04095a914f629ac25c8639290e169452741cd810211cc236973712da29a41d081cc81030ec4040847308da196c4b68a6902463f141d082b10b020a72040ca6f010229aa1d8c583053b293c14e8a76874328744b6874b14d50a7614b8a01051242da0e6c1231f8905a62b182030272214ca208e390a16313c8558541218d0206272865b219e0e841d88081039a13840698168839b433c034853514e60e2cb9390c72e321514a7a90aa82d329dc27284e10f2e1bcc14e90c88103160c2c0806914e60e2c2708081218e034c0e6854502d208cc85543b18cb60e8486780d7018a101c206840b2192431c14e8a770b0616040348a7314f615142e790ab14ea53d42d5429d8bba0a744a243a1a19619fc4d1439b87de0f4495e432b871e1bea157c7350dc10056360873d08ca0ff400a8e848533010403a979d01ca42c213ed4a904fa0a62116cc45170a3bc41cd8eea812b4c9cb46400d85720bfc04a822d2ea20032116c2ff0cbe08b404a400d86560bfc32f82bb012a0abc0064099895644f2006c46d0c8a51ac23080990c3e58742ad974f23d648a490a8fb901ae031406a840d2d7e0f8c2fb83db08c60294006841686570bfc32f8095065608b604280cf0106030c010822d0ab90cae157832a85a72ae453082d315350cae17f80950cbe14e419584770c8a0ec41b583a1029e587406995890abd0e8623b864507620dac24f84f30a7219fc1d0436ba42a3ee41b543a186662f8c1d080108763397c27c9215093d0cae1d8896d091601a43f68a69095e0caa1d8c96d057601a41d8833308ee114427c84290871114617f865f0bed10e62eb8c26884f281c52a82891555105e00889db120e46d21eed3b9245224f21edd2590d1e52521d0c33317c6237c424932706ce29944f481d702ab436c1cc8e9c812b0ae404a409983de01a41d883a10aca0ccc26c80992d7641847ff815521ad0e8603483b106661142181c3a1072a3bb2006c1f3001a39441d08a3e83e7282c50389fb13fe3a4c4fe409587b610e404a939f26f6021406780c101fa03e4a35818d0645025615d84932f06103c17f865d0cbe116c0f783db08720c0c1ee946b18f21184225814d08aa07cc43d80ab170602544b4896712d60c4420b4095919a102422b8fa509e21e3c3bb84270622267404a8a2889270bfc32f85f70605116e1ed846d05fd0f6e181845b05fe197c1ed445b88b611da246d2972952496222dc43905fe0c0c1ee865f0cba02fc22d8429093d116e22d840f09e619fc1998be316921ebc424832711be0ddc1b385690745116e24f93ad162d11460f784d917a110e61ee806905760ccc1d882ff0cbe10e43f68a7114d225b450e8a4f14f628042e084af17c90f6e1ed88630bfd10e6034846d28d607bc26c85652356435c8dc852722210cae50e8a4f17ca29ea18aca77149e29cc7bb8a7a86070f7415d830310c64dec04280cf0106030c06080f9003e0cc40c4832300d21142181c3dd08b60c5415d82ff0cba10e419984770b120c0c157832b093e2f8c24684f91092237cb5d83670aa91236199849f17c613e4621443988ee162441f8743047e127c20784f31e020c3c18189cb08710c564b688f10629121e2578970856b0ad452d43198c5218ac54a43158f92122c534831914d50c0e181831515ad116e15c82ff08da07bc32e83dd057651ac22d848710c64dec04280cf0106030400f818906460ccc0f78450890f0bfc23683dd0cba0aeca35845b0b120abc22ac45506665b5c1958be3093e319c00888df108a301420786292485115619984d903de15941d88455222246ac29391b888b71624034883f08b6127c042847981860304198925888b71bcc639867e88af289c09b8aa288ab437c8548ea529e643ca228c3b10d35111691a905088870304a01443f81864ef221cc96512d658cc4bf4435ae4e109204cc9c1013206044cf442594ee293c7f28a00884726ec92c441790f625dc7d2896a8813286c09b8a5487cb13cca4a43dd85fe197c5804099932e270c4d88099133d0f667c98e5907263e421e4c05f00ca3b821e2c40107fe46521e1cff52b7a39c21e0d3ad0cfd08ee11d9106843f186c10f43a9a23e0ff489243a784061f1a1c6c5890cc10e1e32683818afe19821baca0d05122b3a1b5c40d09f50da616c87d286c325fc4b2828912d50d6e54e8a6315ca292c56c8a1529d62b7a1a8ccd119ea335c65995ad094e331205fd783017e0e2a156ca7915162a745568a15087a2302036c06d0861096e238846d04b60a945af4149854a191c1588149054a) (ReplayFast.packedGroup 6 0x67c2de8f6880ef000400480f101e6002c88e802981ea445c0788eb70ae2448c88f807f01b6010403a86a90d461d9401485e5225100a62b8912301e642ac07a911707e2019403f80db1132108489084e5030e422c04581a9003644a2005d0ab0aba3ada004c00100fe15c489180c5223a0024893800b1ee203c407a8eb7222e50642f586a703fe1e9c890947f0a7615e42bd8203004d002e06280010012449c88e807f0ae2448c06d83d70016445c07f80fb1d6e00a489483f509d100a685587610d4616ec29a400b800215c489180c50012449c03f82850bd600a2004c857275900062b89123018a0304061912507e6000427390ab01f2201c07f8eb71ee2445c004911f001601dc1c58c8f245d01de03f85712246036c89386030bd652da005c0010182030c06285712246449427390ab100e002c7b840098182030c06285712246449427390ab100e3dc407c8eb7007603fc88b807f00121054894826b013a2532004c0c1018603142b8912309ce42ac4038f71011203e475b805f01fe445c1f9807f0012096412890f7222a0934894859104d617940f08ec309764e243b140098182030c06285712246139c85588071ee203e475b800380fe1f7c2e486ae80034494000911f000600247b8402580de074c03f80c1056100268948025222e03ec75b80ff2156019403f85712246030400480771d661d84158c6a30a8101de2b8912307e601fc06d85cd05624472004d0ab011215c4891807f0182002434f8554804b0224032857122460fcc03f80db04d632b43ae8793004a21a40dc911b0a92422a001c001223e449407a91170ae2448c03f806101e642ac0788eb700ca15c489183f300fe036c3ae85ab0005000600085ad224a000403b8eb701f616a203bc5d3222e03fc85580770a69174e03f809f0ec21726351860280ef15c489183f300fe036c2dd86a90eca01da2ddc06f00fe030463581530b5f4e9c3a845ad9ee216ae07a85a9a22e0f4e1359128800315c4891912500fe00047b880f101ea03cc88b80611d6e017c855857122460fcc03f80db0eba000e001886902a61d44b62908a8007017c3b0875d0d4600240018074813f01fc2b8912300c332b489440018ae2448c89283f300fe036c0448001207201840dc87930eba01de20d800b87ae4472000c0890ae2448c89283f301b6000485580f91d6e017c0058869004a422c4b1911a801700ec03f80db0d3e01da000c0890ae2448c89283f300fe030c2d487350012017c000800b1d6e03ec88b922922420f4c04f83af04b209442c890f7049a44522d4c07f0ae2448c06d875d08360f4c2d3d229224101fe894857122460fd42d380db018a0304914911d22420e141ce808f07a200cc0118eb700fe03ec07895932156445c7b890390b2e09ac03081ab2585169e2b89123223e0e3c88e45a5a1163de481c459982d640e22cbc6b1033643dc7ea817125b9164e0ca8ff12115161e28e80688ae3040485580f70adf3dc40cd8fd50abf03040ca9463211515760a9875102b64f847ea45559d6e42ac2a0cc6b02a61d440ad85408a93258c81c4541a74e3f520fcc0891d6e017c3c987030076445c87b81f9194514d60cd8fd48a5b42ac75b875102b64d8c7ea45278c8652549dd86808a47431c0d590528a3318fc18e85cb11f50e3617c838c85c7191423d411f9cbe19e4171935f023d1456a3e82151295141e331959687bb190c33f8681039e0ff4a5a95a90b12144449e83dd0d764854108924488af158c313857d08ae2cb497a45039b4e36041b18d3a89e312e49388dea89d7101c2cc40058d72001461b429d853a45fa274c5e108391386886915f04b23e6226fc1390f8d1376322838089af5c5437644d5a42e091c04244cb8666446a260c2b9007112de17c83fc87070c941c144a98c8a52cc2c0848a894f16c409c9618893b14d403444938e6e4052245c2dd001a19821bac37514b5118e7f7834488b716d4a1044578ca64bcc3188d5888ab0ca45dd4451abae4c1a21cc0e500f5105e5318a4b062e2b92167c537059b4de490c85fc851f160c00e42179aae358c2e78d5c83f303ac12c81d7051d01160fc80452f4d03be00e821701de0b3cad482cd05fa259c4be896b12d225fc4638964859f007432f801d07b603bc16086230c420aa420b925920de5254362840d24520b3a20bc01d0502259c040896a81df0074077975100d2054c321800d05821d0c23b82a9047e217c0c7892b26f65d54067832281df054c00680ee842f160410b43fd85fa00321d8c2f928c90e4610194fc868704e4317865482ab05541c8839f1d3d0cc6914978307c50ac61eb921304ad073606180c106610206161865b0cbe11b404081d31d3613e411f93771cbe0ccc04a81cd124e3b748bf904f026204dc1c28a6b053b0e5c8be41cd858602544b6897312d225c42438983053a1cac1a1828512ca5be42fe897e810311b432d808112da25cc4b48971090e19a40e68965056225fc2c0858312f6065c4bc42b1833a04bc4bc857f12f507363158969054619a421e864112da260c158829d096612fc3fe897522020ec411b95190e321c7c3b587b90ce2582427e859303990ec6315896906220a8c33483b102fe3a0438c871f0f7219c427e85930b5225f21d8c62b12d2125c30f85a912fa53a44b2429d856212fc4ba862b087a))))) (q (q (q (ReplayFast.packedGroup 6 0x71407990aa81e34ce403a40dbaefa447a066c00b00e63f5205ec00b0a690166232805900f711942cc4061a23a1394891800100c201ec9fb8eb680c344742729123000642ac04f80611d6d027e0058fd50133066c3738f7080f7000c030c5a7002b5e74995839a80174474000800b27823adc03d8f710006018489184f909e642ac892801522420fe41a583d5032a422c04c874f0d463ac204cc10f22420eb4240818e802313cc00192092f060d54b6e956b002100569148014802300442654061802a00049e08eb700c20fbc2d3401580024f0475b911f002a448c1f880612239005688e800b09f242ac2799125035e00049e08eb701ca0ea488f806509ca000c1c9804100ea1a7c35286a3002a1b8c81c81e5021a058c9b9814b2752207c269911b0e820c7c4e7406180161394001806080f7000493f407781da000c3b086a300f50186bce86a90eca4af400083cf00ed002e0058061215605bc23b406180024f0475b80db223a033404f839f0132554c05e912700c2448a066d11d00020f3c19c8f7107ae03c4891409f80062c740b1903901b629ac00093c11d6e039488e80cd013e044c68140cd8006190c034851d070256841e08349223d027e88e80cd0692027a066c00b08ee04ac001800127823adc88e804101ca01d435087390d3e1cd40fe812106de10f422c87670ee603ec88f92292242042484580cd023615941fc8e3a8237447c8929713275a123c316922f0d21042639a86c1253a0ef4320971281f7002c23b800300024f0475b911d0082039403a869f0e6a036c00a91250626120469e92ad2242061c1dd908b0a02022c08481f704f103c600083cf07aa588421f8b3d2241036e0058474817b447400080992aa6483c891407f8b9a44a2005c00b224602f41e7807e817b002c891911d0132114c00180db02e202f206dc00b2246447404c84530006000499780bd9d6e0104bce86a10e723dcc1b7809fa23e0d2c2d3409980020e749e08eb680ff4474000807787ae0ce47b8400b8002002c03b939b2d1e447c89294530522554c535856508ca525481c816308f901de0058001080610ca005c3cf08a604b40f7911d05223adc00090ab00160e7caa99127080a10dc23e80618b025e0a005c0e50082000c03a86a10e723dcc1b7911f068e4822001c0032156054c00593692245002e00190ab02a600040f5800b02a64dec00190ab037e40e40058eb702ae4b947ea400b8016447202cd6c52071002e0a9800100160e740428eb68017002c0a9800327ba42aa005c00b222e3dc402c83d70ec2365c89440598b923ada014c0af2071000e0018eb70017054c004c0010109000e0e9815300de056c3a88fd5021a000c004814d029605144c9400980de074c005912502b63f543a883a90012072c88d80d3035e03940378001057e49fc14a8f71222e09a40fc400982b63f540a981d300de16ba001c06f03a6056c7ea875102a60a949b940018182000400480291ee203c402c80291ee203c475b80f5222e000c8928009215615c4891807f01b601dc030911480ef017c0d783f31efe1a8c21c40618002030c03b405982a60a94296402980523f54004855f215500a6004819b2155002600080c50182030c40380ff1ee2445c02c80090d5e030406180c5100e3dc42b8912327f64472004c0291faa030406180c5100e3dc407c8eb7000201fc3518c6b02ae002481c40298052000c892833b211606d406080c3018a201c7b8808901f23adc01d80ff222e15c48918003224a0fcc03f83d3120500a600180010c46125c22180008013045c0574003a23a01fc2b8800301f6026475b82990d521d9489180091ee203d488b80290a961394030402980123dc400190ab013e422c0c98fd500aa000488e80fb013200a403f85711d6e0a6434f8735224602f424086e122420d4c480409fa23a01fc2b8800301f6026475b82990d3e1cd400091230182046c19a8e97013d002688e807f0ae2000c07d80991d6e0a6434f87352156000489180c1032a0024845912102360cd424086e081f7000c07d90aa822305c49cf40fb81e215ba004c19b001103ce0c9908a8133000c00086210c3a03040a98f750ea1000e001911c80b3096412890f7222a081c1224003817a031406188bf222e03044038f7101f23adc000861d0c4601fc2b8912301b60f5c04c908b000622840cc82591faa43dc088805915ce4e4c1a3851d2b41000e06080c3018a201c7b880f91d6e02f445f91170002188430e81531eea40e40ab8fd50006096415b90f6800715c489183d70005026606080c3018a201c7b8857122460f5c05e88bf222e03e475b80990fbe1aac39a84f50a96061c04fc481013d0266000861d0c46030c04c409f8dc2448204cc2512ee6445203bc2110489000603b8f71000244742b8912307ae03e485580fb222e01fc8948d970ebe1ab42cb40258b0e0dc2004c5931fa9000603b8f710012447c0008eb7004a027c88e90ab0ae2448c1f884b300fe036c716834901324d9c635409980761a8435487390eca0dc420e80990835027e03b8eb71ee201fc2e4800100ee15c489180bd018a030c004911f004a42ac45f911700fe1d8404f84150bfa29da012cf711d6e15c4891807f01b638b40e9802500161abc3b0911d18d61a8439c869f0e7a00ec1f883d727f616740cd841d1ee6) (q (ReplayFast.packedGroup 6 0x2e4102835d179e0ae422a84970c9e045417540ad9cde14da051cf0707f23c0a04fc5f901335c6428594cf0a6d01fe18b862f0272137c3298ecf104a1f6c12781d309661da42be94c9165a01fc04c85b7150d02665a685cf169501fe2da85c303ae263c2378b5b2c122d9a03bcad9155a0ddc53c407588520fac02b8c2e80df077c58d406581ea17f202cc51121f5013e5be8303235e0e64778404b81be038485f4031862e00c2024ce2b2c25006600c802505765c3201ecb3f1a1a27347b08cb0805700ac1bb89cd03ae32c2015c9df03ae3352012d465138e14da00cc01905f2029c1c3825a80330afc10c821b10ee211a00ac317074d004628285cf0021004e490801c802316dc11c82a30705002e86680099ff2066c7cb400380325c9435b4001801242ac00080152246002c001912503864d92005c01522460044012838506aa0e2c88e80191d6e0024855800b00020e7c89384f9086e11840374003802200941c2802300323adc00490ab0006004c635936f1ee1004e009912107f200ac0088025070a00cc88e834b001242ac34f8735075a0ef424096df211500ae0088025070a008c88e8013224200041e783d501463dc200ac013224244741a5800b1faa006475b803d000603a41ce979d002a0f44ad0869f0d42139428e873500ee01a437083b32249009688e80191d6e00440099121000610142069123224a0e74bce801514d61a7c25a82ae8033002406e90aa8023002485580110016000405781670056046408b811e8023447c00490ab000240e4012801108ca3b1c89240118022004c890911f00321b0c3a68d3d0902012489284832116002485581bd0319012600490ab03860004ac640198026448488f903900220d341fb802500163f540838065011e000c000813f13de5e8c161908b22364adc87b804900960ebc3a7801903f6524488a404b80265244aa8402580163f5475b803d002240e408380132242447c1a683f7001242ac001911d2aa6044c89281c309ea012c891922327da120469e874f0e760092025c01322420fdc001979d01d21a7c35489570e6a1d9445388990b8a44a2008c00b1faa40e408380132242447c1fb80092156000c00083cf0022448c88e83d51ee2013caa98113224a13dcb474011802644841e8911c8013447400480bd1ee2016489184e7002644840018015030900260058fd501e6002c7ea819b1ee200440058fd503363dc403f9039104600240058fd5223a012c009912100b20fe40d784b3011e000c75b805f0e821a8c0c88075092a554c226920880ff00240058fd50026448402c83f9035e023c00181072552119488f920900660d54363406f8b0211d2008c0e503090026000809900223adc06d800900b10046037911d002600441cf9553224e10141c585512252505c90a827704e2446c3f99114802301bc131800b223a01640e9800100fe447c2029209005e036407d817d002254f423b407f800602b4009912107f20dcc4ab91290a7a1734893807f14ed0266056800b1faa447402580132242000c04c9039013e3adc066911f2aa603c2066c26300021014904802f2796446c13b9128813f026481c83d31ec6445a04cc00b1faa5c2404c809f1d6d026691886a5019901fe2fa85a880c33aa43e1870280b30184892805900163f5404c955280c3449403080df01ca06147b8406180fe101c009912100b2447c1fb834d223a042403086a100163f540258065011e000c00080751d6e0434986826301da024406c81c901e503b6000807f080e004c08483e9086501fe009912100b2447c1fb834d223a0424030875f0d4204141be806503a6023c0019123053203b444c8eb700fe4c34086c1a903561692084d11d002644840058fd5000613942799123002a026475b41058026448402c911f069a0fdc39f92bf0ec2018427284f3224603b41e8841a80c31ce43a6800b1faa012c0099121000201dc891840708660f3c03083ac80ef1ce43a683d10dc201861b884810a3a01a426c405983a60004005805900c210341c2835500464eb4000800b00b2448c88e801300ee01ec26e8069242e0e7475b407b8936136203bc077081a0e140118001001611d4a3584db0146072447640778002002c02c801307c5016620684f3086e0e149d68f6d08ea00a62c09536802700a47b88013017a42aa014c14b002642ac0058fd501e6042408683e1224644741c783f1002642ac07683cf00163f5489284e70836064c3b0807721164afc75b80590b39002603d80088027004c7b8802908060f843db4029a246052c001911d01ba3adcbce86a90eca1a7c39e86a301d2017c0098f710002095c0149039015e059c08781bf029e007c845808b020a06d40d991252236102c0f6832d1d6904161f8911d0e8244a42e6826b0656445c1e7829e80530fc40148003223a037475b979d0d3e1b0435180e900be0004742912509ea061c0f6908b04c6022c0d887408053002c7ea8105020e00a206ec00127ed004e0058fd50026066484540138112002c7ea8003021e40e40838013224a06e408d891504c648a488f83a908ca4aa406e80e11d6e445c0bb93f48237043c81c8013224a002c7ea8107223a000c891811b029748a488f411b871e0fc4089ce8508ca1b2c3a393b6821f0454057410d80020292084c4911e4503ee0058fd5037e) (ReplayFast.packedGroup 6 0x5edc2db8b4280bf004c02980410cca002c2be856300ca19542da8d9518a601fc65e40538016160c029801b00ca59542be8ad9002657b402f80611bca35746db83630c56176c005858300260194af24061953a5954030836314f101862da85cf0a0a291c55d845b2c5e01843d881990eb501861d596e32976116a02fc00b0b06019454540538016160c5728041851e002a01dc00b00ea026401d80410bea13ea020c00b0afa5e0c2fe403b80ea0194009803b07da0f2c020403f807e328a01dc075013213ec00585830076019400995170bea014c523916e80a7004ca8b803b0016160c03a806500a6291c8e7405380e6017c04c8053001617d403080132a2e103c00d80650b0600ecb2a857d15b2158c27280a3148e47441358a9d10ea29e456f8a8b06c60e8c05d85cf27b101ce029800b0026545c207803b0036160c2b180651e062eb43838d991bca36dc1b1978680c3018474f80eb1da500ee0058075013201cc03b80ed0bea010401d806181ce039485d404180820fe420091d08083473c1fd91d88077019401c807701da02b400585f500e6017c03081530afa01d404c84e5007601e4873913922e21f148d881ad067a1f0c36f81e48077019401c807701da02b403984e5013201d40308153001617d401d80410026024405190e7035a06ac8ca91b120e20b6c02640ad8112023cb418fa28123054c1dc809104ea45d2051c099035e06d40dd81b9210a434c81481152d6d02460a983b922b205cc0b6804d1fd2412416188b080f3139404c806500ea01840a98039001601cc03b80ed0bea00ec029857d00f253d471c8e032d060bdc0564079808244d485791192276023c0d7826b194500ee02f91bb237e459c86d91c3011e0fe407581af04d650a436f81e52d060cf47cf91a7230e00ec94f83b9225d01de032801327b501ce032801327b602640298e9f00ea3c1c0d7800b00ca00e477c857d002617742728f030146023c03985f52bd610aca778f051e163b2c72e890d1d7a038c13880e880e717f4032803900a6026474f96831cba066c15f8e7480c3002c2c1847b0037002c2be805300ea026400985dd09f65e0ca8b85f508de01dc03c801b0576024200dd1910792431c77091952332456404783f9035e006c03086a322fa01cc7fa93a9000246448638ee1232a45648c390530a46023c1fc804102b20ee203cc053001615f403a809909f65e0c03b85f50026545c03294f51c0601e41bf82bb015b3e4c8c883c9218e46548a59159230e0fe40d7941080f3002c04c80750afa13ecbc1807700ca5c34a71968308c2034c0c584ee80ef01dc03c809185725c3203cc2bb00ef002c2be807708de01e401c8e39076e186c311844b054d01e60058583013201d42be80770122004c27d846f00a6019456c80cd00f202b4495970d2d8a5a0c47640ad88be02b44e382bf0a6d02b63279722812319fc342864b137501de005857d0b0601dc048801300990246005857d0b06024410d846f015a0afc23082b9043d02b6005858301ba59bc29b89950252211a048c03900ed01e64e68923038e277a005c00b00330364298400b80ca006401c8013027250cc04c82b9057e002a00cc01d012201d40328099002601e427d892f00320bfc19988d91f1e02b48c0407980f200746f395e5018e03244f28da70a06048c97e40c9abca03244e689d906c6576a064ca9d2bca3d62063c9d71b023d646b84091812202e630c853081230244a3380b88123014c063809901220644580817c818f0afc29c409180ca23d429c850913a6004c287850d28ce11cc0298099012200dc795804d14f2134445940918a12274c048804d0a12007417b97bb0191024604888b31211014e0638539018e486402985ff085e485a063c0750132031c9bc84fa818f031c076920d059e0144310824703ba0b02076c075013213ea063d3f5023902b649f809d131901d603a84f3284901d605680cb018e01d206ec03910ed02b624280ad003a0c2c24240b98a660acc31240ada84a248494b934280eb0074271406580ca0a3ca5240658852509403a809929924c849d684b30852004c65380650142529437383e324fe008c2b1840b2e1a0f34267847b0072091c76888d9134a085c0564099813202e406e40e1964a24741a840dd89f217f406e857d01c2004c07f9749252e4efc27a868527ba1e540bc816705d60134b068201055903a6031841e81c313e4a1240dd89f217da04cc0990f0a160c06cc6190cc25ce41fe409981b24c8401c8ad9003a02640f381d3002605dc27c817901b63b4476e80bf0539036e10b8d631962220462340d98072007420b40cd8c6e18f46e94099a7ba17f427b8c2d03d607040df8685085200e4baa93210026026417f801904020d6a04cc03901325b9429b409991b22edc4c0401380260264285853701734dc465340138172142c00992c90a6d004e05c80990852142c49c8295013210a41f383bf29924eac0099656817b0ffc2a2952281734bac04c40ad94f21e2453d40998132086c05c4099813202b490685fc815b027c2c18563015a00744de40af8962170c3e940ad815a13cc05c80992d86142c985838b05721b5a056c0992d86142c985838b28c217f4a3d84f9015a0f1c29b8033057e063c45940ad8a1602649859719015a1a14b61809f29ea160c1c593ab2d46))) (q (ReplayFast.packedGroup 6 0xd04394873123de1e4433d96f32c3e2b8a03ac30f14920c5cac58ae280bf00c45628651003a2b8c55584b900be024c3ec91ef14c241ec524405f8ca200745718aab145e00c456287ff14c100c60188a61145e017c03c897f01322ae400e8ae3142611bc54d80752b3e12fc555405f80be2b8c1408031145e2984321800d0102198202fc031145e298402f897f00ee2922063c591094d02ee0b593c4814712c405140ad89424f4a051c5c307bd026e2de944a80ef026455c8181094a00c4517828115c601dc555409988de2a6c04c847315c102663158a61007a2b8c33180310ca2009c0268acf0a1651b401c8a89042a284c03a82608063026401e8ae3013625fc2398ae101261f9439987d923de1f74101862715562984331886f10da2924b53801520f64bfc0ea81db098609ac967846f015e2a6c54484af00620da204dca61013200f4571807903ae292455596a708da1cac3758a9a81330264571801d050225fc23682d281332ae42528a611492060418b92f1155501e6570801d15c6026403c8a9a813300745718ae101322b8401c8219043621c415f884681332b3c013820314c2075c7678a4880f318bc3318123095e195ca2b8ab90fb61f8c3f287690d9e1ccc22e8079159e009c1b3958706da080c53081d7046a0d14475816080f312bc5f8815f05b251bc1bd405f83ae017a035d6a724c2255202fcaab063a555c396871112622922024c7710e66555a020c04114de293c0ef804914f6017c5354041808201e4020806b08da29a2035ca4f03ae012453d8a6b2a8a0e843b8404980d20124020806b0cbe14e2035c09914de293c0ef8069009201ac0f7816f0ba20b0204cc041007a29b4239846d12da29a45279701146d019e03485832b5101260248067013201042c18a010b7a29da04cca710b822802033c2b900ce29a404c80412b52026c04c806b008256a4527973708e613e4330884b0cf20b8c92885ff0629026e5358a7b00d6293c0208a6f03de39fc4148a1d061e059c17d40678132293c02084b72b5211b453d8a6b14de017e26b8a3680930104024856300be019c04c809b14d212dc53d8a77008211b40358a6b14de1fd45d281f12cee18e44ea84ab03a238f433b40998132293a04dca4f0f9201242b1805f2efe1cac2314067949e01242b1805f14ee01043e4806900ce56a415e8a01069e39e437a8a6880bf0104b9c805f14f6190c245405f80821f24339805f14d611cc236896d03ea29a202fca4f14de077c0514049949e08540248a7b00be026404d80a394de12ac53d8a4f00821f2453589d525f624ec3148a1d290629c204dc041013612a4539409b801629c4527809929160e843d040998132010202fca4f0082017c04cc1df03ae29bc03cc47312d9017e024821514ee293c53d8a01084a118c2e385cb0e5629d453986fd0a2243ec8ef4049949e08540348a01009229dc0338e7900be01e43954067949e077c0eb8a6f050225b202fc041093a10d2024c0690082190c52787c90016160c53782dd03be12ac0f7804880831f2453c804114ce017c53a85b509620d0c0b4405f808229e402f82150059017e53c805f14e2010453385bf25d229cc2888067054a0e4432684ad09461894534844714d9017e53c8bf1003a26f4020ca79149e0264537801d14f6026c97987db0082002c5388241095e29a42378a3714d622dc4b64041a5e61f7450086270f9229dc02f85bd11b60104b0c84a514e629d47988a6c813729e4101802717e229c204cc4e514f2007453d8a6f149e077c4cd8a368127080c97940918afa04d203fc6530fb601e637e8fcd23bd01de19292f080eb395c03a85c106ea2fc472b807504a60a2451786350ca61f6c38b91e1149101d61448a2f1cae013403c80751cae12b448e807680f3395c0138bf106e901d6544807500ef007457140758c6a194c3ec91ef123a09cc2508ab880e70a24532406593960b6c605406189f2111202fca771fce293a029d01d1f52066c87a4047a5ba4e7c1d840418b9615acaf1403d899a00eea4a801c805743a487083931d4d006e2e384f080270bbc33782e8801700ec2c1801d001600ec2c1806500360804009960d0559002e032800b003600ec2c1857d06120264020846f0056235c01e402b8026006c01d85830afa2b64237802b01b50106009801b0076160c2be8ad9019a01041bb8c191b9e173c2378cd513be3df46344041803600ec2c18ae50026006c01d858315be00ec2be801b0b062b6406685050ac6173c2a387a510021e8c3d5800b0082019400995e5173d010630f853700ca0afca19800b003600ec2c18041089a011c31180990c360dac02980930651014e24c84f3064501064848328807701940059467002617dc22884f30929006e03295af008200ec33280130272002c02687a90036014c81f95a480a719942a186548037002c009804d0f52006a023c0650132004cb05930709f5010601c830d001500ee005803b088e0edc01c403b8016004c01d87a9009900ee032801317f204e464b96a90037004c0328d9b008e2c92005c0650026002c2b1857d003600ec1b9805300be1a340208de711ae0384b548d9b008f01fc023405f8cca002c0328053003615f42b1801300be19bc04d405f80ca004c02986650082002c2b1857d08ae189c01d88ef0cb2017c3ed944906ee) (q (ReplayFast.packedGroup 6 0x384321847103fa039a063c01d00f20bf4ad4857f01c2190c23881fd00ce0a940638e25218a388c07180e78b720d9c4a88a9281c70a5c1ba90b681c3019c01840c782ee1d145d28b3a814f019c1ee801c80f301e4053800c815b272c0094079815a0074ad480c70afe01a403380310832004c05380790ac603840f180e701d204dc0718aa481d3007405380c72b5215fc0718a2881cf4154222971681c7019c01885b9015a004c00e80a72b52031c2bf807900d2106407081e30ac617cc14481f281c300c42048a5b146a387c2dc867481930f6c00e40c7818e029c03c80c90c4203740f7801312560adc29b40dda5ba14da064c01d2b52019c321847707820324160835f273e10c406cc6d70081032600e86430432086c29786250f3e3954a4a40a7803a190c17c82a5014e033426e946501b20bb4178832f274d029e23b801d0c86019c1c682a505f2029c064801d05f2190c92c832f292a036c03488af114a4e9463986d681b74b749cf9464815b02b452c40d9803a190c18d820d08be1a4a066c01d05f21374ad482a50c860864297831b2d310326a3286f9028a08a429040c7803a56a40338588815b031c0568a26818f019c018801d05f256a42b181ef10f6496418783410e5e1a5c14b8a0b128a478a056ca4100260c4443d83410e5a1c444aa8aa2812f583c505407780ee26140ef898a80ef075c0ae4067803a12dc00e80670c8600a40438077008f0a94178816b008d021e00e831b0846005c010946502e2020a03cc743003901be00985d71191019e037840f003a019c36b801d005220fa03bc48d286a01be00e95a90b0600a4033864300f217d492c9495039e4eb42798407015a11c40fe8e7300ee0a945e5808702420a440b1812b024e0b14591888305e21d5417994f52ade10ec1ec8097085a1ad46c688ab125a01bc5494087803a01e4a4a80ad0c8601dc7398029275a019c1d88087059a501c2ca8057116501de00e80ad2b5249642c18077018e058ca8582e5054101de00e95a90b0601e492c80ad08e252540e78c731ce600a427981fd275a12cc2b180672e3605c49bc86e705c20b04a018c1d17c20c6403b80c906ce59047278a9281932a946038aca818f007403c9259292a13cc06381cd2d1d031e056801d2b5201e4a4a8e7302fa04ac01493ad0bea019c2ee83cf0a4e0bcc13182bf0476220c78f83d8817324ac00940ad803a01e4baa949524b2073c96984f300524eb4033808190f62c8a021c081008501e600e802900ce010c03c808182221b5a03cc83f003901de15a832080370e9425f80ac802b080c3294013803601dc2548015090e004c4bc8981003a009c4c1820300f101de00a8487002625e44bd8077130200742b3898300f301e448e407792f6010400a848712e2004c4bc80771306190c0cb897280ef004c4bc8569002a25c41b384870cc601e4637401b802625e4018801b10f607bc4b585b9002a121c3148361052e1c2200dc01312f200c400a848712e2006c4c18663033a010202fc5730081006e0188015090e004c4bc85b912e2010400989790c5200f44ba86670fe21dbc7ed8972802b004c4bc8629102a010400d86510aea009c00e82a51306198c97987e10fba1e9400a80310b721f4c0ba844712e60a344bd82ab29421484a354015802625e4020801b0aea194400e898325e61f9439987d923de1f6c331896b004e204c40785dd00be25a400a907b1d9e4bfc259840103a607540ed826b29924b3c4d3896e80bf004c4bc857525e61f94399896b12ee39ac4b4401b92d6004c4c084b7003611b40f7887b1c4a01dc02f401b930225ac020801312f218a400d80310b7211b412f897680bf004c4bc80310b7201043148f1308da25da00dc967096e25ac020801312f212a44b9897b06ee006c4c1831d010225dc43d84ab09720c1a00dc64308da0f040f7887b218d004e00d89810026002c01880410aee25cc3198039003a08544b28361130625ac03f80c712f9006e00d902f12f5006e00980410036260c01e89750cce25cc005803108da25c4250812f12c9006e00989730c72002c018801b0ac615fc4bd85cb0026002c018896512d607a44b4401ba05e25cc0208013001600c44bd830106ee15b42e591da802725cc05c89770956017c0648983017201044bb84190026006c4bd849312f9004e20c86390972004a064c0b90c8601044bb897300be032425b896b10f607bc26e897b07820ddc7138e291e2503262de8964817302e44c094570fb6198c06489771302189c01c82190436259440a87e704f625bc4be82d5166d032606481fd017225bc4b289810b865cd2064c981003a260ca2b87e30f221f6c0fe89770c4e259443d89c904f651d4207897d248225d205cc01d13050206040846d090d02661bb80408103198c236804112e2069403cc5c112c901de23884a900eb0be40a4405f8062160cb9c80310b06017a015c1550055017e05c848a8033160c00c403194c201d4517805f12fe00c45628a491d262aaa02fca4900be2b8403b8471153501de5098075145e0a8c53083110cd200c456284ab14ee18ac12594e915122b7403b8acf28de518455c83a5030250c492b976080ef29840188ac514ee284c1258a890c56077c2558367044e5ceca6b95db096610eca2f8ab880eb29845558031158a077c02f8ae100ea) (ReplayFast.packedGroup 6 0x5436b824705e60f64a328163003a013c101885304ca3eec0858bff2d2a4ed40458a14809f46341bc9196808f0b6c027808900c900ce023807700f226da017c20300a62b62011c00b08e9001600980051429005600a8033054a00bc1aa802304460e2c06a8057018a5e0c9d683570c8e11ec23e879509f5015e00a8023054a00bc019835504460e2c062804b2f060d5c17b868b017e02aa029c56d10a6002c0184015802a00741048384802b0e1406a805d05f20bdc471847b002a3dd49d382c8802b017417b82f908f60e141f680d5018a032c91480cf0712482447182a505860bd42a98557045208b43cf845f04de5afc2fd82651352016c02b81eb001e06dc00a89cb00a60d8413b88b11fd9016e3cf805b07c6029202ed20900b902ce07e804a80bb017409d804a80bb0e2434588e3054a0074917854d0aa630c4a6c81cb00ba0cda055c6470aa21632053d07f15b1026e3318488812f00741994093812607640eb8cd8812726d40ef89e2811f15a455a408dac362822045d0f90d6a095487f408982024e62004c009019e022407e8ca10081002604480f900124332044d21700a23fe404286e702ee0a4a037ca2b15b62a9c5608137098e12e430a846880131b9c0b8800880974adc26a401580de012c7b3400f818e02243ed800f01260322007c0c901121f6c063883b25e6158c007808b011a210c063862f1df6022439592ff050a178c2fc88b4801f022c0468843018e18bc77d80890fb61c3c00a8591001e02d4059970f25da025c9794089803a20ec38b884301160234a388878802b00540638139011e0224a1f408f8116023400e895d1086031c047804c802b031c421804d002a022c046801d12ba023e04987db0e2e029a00ac0c702720054044c20b0f59005600e80c7108601340478089011a02ac06685b10b42181c00a87db0dfa026c44f40ab818e013400e80dd12c2024c3ed871701550376063804d003a037443380e10c0e184c00a87db0e2e56bc421808d12a6279c46240e1803a0374433808f011a16842db95af11250376047808d0a0a168c2d085b7113d036e2d89606806f1934b3c8359006d0336063808f011a167c04940c7908621d4045808d018e007444f80db08e6033444740db818e205c0eb88750116022406d888f08da221c44584af024610f422c86d90345036e063801d113e022c04680cda8761b5496a947110fd031e06381df03ae2174409847310e9031e43a808b0112031ca1d81a310ba12bc236884e818f1b6c39880c7106a555c064c01d10f1031e43a808b0112023432380c70bba0a2404d82970dfe1cbc19f830f05f20a94391908e818f031c10a88750c8e022c00e82f9054a0ec40908031290652cc430813d0c5217040d0885d08da11cc12440c7806221d4044808d290652ccb9c88670ac621842e084ff0e0214aa055c08b011a233ca3888e8814f51c44654097a75e14fc4a74087a3c21f5cb874079804e170403c8203042a021c00e8142810f080c0fe84ab003a1494564887b14b23b3c52040798a3a01e401382030b8253f4255802d010e1f6c3cc86cd0a5613f4055946d1585021e00e92f3159101e62e08027040653f425281fd25d222bc03c86530c5a22941124079895617043ed87990a5613f40fe80ab1582566c10e406f81ca03ac76c406994c6077c563406794c62b946428ac6808f2da45b0403da2b245f419e90c6807759746558dd2803b007401d8281007a0be4006403d80760a0401e801d0c8656a42368047054a019c1d8813104920514912976e80cf00ec140801d008e036c0338643019a0e3403486d10efe01e2023c01d0076190c11f8281008e4e7c385846d2b5200f403380870b1201bc04b85110a26312a04bc03b00ce0074ad485890da211b41408047019204c441c40878082007401d864309ba0f041408047273e01e61f286d6808f007401d82810c861c2cad48067047e011c07782c10b12188406e80b8808f007401d8643047e0a0438592dd017100ee00e864300f20bf401d8171008e031c00e807905fa190c01d8171008e11e495b406d83120c8a023c6bd008d00ee04381d3003a01e417e864300760a940368069012e0bc4a03816328ca22bc05386d701b34e5447640a7a74a525204bc01d0c8601e417e803b00da01a403395a90b120a940a3808703a608a42a9854f0dae4964a4a9791086231cc1739505089a14040be406d812e00ec00e807905fa137432182a504320c6c1768e6f2b5214bc31289bf00ce0f04a4a828700da036204bc01d00f20bf401d84dd0762058c0bd8536807701e400e82fd0c86025c26e83c10076019c02086d70de6317c90f4097803a01e417e8087014e039c3328067172211c418c80e100d256a42c4803b0192025c914840d24b2323c0e7880909b50386033801d00f20bf4ad485890076021c0e980e301dd025e00e807905fa0384321847103fa019c36b886b1106254404b40e794be077c5614087810e0102071c17d05163ba2063c01d05fa56a403382c101de188429b8588810f007403c82fd00ce190c06383c101c62c8c043804701cd038e0bb8ba50dad031e00e80c701c63cbc29340e3803a01e417e95a90afe038a073c0e1003a01e417e95a90ac6019c92c9495039a09f490f89451281038e00e807905fa019c071801d00f20bf471190c51c4a)))) (q (q (ReplayFast.packedGroup 6 0x2bea032c00f183d018e0078a4a80c3003c5454055801e2daa025c00f1559010e0078a14807f003c531403d801e28c201cc00f153900ce0078ade804f003c5cb8b930b8e2e6a012c4470055008e038802a803751ac0154015892a00aa007c005002a009401c82190436012c05886510082003c00d80910016145c011920d2e32009c17f81ef0101009e12e843f0489008e10d8219108e010415e812d273e1b5a00dc025002a006c02586510b1a00c4011802715d20074595829b15fd009e00e80610ca61f6c3ee850b0c4e16f45328663044200fc528946d0055008e012804b002a00c400e8039042a008c359807e8047012c00a801b0ca2163400e89fb142e0a6c4fe401b804a4f0c02540158096009402085630aee027c018400f804a012c2f4800f052e009c0328039043600740208737002a483444184f906662c8c19e8054802b0094025803904361cdc0078297004e019400e80410dae3c6490b927d007a015435986530fb61da4021838f1092394c193400f801e009c0258025003a024401987e50e6601ac05b400f804600940258065004e007435986530fb61df400d85911342000439b80630ca61f943998333109245f4a26833f01d6005461a82672c4a20b4007401b8ca2012c01c82970035009e03280250072012c00e865100c2194c3ed877d004e008c14b8a530037007402082d11e6200ac39b80a91106518400a801b084d008e01286510045009e00e80610082009452986530fb61d5c039800b004e01b452840738082083c0818a5080db4bcc3ee86630c4e02bc4ff406b804a002c53e973500d6170c4fd8e8b141501ae50f8e8b150101962608024804f33145298b2b19ce0d8c20880a2804b009c01240618c5e18d45e44025804a28a202ec013012a1b9202dc6290b82329202bc56d008101361b28040801b0014006402f8b96029a016c413008100ae0158abb005e2a4402682fd005e010400e8abd0cc600b4068819d006200a404785290b822822016c02d156501360178005008200b400e8abd1566295c54880d1144a004c0eb8367024636fcaab402f896e11c4236801d157a07bc26c809321965a04558402d805a00ac002801d157a2aec0188a2514ae023428c94dd156a2adc2bf8645005d00b60158019157500ae002802700560094600402b805a1774015402d805a012c018801d157a18bc02080050aee01346008bbd0072085403f8aee809b01042bb801d157a18bc0128039042a295c03f8a088057001400e8abd0062002c52b8ab1237a2892012c2c3004e296c1618027004a007456940258586013401285630ca2214c1618134804b015c18e82c3004e013431a86270ca61f1c41287db0fb21f943ee870d0e660cfc13584b308020c7433185912aae06bc07580250baa177c110803f1506246c55940258e4e1e1c012802b00c60b2a02bc6510a76015c142858500ae0b0c013837480af0c7431a86950a7608f202ad17d008245ec1c7839322fe4de476e405382e205dc37388ec809f075c035404983ae0124aa2404b800a0132023d0f9011605047c1403f8cce5cba008c00b15b200745728a31063a01a450a803f15760ccc525801115be142ca3696910a36403c7ce89c51eb900fe034801d15ca0c145634037803a0252019c0052cc900be28489a10ab500b60028026801f003c05e402b801e560a012c00f0d7d00565718073142d001602080250576009415c80050c32193400a4005804a0be417b80050096005601282f905ee00ac0168033005e004c01f84f9006e007429b858b082e0192002c03f004a0be417b802b125e00b401b8015008e570c2fa84bd02ca013c30f856105be0012027c02505f20bdc28f4047804a0be417b804e805700cc01f84f9006e009417c8015085222a48b5826500561934029402b8056103c17c82f7003a02b40098031076a011c20b9351126e0cf403994bd14b9014e01282f9006600fc17b88a9009f00542ac804b8c3e147a01fc02505f20bdc01b8033002a0a9400e849f2b86002c2c5864d097a00fc1f585fd2d824f7472580f505ea13ec050801f261d00fe24f8563005a2a2c5688adf0962084a01bc02505ee0054373804b0166020c264939f0182007c0364033804a0be417b847c804b009415f8037002a00cc36b8025272a0f649b48b23007e501c0ca804e807f1b5c9b480b8806f005401986d7004a00fc01b83c3272a0f640cc819b009e234c591404fa12e42541c98e90807f005401986d7004a13e401b817d280e036201bc2bf004900ce00e804b004a4b7400b969502d60baa012d4650222519400a86d7006e009401f8033009e10a42c7826508d5013e01f80150dae51941bf802d0a360f62019c1ef00662c8a01fc025006e00fc0148074807f0a9432386610ac6009401b801504761b5ca328589052e01844418b2310f611b40a2854f04da261c02a83d904b21ba2012c025006f51940b1803f006e45ac29b95af02f500fe00a82a50dae091c17983d90d3a51940b78b2301be058c1e4801d0c8e11cc7db82f124d25a5410493b51cc60a0c219888301160cdc1e781a7231e0f147864037801e005415286d7048e0bcc1ec946502de2c8c06f81630a4a054c11d801d009e162c2c785f51f76536444197bb2d2a08ac114854f231e0cdc2758037078a09ac0d383e9007e00b45b98ede809f) (q (ReplayFast.packedGroup 6 0x8402882c10c420fac29b80532806034c94b82450266011c46e4009800e0304004865b02e2002c160805301ce062407193a30515002ea0180528013001c0b880090c3a1982004c00708e6001400e82c1002e4adc90c85ff0cc203143cb80bb0c8a0e2c00580750011002e002801d066641641638057154e1ebc710804108ca417a003c01d011e0044027812d000e0034005801d001e006400d400f803a0354003800d00160074002803b24be201440187330f2201a4003800d0016032c1a084ed0151003600e8011000e001405c8297001a097417f80d501b900360218061019e003403e80c9052e02e400e80cb000a029c032831d0a0e38c470c927d0149003600680c9052e02e40658007005a003c28a8260801f040c70c400d852e02e400e80070cc603e40804007800e009400e80bd01aa008c012801d001e18a406f85bf00f1001e0088007003a001406a83330056009c006917d24520054031803d011d00ae00e80250022001419980d5000e00ac22493a522fa11bc006402b800a0044808846f00260034bae8f8f209e00ac01a4025803a001401780250032003c01985c1006100ce044808b011a24ec0354031803a00ec01780250032199c0658007001e18a43d980ad0eea119a012c00f0c52007401780f5003a004406a802f000e00e4012926910a60cc42c591b2805f00740078629004e0034018808f008600fc2e0802e806302e4132858f2f19009e2378010800f016403e80070047008c33180b70196003c31480110faa1d640138a55013e18e493a809d259a12cc0268015074a0492013c0cb016e003c02d81d70026003c314801d002211bc03340238cc602dc00786290022022c0508ea3048602342378012800f032c00e800f00b2001c0138023006602cc025803100be0382025c01d001e18a403f4023804e031c007862900fa0044331802314aa3d4405740238c7249d401192cc804f031c00e800f0c52004402a80890c7249d4966847f096600e4013400780b2032c00e800f0c5201b400380bf0096022c9038ea3050a4bac046404b80b2001c05f800f003a18a4033808f005e00fa003c01d00da032c038800701b202640254007801e170400e8629282e001c1d280e50032561c7c087fd0c12110492f807680e301540448071013218e43c580d923de505c003925f00320392038c08b00aa022404c88fd01b20234003c429282e1444003893925d6039494b925101d213ea036c6630cce02cc07f80d080b3007406a403d898a012a012c007004a039403d803981ca0052015c13700e5004603880310072032c008802b0c56007404080ab000a02d402c809280570074315802b0b22032c00880bd2efe19c438787fd0e3e001405e80b51ea2023c031803d1f1218ec043402b803a00cc0158081007218ac00885c7019602acbcd8090805700e4019862b0056171c047402b811e032c06d87fd220200ac002806c8057032c00886650ce21c7c06d87fd062e166c23f867d074a182c25996d502fe060401540598c760164051847e80b318ec33487eb08fe4b542e3951900b200ca038c01d011e010c04d800b17fa01c401f8011005f007405e800b001e032cac387eb0ffa4b5400280cb016a018c01e9663005d026e4998038812300140494071803a023c331803900c212b4066402f8546026cb63827f02fe03cc01940118022003c2e08042802300bc0028011006616dc021402f805e00c2008c091002100be2ee801d01fa02e42de808b0b6200cc002806b2bbe00bc11b92ed00e1040e4978e328203199470d900f006503fe072941681f703c48be407f80fe3d4404040ad81f602b2051c5cb01b101ce035809d014501c603985bd00e103f604485bd00fd03ee03b95b514a903e603c809d011103d601985b301aa019a058c471002501d6515805780ae00c200cc0b100ea12d403b40118032004200ac025002903ce072802a80830e5402040f187260102077c397008103b61ce804081d70e7c02040e98902138a073c481031900ae24c802a81cb0efc01540e3889e00aa070c5c70bdd032e07080cb08de013e00e80050026023c031804b007e013c01e40e1895e00e2001c40f000a038c8a280030bea4de4baa920d00421b9c32f847108e608c40208019003a177400080e101ca2b6c5658a9713a22b02072c0411bf60ddc8ac8f93230e4664135866b1e3d03865538a07151e2a9427083670a8a461a001c00501c603848a280fd10c6485c117800281c7218c01440e194ba283c00e8adb000a28ac18e801915961704314975508e6198c7518ac08023004401f40df803a01d4751808081bb0ccc8aa400f801e2b42017c00f005d01f6007807c8023003c008403b801e00ea034c00f00d1019e0078066806b003c01a40d9801e2b6206ac00f082d03460078182819f003c28d40cd801e0ab2065c00f05ad03260078ba8818f003c51140bf801e3d1a05ec00f183502e60078e56816f003c7a440b5801e2362059c00f2c1902c600795c4815f003c6e840ad801e2fea055c00f186502a60078ce4814f003c67c40a3801e2f9a050c00f16a1027e0078cc28127003c5e3408f801e2b92046c00f1701022e0078b288113003c5cd4081801e33ea03fc00f1c1901e60078d9e80ef003c6e94075801e37da039c00f162501c60078c9880db003c5d8406b801e) (ReplayFast.packedGroup 3 0x3b748c2800faf06003a006c09701ae030c005800900063b740068437001f45fc076917a801b001c00580031dba12a41c5917d01e245ea004c00b000e11cc002801d0666004c0048005057e00349e2937713b90036493937f1c810026003846d0011002e00280368013001400e80950012000c002801d0666002c16082a9029a249c009400b8012000c002801d06664dcc02e867900261a4c00e833327ba4b941228edb140e285c4ff8a05009227ea004c473000d000e003800b0012000cbaa84732ea5002e25b800680131b9c004939f01060214264801f018206244764009800e11c43738005003a0ccc00492b7242e))) (q (ReplayFast.packedGroup 2 0x45f48bf918310aa101437982a9056e41440a8817d00b9000600380010052002c0018edd001245ec07880ed22fa45fc20293f1086e03dc0058f8f22aa0114882400f812e002c0018edd0026003c8be4013812e002c0018edd0022002407880ef000e007444d806f01610046006800b0a7608cc0008003012e) (q (ReplayFast.packedGroup 1 0x1c0058003012e3b740078645000219848bd855301f50006007809700160044006800122f6001c0078029012e002c0018edd0012007407880ed01d6) (ReplayFast.packedGroup 0 0x384b7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37600 : (runProg 6 (evenMask 217) (s37600,get4 s37600 0) p37600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h84 h90 h94 h98 h100 h107 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s37600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,Z7143,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1997 7),Z5482,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),Z5862,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4200 u86 86) u93 93),Z7298,(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R Z5570 u93 93),Z2295,Z2295⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z6754 u28 28),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4494 u100 100),Z7513,(R u71 Z369 71)⟩,⟨Z1459,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1459,Z1459⟩,⟨(R u57 Z2512 57),(R Z5655 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z6862 u98 98) u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4766 u20 20) u84 84),(R Z7738 u28 28),(R u14 Z609 14)⟩,⟨Z1791,(R Z5296 u86 86),Z1791,Z1791⟩,⟨Z2697,Z5730,Z2697,Z2697⟩,⟨Z3738,(R Z6981 u119 119),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4008,Z7189,(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5092 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2055,Z5508,Z2055,Z2055⟩,⟨(R u121 Z2962 121),Z6307,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4252 u86 86),(R Z7375 u98 98),(R (R Z294 u78 78) u86 86)⟩,⟨Z1235,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨(R u62 Z2354 62),(R (R Z5588 u96 96) u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨Z440,Z4552,(R Z7591 u28 28),Z440⟩,⟨Z1563,(R (R Z5241 u86 86) u96 96),Z1563,Z1563⟩,⟨Z2563,(R (R Z5672 u100 100) u107 107),Z2563,Z2563⟩,⟨Z3609,Z6889,Z3609,Z3609⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4815 u93 93),(R (R Z7762 u28 28) u119 119),(R (R u14 Z675 14) u30 30)⟩,⟨Z1837,(R Z5420 u93 93),Z1837,Z1837⟩,⟨Z2744,(R Z5759 u107 107),Z2744,Z2744⟩,⟨Z3783,(R Z7014 u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7233,(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R (R Z5527 u93 93) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6617 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4392 u93 93),(R Z7443 u119 119),(R u71 Z320 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5173 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2414,(R Z5605 u96 96),Z2414,Z2414⟩,⟨Z3422,Z6813,Z3422,Z3422⟩⟩,⟨⟨Z518,Z4636,Z7634,Z518⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5258 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z5688 u100 100),Z2623,Z2623⟩,⟨Z3645,Z6911,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z739 71),(R Z4841 u100 100),(R Z7801 u98 98),(R u71 Z739 71)⟩,⟨Z1909,(R Z5437 u96 96),Z1909,Z1909⟩,⟨(R u62 Z2790 62),(R Z5794 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3827,Z7063,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),Z7262,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5124 u20 20) u84 84) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5548 u93 93),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6726,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4448 u96 96),(R Z7466 u98 98),(R u7 Z337 7)⟩,⟨Z1376,(R (R Z5190 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2452 u107 107),(R Z5631 u96 96),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,(R Z6841 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4727,(R Z7697 u98 98),(R (R Z572 u28 28) u44 44)⟩,⟨Z1718,(R (R Z5277 u86 86) u107 107),Z1718,Z1718⟩,⟨(R Z2665 u119 119),(R Z5706 u100 100),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3691,Z6939,Z3691,Z3691⟩⟩,⟨⟨Z775,(R Z4875 u107 107),Z775,Z775⟩,⟨Z1954,Z5454,Z1954,Z1954⟩,⟨Z2884,Z5830,Z2884,Z2884⟩,⟨Z3862,Z7111,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3903 u20 20) u84 84),(R Z7149 u98 98),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),Z5492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z5869,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4218 u86 86) u107 107),Z7302,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R (R Z5145 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2319,(R Z5574 u93 93),Z2319,Z2319⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4508 u100 100),(R Z7524 u28 28),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R (R Z5228 u86 86) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),(R Z5659 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6867,Z3550,Z3550⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4773 u86 86),(R (R Z7743 u28 28) u98 98),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5301 u86 86),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2715 u84 84) u100 100),Z5736,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3757,Z6987,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,Z7195,(R u65 Z27 65)⟩,⟨Z958,(R (R Z5096 u20 20) u84 84),Z958,Z958⟩,⟨Z2070,(R (R (R Z5512 u93 93) u96 96) u107 107),Z2070,Z2070⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6323,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4330,Z7408,(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2362 62),(R (R Z5592 u96 96) u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,(R Z6792 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z476 90),Z4568,(R (R Z7596 u28 28) u119 119),(R u90 Z476 90)⟩,⟨Z1578,(R (R Z5245 u86 86) u96 96),Z1578,Z1578⟩,⟨Z2581,(R (R Z5676 u100 100) u107 107),Z2581,Z2581⟩,⟨Z3614,(R Z6893 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R Z4821 u93 93),(R Z7771 u98 98),(R u7 Z707 7)⟩,⟨Z1874,(R Z5424 u93 93),Z1874,Z1874⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z5770,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3801,(R Z7036 u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7241,(R u1 Z43 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R (R Z5531 u93 93) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),Z6713,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),(R Z7448 u28 28),(R u71 Z325 71)⟩,⟨Z1361,(R (R Z5177 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2426,(R Z5609 u96 96),Z2426,Z2426⟩,⟨Z3428,(R Z6821 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z540,Z4660,(R (R Z7644 u28 28) u98 98),Z540⟩,⟨(R u1 Z1663 1),(R Z5262 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z5693 u100 100),Z2635,Z2635⟩,⟨Z3653,Z6920,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z746 71),(R Z4845 u100 100),(R Z7810 u98 98),(R u71 Z746 71)⟩,⟨Z1920,(R Z5442 u96 96),Z1920,Z1920⟩,⟨Z2828,(R Z5805 u107 107),Z2828,Z2828⟩,⟨Z3831,(R Z7074 u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4172 u20 20) u84 84),(R Z7269 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2212 u44 44),(R (R Z5557 u93 93) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4459 u96 96),Z7472,(R u7 Z341 7)⟩,⟨Z1385,(R (R Z5209 u86 86) u96 96),Z1385,Z1385⟩,⟨Z2469,(R Z5639 u96 96),Z2469,Z2469⟩,⟨Z3500,(R (R Z6847 u28 28) u119 119),Z3500,Z3500⟩⟩,⟨⟨Z580,(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z7707 u98 98),Z580⟩,⟨Z1729,(R (R Z5282 u86 86) u107 107),Z1729,Z1729⟩,⟨Z2669,Z5711,Z2669,Z2669⟩,⟨Z3708,(R Z6945 u119 119),Z3708,Z3708⟩⟩,⟨⟨Z802,Z4883,Z802,Z802⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5463,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2894,Z5835,Z2894,Z2894⟩,⟨Z3868,Z7121,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u20 20) u84 84),Z7153,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2041,Z5496,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6029,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4228 u86 86),Z7351,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5149 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2336,(R Z5579 u93 93),Z2336,Z2336⟩,⟨Z3326,(R Z6769 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4524,Z7536,(R u65 Z421 65)⟩,⟨Z1554,(R (R Z5232 u86 86) u93 93),Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z5664 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z6876,Z3575,Z3575⟩⟩,⟨⟨(R Z651 u93 93),(R Z4782 u86 86),(R Z7748 u28 28),(R Z651 u93 93)⟩,⟨Z1821,(R Z5307 u86 86),Z1821,Z1821⟩,⟨Z2719,Z5741,Z2719,Z2719⟩,⟨Z3762,(R (R Z6993 u28 28) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7203,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5100 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2077 u100 100),(R (R Z5516 u93 93) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3020 57),Z6497,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4344,Z7418,(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R (R Z5165 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z5596 u96 96) u100 100),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3378,(R Z6798 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z488 u78 78),(R Z4594 u107 107),(R Z7607 u98 98),(R Z488 u78 78)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R (R Z5249 u86 86) u100 100) u107 107),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z5680 u100 100),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3618,Z6898,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4826 u96 96) u100 100),Z7779,(R u7 Z716 7)⟩,⟨Z1895,(R Z5429 u93 93),Z1895,Z1895⟩,⟨(R u62 Z2774 62),Z5779,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3808,Z7046,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u20 20) u84 84),(R (R Z7249 u28 28) u98 98),(R u65 Z63 65)⟩,⟨Z1079,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1079,Z1079⟩,⟨(R Z2131 u107 107),(R Z5536 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z6717,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4412 u93 93),(R Z7453 u98 98),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5181 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,(R Z5616 u96 96),Z2435,Z2435⟩,⟨Z3443,(R Z6831 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R Z545 u107 107),Z4684,(R Z7665 u98 98),(R Z545 u107 107)⟩,⟨(R u1 Z1675 1),(R Z5266 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,(R Z5697 u100 100),Z2647,Z2647⟩,⟨Z3666,Z6925,Z3666,Z3666⟩⟩,⟨⟨Z754,Z4852,(R Z7822 u119 119),Z754⟩,⟨Z1925,(R Z5446 u100 100),Z1925,Z1925⟩,⟨Z2837,(R Z5814 u107 107),Z2837,Z2837⟩,⟨Z3837,Z7083,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4180 u20 20) u84 84),Z7275,Z159⟩,⟨(R u7 Z1145 7),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2284 108),(R Z5561 u93 93),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6738 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4472 u100 100),(R Z7482 u119 119),(R u71 Z361 71)⟩,⟨Z1391,(R Z5215 u86 86),Z1391,Z1391⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5643 u96 96),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,Z6851,Z3506,Z3506⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4758 u20 20) u84 84),Z7715,(R u108 Z587 108)⟩,⟨Z1735,(R Z5286 u86 86),Z1735,Z1735⟩,⟨Z2677,Z5715,Z2677,Z2677⟩,⟨Z3715,(R Z6961 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4892,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1984 7),Z5471,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2903 u64 64),Z5842,(R Z2903 u64 64),(R Z2903 u64 64)⟩,⟨Z3876,(R Z7128 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u86 86),Z7158,(R u1 Z18 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2047,Z5501,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z6057,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4240 u86 86),(R Z7357 u28 28),Z247⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5153 u20 20) u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5584 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3337,(R Z6783 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),Z4540,Z7581,(R u65 Z428 65)⟩,⟨Z1558,(R (R Z5236 u86 86) u96 96),Z1558,Z1558⟩,⟨(R u121 Z2551 121),(R Z5668 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩,⟨⟨(R u14 Z657 14),Z4811,(R (R Z7753 u28 28) u119 119),(R u14 Z657 14)⟩,⟨Z1828,(R Z5311 u86 86),Z1828,Z1828⟩,⟨Z2735,Z5748,Z2735,Z2735⟩,⟨Z3776,(R (R Z7000 u28 28) u119 119),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7217 u28 28),Z35⟩,⟨Z1032,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1032,Z1032⟩,⟨(R Z2082 u100 100),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3030 57),(R (R Z6537 u28 28) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4372 u93 93) u96 96),(R Z7436 u98 98),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5169 u20 20) u84 84),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2407,(R Z5600 u96 96),Z2407,Z2407⟩,⟨Z3385,Z6809,Z3385,Z3385⟩⟩,⟨⟨Z512,(R Z4618 u107 107),Z7615,Z512⟩,⟨(R Z1604 u96 96),(R (R Z5253 u86 86) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z5684 u100 100),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3633,Z6903,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z4836 u96 96),Z7794,(R u7 Z723 7)⟩,⟨Z1900,(R Z5433 u96 96),Z1900,Z1900⟩,⟨(R u62 Z2783 62),Z5786,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3823,(R Z7058 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4160 u20 20) u84 84),(R Z7255 u28 28),(R u65 Z69 65)⟩,⟨Z1088,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1088,Z1088⟩,⟨(R Z2159 u44 44),(R Z5540 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6721 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4428 u96 96),Z7459,(R u71 Z333 71)⟩,⟨Z1372,(R (R Z5185 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2448 u107 107),(R Z5625 u96 96),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩,⟨⟨Z551,Z4712,(R Z7690 u28 28),Z551⟩,⟨(R u65 Z1703 65),(R Z5271 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u119 119),(R Z5701 u100 100),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3675,Z6935,Z3675,Z3675⟩⟩,⟨⟨(R u14 Z771 14),Z4866,(R Z7831 u119 119),(R u14 Z771 14)⟩,⟨Z1945,(R Z5450 u100 100),Z1945,Z1945⟩,⟨Z2850,Z5821,Z2850,Z2850⟩,⟨Z3858,Z7100,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4187 u20 20) u84 84),(R Z7286 u119 119),(R Z165 u20 20)⟩,⟨(R u71 Z1158 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z5565 u93 93),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨(R Z3233 u64 64),Z6745,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4484 u100 100),(R Z7502 u28 28),(R u71 Z365 71)⟩,⟨(R u90 Z1424 90),(R Z5219 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2498 108),(R Z5650 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3524,(R Z6856 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4762 u20 20) u84 84),Z7730,(R u108 Z591 108)⟩,⟨Z1782,(R Z5291 u86 86),Z1782,Z1782⟩,⟨(R Z2689 u20 20),(R Z5723 u107 107),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3722,Z6973,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z5476 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z5855,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩,⟨Z3880,(R Z7135 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7145 u98 98),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z5485,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z5864,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4204 u86 86) u96 96),(R Z7299 u98 98),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5571 u93 93),Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),Z6755,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4500 u100 100),Z7520,(R u71 Z370 71)⟩,⟨Z1461,(R (R Z5224 u86 86) u93 93),Z1461,Z1461⟩,⟨(R u57 Z2515 57),(R Z5656 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩,⟨⟨Z615,(R (R Z4767 u20 20) u84 84),(R Z7739 u28 28),Z615⟩,⟨Z1803,(R Z5298 u86 86),Z1803,Z1803⟩,⟨Z2703,Z5731,Z2703,Z2703⟩,⟨Z3739,(R Z6982 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4014 u107 107),Z7191,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2058,(R (R (R Z5509 u93 93) u96 96) u100 100),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z6309 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4318 u96 96),Z7386,(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2356 62),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,Z6788,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z453 14),(R Z4554 u107 107),(R Z7592 u28 28),(R u14 Z453 14)⟩,⟨Z1565,(R (R Z5242 u86 86) u96 96),Z1565,Z1565⟩,⟨Z2566,(R (R Z5673 u100 100) u107 107),Z2566,Z2566⟩,⟨Z3610,Z6890,Z3610,Z3610⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4817 u93 93) u107 107),(R (R Z7767 u28 28) u119 119),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1839 u44 44),(R Z5421 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2745,Z5761,Z2745,Z2745⟩,⟨Z3786,Z7016,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7236,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R (R Z5528 u93 93) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),(R Z6619 u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4396 u93 93),(R Z7444 u28 28),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z5174 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2418,(R Z5606 u96 96),Z2418,Z2418⟩,⟨Z3424,Z6815,Z3424,Z3424⟩⟩,⟨⟨Z519,Z4644,Z7636,Z519⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5259 u86 86) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2630,(R Z5690 u100 100),Z2630,Z2630⟩,⟨Z3647,Z6912,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z740 71),(R Z4842 u100 100),(R (R Z7802 u98 98) u119 119),(R u71 Z740 71)⟩,⟨Z1911,(R Z5438 u96 96),Z1911,Z1911⟩,⟨(R u62 Z2792 62),(R Z5796 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3828,Z7070,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u20 20) u84 84),(R Z7265 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1129,Z1129⟩,⟨Z2204,(R Z5549 u93 93),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6728,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4450 u96 96),(R (R Z7467 u98 98) u119 119),(R u7 Z338 7)⟩,⟨Z1378,(R (R Z5191 u20 20) u84 84),Z1378,Z1378⟩,⟨(R Z2453 u107 107),(R Z5632 u96 96),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R Z6843 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u108 Z576 108),Z4728,Z7703,(R u108 Z576 108)⟩,⟨Z1723,(R (R Z5278 u86 86) u107 107),Z1723,Z1723⟩,⟨Z2666,(R Z5707 u100 100),Z2666,Z2666⟩,⟨Z3694,Z6940,Z3694,Z3694⟩⟩,⟨⟨Z777,Z4876,Z777,Z777⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5456,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2885,Z5831,Z2885,Z2885⟩,⟨Z3863,Z7113,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u107 107),(R Z7150 u98 98),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z5493,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z5871,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4219 u86 86) u107 107),(R Z7322 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R (R Z5146 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2320,(R Z5575 u93 93),Z2320,Z2320⟩,⟨Z3319,Z6761,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R Z4510 u100 100),(R Z7526 u28 28),(R u1 Z402 1)⟩,⟨(R Z1471 u30 30),(R (R Z5229 u86 86) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2538 121),(R Z5660 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,(R Z6868 u119 119),Z3551,Z3551⟩⟩,⟨⟨(R Z647 u78 78),(R Z4777 u86 86),(R (R Z7745 u28 28) u98 98),(R Z647 u78 78)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5302 u86 86),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5737,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3758,Z6990,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4036,Z7197,(R u65 Z28 65)⟩,⟨Z961,(R (R Z5097 u20 20) u84 84),Z961,Z961⟩,⟨Z2071,(R (R Z5513 u93 93) u96 96),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6341,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4334 u107 107),(R Z7413 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z5593 u96 96) u100 100),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3372,Z6794,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z480 90),Z4570,(R Z7597 u98 98),(R u90 Z480 90)⟩,⟨Z1579,(R (R Z5246 u86 86) u96 96),Z1579,Z1579⟩,⟨Z2582,(R (R Z5677 u100 100) u107 107),Z2582,Z2582⟩,⟨Z3615,Z6894,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R Z4823 u93 93),(R Z7773 u98 98),(R u7 Z710 7)⟩,⟨Z1879,(R Z5425 u93 93),Z1879,Z1879⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z5772,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3803,Z7042,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u20 20) u84 84),Z7243,(R u1 Z44 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5532 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),Z6714,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4407 u93 93),(R Z7450 u28 28),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R (R Z5178 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2429,(R Z5610 u96 96),Z2429,Z2429⟩,⟨Z3430,Z6822,Z3430,Z3430⟩⟩,⟨⟨(R Z541 u107 107),Z4664,(R Z7645 u28 28),(R Z541 u107 107)⟩,⟨(R u1 Z1666 1),(R Z5263 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z5694 u100 100),Z2637,Z2637⟩,⟨Z3661,(R Z6922 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R Z4846 u100 100),(R Z7815 u98 98),(R u71 Z748 71)⟩,⟨Z1921,(R Z5443 u100 100),Z1921,Z1921⟩,⟨Z2830,(R Z5806 u107 107),Z2830,Z2830⟩,⟨Z3832,Z7075,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4176 u20 20) u84 84),(R Z7270 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2213 u44 44),(R (R Z5558 u93 93) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3181 62),Z6733,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4460 u96 96),(R Z7473 u119 119),(R u7 Z342 7)⟩,⟨Z1388,(R (R Z5210 u86 86) u100 100),Z1388,Z1388⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5640 u96 96),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,(R Z6848 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4755 u20 20) u84 84) u96 96),(R Z7709 u98 98),(R u108 Z581 108)⟩,⟨Z1731,(R (R Z5283 u86 86) u107 107),Z1731,Z1731⟩,⟨Z2671,Z5712,Z2671,Z2671⟩,⟨Z3710,(R Z6949 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4886,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5465,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2897,Z5836,Z2897,Z2897⟩,⟨Z3873,Z7123,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3979 u20 20) u84 84),Z7155,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2042,Z5497,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6031,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4231 u86 86),(R Z7353 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z5150 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2339,(R Z5580 u93 93),Z2339,Z2339⟩,⟨Z3328,(R Z6771 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),Z4528,Z7537,(R u65 Z422 65)⟩,⟨Z1555,(R (R Z5233 u86 86) u93 93),Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z5665 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z6881,Z3579,Z3579⟩⟩,⟨⟨(R u14 Z653 14),(R Z4799 u93 93),(R Z7749 u28 28),(R u14 Z653 14)⟩,⟨Z1822,(R Z5308 u86 86),Z1822,Z1822⟩,⟨Z2720,Z5742,Z2720,Z2720⟩,⟨Z3763,(R Z6994 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4130 u20 20) u84 84),Z7204,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5101 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2078 u100 100),(R (R Z5519 u93 93) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3021 57),Z6513,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,Z7423,(R u7 Z309 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5166 u20 20) u84 84),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2401,(R (R Z5597 u96 96) u100 100),Z2401,Z2401⟩,⟨Z3380,Z6801,Z3380,Z3380⟩⟩,⟨⟨Z493,(R Z4602 u107 107),(R Z7609 u98 98),Z493⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5250 u86 86) u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5681 u100 100),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3619,Z6899,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R Z4827 u96 96),Z7780,(R u7 Z719 7)⟩,⟨Z1897,(R Z5430 u93 93),Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z5781,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3818,Z7051,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7250 u28 28),(R u65 Z64 65)⟩,⟨Z1080,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1080,Z1080⟩,⟨Z2136,(R Z5537 u93 93),Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u64 64),Z6718,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u93 93),Z7454,(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R (R Z5182 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2437,(R (R Z5618 u96 96) u107 107),Z2437,Z2437⟩,⟨Z3446,Z6832,Z3446,Z3446⟩⟩,⟨⟨Z546,Z4691,(R Z7672 u119 119),Z546⟩,⟨(R u65 Z1698 65),(R Z5267 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z5698 u100 100),Z2649,Z2649⟩,⟨Z3668,Z6927,Z3668,Z3668⟩⟩,⟨⟨Z758,Z4853,Z7824,Z758⟩,⟨Z1928,(R Z5447 u100 100),Z1928,Z1928⟩,⟨Z2839,(R Z5816 u107 107),Z2839,Z2839⟩,⟨Z3840,Z7084,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4182 u20 20) u84 84),Z7276,(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2287 108),(R Z5562 u93 93),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3211,(R Z6740 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z362 71),(R Z4473 u100 100),Z7486,(R u71 Z362 71)⟩,⟨Z1392,(R Z5216 u86 86),Z1392,Z1392⟩,⟨(R u108 Z2485 108),(R Z5645 u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3517,Z6853,Z3517,Z3517⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4759 u20 20) u84 84) u107 107),Z7716,(R u108 Z588 108)⟩,⟨Z1765,(R Z5288 u86 86),Z1765,Z1765⟩,⟨Z2678,Z5716,Z2678,Z2678⟩,⟨Z3716,(R Z6963 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R Z809 u96 96),Z4896,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1986 7),Z5472,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2904 u64 64),Z5845,(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨Z3877,(R (R Z7129 u28 28) u98 98),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u93 93),(R Z7166 u119 119),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2052,Z5502,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6059,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z263,(R Z4244 u86 86),(R Z7362 u98 98),Z263⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5154 u20 20) u84 84),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5585 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3339,Z6784,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),Z4543,(R Z7588 u28 28),(R u65 Z430 65)⟩,⟨Z1559,(R (R Z5237 u86 86) u96 96),Z1559,Z1559⟩,⟨Z2556,(R Z5669 u100 100),Z2556,Z2556⟩,⟨Z3594,Z6886,Z3594,Z3594⟩⟩,⟨⟨(R u14 Z663 14),Z4812,(R Z7754 u28 28),(R u14 Z663 14)⟩,⟨Z1830,(R Z5312 u86 86),Z1830,Z1830⟩,⟨Z2740,Z5749,Z2740,Z2740⟩,⟨Z3778,(R Z7001 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7219 u98 98),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1038,Z1038⟩,⟨Z2083,(R (R Z5524 u93 93) u100 100),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R (R Z6539 u28 28) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4376 u93 93) u100 100),Z7437,(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5170 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2411,(R Z5601 u96 96),Z2411,Z2411⟩,⟨Z3386,(R Z6810 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4619 u107 107),(R Z7617 u119 119),Z514⟩,⟨(R Z1605 u93 93),(R (R Z5254 u86 86) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2613,(R Z5685 u100 100),Z2613,Z2613⟩,⟨Z3635,Z6905,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R Z4837 u96 96),(R Z7797 u98 98),(R u7 Z725 7)⟩,⟨Z1902,(R (R Z5434 u96 96) u107 107),Z1902,Z1902⟩,⟨(R u62 Z2786 62),(R Z5790 u107 107),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3824,Z7059,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4162 u20 20) u84 84),(R Z7257 u98 98),(R Z87 u98 98)⟩,⟨(R Z1098 u30 30),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R Z5541 u93 93),Z2161,Z2161⟩,⟨(R u108 Z3105 108),(R Z6723 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z334,(R Z4432 u96 96),(R Z7461 u98 98),Z334⟩,⟨Z1373,(R (R Z5186 u20 20) u84 84),Z1373,Z1373⟩,⟨(R Z2449 u107 107),(R Z5626 u96 96),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,(R Z6838 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z557,Z4716,(R Z7692 u28 28),Z557⟩,⟨(R u65 Z1704 65),(R Z5273 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u119 119),(R Z5702 u100 100),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3677,(R Z6936 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u14 Z772 14),(R Z4868 u107 107),(R Z7832 u119 119),(R u14 Z772 14)⟩,⟨Z1948,(R Z5451 u100 100),Z1948,Z1948⟩,⟨Z2851,Z5822,Z2851,Z2851⟩,⟨Z3859,(R Z7106 u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4188 u20 20) u84 84),Z7290,(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z5566 u93 93),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨(R Z3234 u64 64),Z6746,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4486 u100 100),Z7503,(R u71 Z366 71)⟩,⟨Z1430,(R Z5220 u86 86),Z1430,Z1430⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5652 u96 96),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3527,(R Z6858 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4763 u20 20) u84 84),(R (R Z7733 u28 28) u98 98),(R u108 Z592 108)⟩,⟨Z1787,(R Z5292 u86 86),Z1787,Z1787⟩,⟨(R Z2691 u20 20),(R Z5724 u107 107),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3733,Z6975,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z5479 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2927 u118 118) u119 119),Z5857,(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩,⟨Z3881,(R Z7137 u98 98),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7146 u98 98),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),Z5487,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z5866,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4208 u86 86) u100 100),Z7300,(R (R Z192 u84 84) u100 100)⟩,⟨Z1182,(R (R Z5143 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2316,(R Z5572 u93 93),Z2316,Z2316⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z6756 u98 98),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4505 u100 100),(R Z7522 u28 28),Z387⟩,⟨Z1464,(R (R Z5225 u86 86) u93 93),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z5657 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6864,Z3546,Z3546⟩⟩,⟨⟨Z618,(R (R Z4771 u86 86) u96 96),(R (R Z7740 u28 28) u119 119),Z618⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5299 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2713 u100 100),Z5732,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3754,Z6983,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4018,(R Z7192 u28 28),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5094 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2059,(R (R Z5510 u93 93) u96 96),Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6311 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4322 u100 100),Z7390,(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5590 u96 96) u100 100),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3355,Z6790,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z458 14),Z4564,(R Z7594 u28 28),(R u14 Z458 14)⟩,⟨Z1566,(R (R Z5243 u86 86) u96 96),Z1566,Z1566⟩,⟨Z2572,(R (R Z5674 u100 100) u107 107),Z2572,Z2572⟩,⟨Z3611,(R Z6891 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4818 u93 93),(R (R Z7768 u28 28) u119 119),(R (R u14 Z678 14) u30 30)⟩,⟨Z1871,(R (R Z5422 u93 93) u107 107),Z1871,Z1871⟩,⟨Z2764,Z5765,Z2764,Z2764⟩,⟨Z3789,Z7017,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7237 u119 119),(R u1 Z41 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2099 57),(R (R Z5529 u93 93) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z6623 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4399 u93 93),(R (R Z7445 u28 28) u98 98),(R u71 Z322 71)⟩,⟨Z1355,(R (R Z5175 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2423,(R Z5607 u96 96),Z2423,Z2423⟩,⟨Z3425,Z6816,Z3425,Z3425⟩⟩,⟨⟨Z522,Z4652,Z7637,Z522⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5260 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z5691 u100 100),Z2632,Z2632⟩,⟨Z3649,(R Z6916 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z4843 u100 100),(R Z7806 u98 98),(R u71 Z742 71)⟩,⟨Z1914,(R Z5440 u96 96),Z1914,Z1914⟩,⟨Z2826,(R Z5797 u107 107),Z2826,Z2826⟩,⟨Z3829,(R Z7072 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4170 u20 20) u84 84),(R Z7266 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z5550 u93 93),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6730 u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4452 u96 96),Z7469,(R u7 Z339 7)⟩,⟨Z1379,(R (R Z5192 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2454,(R Z5636 u96 96),Z2454,Z2454⟩,⟨Z3489,(R Z6845 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z578,(R (R (R Z4751 u20 20) u84 84) u86 86),(R Z7704 u119 119),Z578⟩,⟨Z1724,(R (R Z5279 u86 86) u107 107),Z1724,Z1724⟩,⟨Z2667,Z5709,Z2667,Z2667⟩,⟨Z3696,Z6941,Z3696,Z3696⟩⟩,⟨⟨Z783,Z4881,Z783,Z783⟩,⟨(R (R Z1973 u98 98) u118 118),Z5459,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2888,Z5833,Z2888,Z2888⟩,⟨Z3864,(R Z7117 u119 119),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3947,(R (R Z7151 u98 98) u119 119),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z5494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z5872,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4224 u86 86),Z7332,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,(R (R Z5147 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2332,(R Z5576 u93 93),Z2332,Z2332⟩,⟨Z3321,Z6762,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4514,(R (R Z7530 u28 28) u119 119),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R (R Z5230 u86 86) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),(R Z5661 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6869,Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4778 u86 86),(R (R Z7746 u28 28) u98 98),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1817 u107 107),(R Z5304 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5739,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3759,(R Z6991 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,Z7200,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5098 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2072,(R (R Z5514 u93 93) u96 96),Z2072,Z2072⟩,⟨Z3018,(R Z6411 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R Z7415 u98 98),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),(R (R Z5594 u96 96) u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z482 90),Z4580,Z7603,(R u90 Z482 90)⟩,⟨Z1597,(R (R Z5247 u86 86) u100 100),Z1597,Z1597⟩,⟨Z2586,(R (R Z5678 u100 100) u107 107),Z2586,Z2586⟩,⟨Z3616,Z6895,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R Z4824 u93 93),(R Z7774 u98 98),(R u7 Z713 7)⟩,⟨Z1893,(R Z5426 u93 93),Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),Z5775,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3805,(R Z7043 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u20 20) u84 84),(R Z7247 u119 119),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R (R (R Z5114 u20 20) u84 84) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2126 121),(R Z5534 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4408 u93 93),(R Z7451 u28 28),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5179 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2430,(R Z5611 u96 96),Z2430,Z2430⟩,⟨Z3434,(R Z6829 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z543 u107 107),Z4674,(R Z7647 u28 28),(R Z543 u107 107)⟩,⟨(R u1 Z1672 1),(R Z5264 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R Z5695 u100 100),Z2642,Z2642⟩,⟨Z3663,Z6923,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R Z4847 u100 100),(R (R Z7817 u98 98) u119 119),(R u71 Z749 71)⟩,⟨Z1923,(R Z5444 u100 100),Z1923,Z1923⟩,⟨Z2832,(R Z5810 u107 107),Z2832,Z2832⟩,⟨Z3833,Z7077,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4177 u20 20) u84 84),(R (R Z7271 u98 98) u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2280 108),(R Z5559 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3182 62),Z6735,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4468 u96 96),Z7480,(R u7 Z343 7)⟩,⟨Z1389,(R Z5211 u86 86),Z1389,Z1389⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5641 u96 96),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z4756 u20 20) u84 84) u100 100),(R Z7710 u98 98),(R u108 Z582 108)⟩,⟨Z1732,(R (R Z5284 u86 86) u107 107),Z1732,Z1732⟩,⟨Z2672,Z5713,Z2672,Z2672⟩,⟨Z3712,Z6950,Z3712,Z3712⟩⟩,⟨⟨(R Z806 u78 78),Z4887,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R Z2899 u64 64),Z5840,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨Z3874,Z7126,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3980 u20 20) u84 84),Z7156,(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z5071 u20 20) u84 84) u86 86),Z864,Z864⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4232 u86 86),(R (R Z7354 u28 28) u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5151 u20 20) u84 84),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5582 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3333,Z6780,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),Z4530,(R Z7568 u28 28),(R u65 Z424 65)⟩,⟨Z1556,(R (R Z5234 u86 86) u93 93),Z1556,Z1556⟩,⟨(R u121 Z2548 121),(R Z5666 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6883 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z654 14),(R Z4800 u96 96),(R Z7751 u28 28),(R u14 Z654 14)⟩,⟨Z1824,(R Z5309 u86 86),Z1824,Z1824⟩,⟨Z2723,Z5746,Z2723,Z2723⟩,⟨Z3764,(R Z6996 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4131 u20 20) u84 84),(R Z7205 u28 28),(R u65 Z33 65)⟩,⟨Z969,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z969,Z969⟩,⟨(R Z2079 u100 100),(R (R Z5521 u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3022 57),Z6527,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4359,(R Z7433 u119 119),(R u7 Z310 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5167 u20 20) u84 84),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2402,(R Z5598 u96 96),Z2402,Z2402⟩,⟨Z3382,Z6807,Z3382,Z3382⟩⟩,⟨⟨Z500,(R Z4610 u107 107),Z7612,Z500⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5251 u86 86) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5682 u100 100),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3620,(R Z6900 u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z4830 u96 96),Z7788,(R u7 Z720 7)⟩,⟨Z1898,(R (R Z5431 u96 96) u100 100),Z1898,Z1898⟩,⟨(R u62 Z2780 62),Z5783,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3821,Z7053,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7252 u28 28),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),Z1082,Z1082⟩,⟨Z2154,(R Z5538 u93 93),Z2154,Z2154⟩,⟨(R (R Z3093 u28 28) u64 64),Z6719,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4420 u93 93),Z7456,(R u71 Z331 71)⟩,⟨Z1368,(R (R Z5183 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2441,(R (R Z5623 u96 96) u107 107),Z2441,Z2441⟩,⟨Z3451,Z6833,Z3451,Z3451⟩⟩,⟨⟨Z547,Z4692,(R Z7688 u28 28),Z547⟩,⟨(R u65 Z1700 65),(R Z5269 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z5699 u100 100),Z2655,Z2655⟩,⟨Z3670,Z6930,Z3670,Z3670⟩⟩,⟨⟨(R u14 Z761 14),Z4856,Z7825,(R u14 Z761 14)⟩,⟨Z1931,(R Z5448 u100 100),Z1931,Z1931⟩,⟨Z2848,Z5817,Z2848,Z2848⟩,⟨Z3841,(R Z7097 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4183 u20 20) u84 84),Z7278,Z163⟩,⟨(R u7 Z1148 7),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5563 u93 93),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3231,Z6741,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R Z4475 u100 100),(R Z7488 u119 119),(R u71 Z363 71)⟩,⟨Z1393,(R Z5217 u86 86),Z1393,Z1393⟩,⟨(R u108 Z2487 108),(R Z5646 u96 96),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3519,Z6854,Z3519,Z3519⟩⟩,⟨⟨Z589,(R (R Z4760 u20 20) u84 84),(R Z7717 u119 119),Z589⟩,⟨Z1770,(R Z5289 u86 86),Z1770,Z1770⟩,⟨Z2680,(R Z5719 u107 107),Z2680,Z2680⟩,⟨Z3718,Z6971,Z3718,Z3718⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4899,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1987 7),(R Z5474 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z5846,Z2923,Z2923⟩,⟨Z3878,(R Z7130 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u100 100),(R Z7172 u119 119),(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2053,Z5504,Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z6067,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4248 u86 86),Z7367,(R u14 Z267 14)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5155 u20 20) u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2347 u125 125),(R Z5586 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z6785 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z4544,(R (R Z7589 u28 28) u98 98),(R u65 Z431 65)⟩,⟨Z1560,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1560,Z1560⟩,⟨Z2560,(R Z5670 u100 100),Z2560,Z2560⟩,⟨Z3595,Z6887,Z3595,Z3595⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4813 u93 93) u96 96),(R Z7760 u28 28),(R u14 Z665 14)⟩,⟨Z1831,(R (R Z5418 u93 93) u96 96),Z1831,Z1831⟩,⟨Z2741,Z5750,Z2741,Z2741⟩,⟨Z3780,Z7004,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7227,(R u1 Z37 1)⟩,⟨Z1041,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R (R Z5525 u93 93) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6557 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4379 u93 93),Z7439,(R u71 Z318 71)⟩,⟨(R u90 Z1328 90),(R (R Z5171 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2412,(R Z5603 u96 96),Z2412,Z2412⟩,⟨Z3388,Z6811,Z3388,Z3388⟩⟩,⟨⟨Z515,Z4624,Z7630,Z515⟩,⟨Z1614,(R (R Z5255 u86 86) u100 100),Z1614,Z1614⟩,⟨Z2619,(R Z5686 u100 100),Z2619,Z2619⟩,⟨Z3642,Z6906,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z733 71),(R Z4838 u100 100),(R Z7798 u98 98),(R u71 Z733 71)⟩,⟨Z1903,(R Z5435 u96 96),Z1903,Z1903⟩,⟨(R u62 Z2787 62),(R Z5791 u107 107),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3825,(R Z7060 u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4163 u20 20) u84 84),Z7258,Z88⟩,⟨(R Z1100 u30 30),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u44 44),(R Z5543 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3107 108),Z6724,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4440 u96 96),(R Z7463 u98 98),(R u7 Z335 7)⟩,⟨Z1374,(R (R Z5187 u20 20) u84 84),Z1374,Z1374⟩,⟨(R Z2450 u107 107),(R Z5629 u96 96),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3458,(R Z6839 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4719,(R Z7695 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1706 u98 98),(R Z5274 u86 86),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2662 u119 119),(R Z5703 u100 100),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3689,Z6937,Z3689,Z3689⟩⟩,⟨⟨(R u14 Z773 14),(R Z4869 u107 107),Z7846,(R u14 Z773 14)⟩,⟨Z1949,(R Z5452 u100 100),Z1949,Z1949⟩,⟨Z2878,Z5825,Z2878,Z2878⟩,⟨Z3860,Z7107,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4197 u86 86) u93 93),Z7295,(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5568 u93 93),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨(R Z3235 u64 64),(R Z6747 u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4488 u100 100),Z7510,(R u71 Z367 71)⟩,⟨(R u90 Z1436 90),(R Z5221 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2507,(R Z5653 u100 100),Z2507,Z2507⟩,⟨Z3528,(R Z6860 u98 98),Z3528,Z3528⟩⟩,⟨⟨Z593,(R (R Z4764 u20 20) u84 84),(R Z7734 u28 28),Z593⟩,⟨Z1788,(R Z5294 u86 86),Z1788,Z1788⟩,⟨Z2693,Z5728,Z2693,Z2693⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z5480 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z5858,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨Z3882,Z7138,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R Z7147 u98 98),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),Z5489,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z5868,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,(R Z4215 u86 86),Z7301,Z194⟩,⟨Z1196,(R (R Z5144 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2318,(R Z5573 u93 93),Z2318,Z2318⟩,⟨(R (R Z3263 u119 119) u125 125),Z6757,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4507 u100 100),(R (R Z7523 u28 28) u98 98),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R (R Z5227 u86 86) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2524 57),(R Z5658 u100 100),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,Z6866,Z3547,Z3547⟩⟩,⟨⟨Z625,(R (R Z4772 u86 86) u100 100),(R (R Z7741 u28 28) u98 98),Z625⟩,⟨(R Z1814 u100 100),(R Z5300 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2714 u84 84),Z5734,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3756,(R Z6984 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4020,(R Z7194 u98 98),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5095 u20 20) u84 84),Z943,Z943⟩,⟨Z2064,(R (R Z5511 u93 93) u96 96),Z2064,Z2064⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6321,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4328,(R Z7401 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2360 62),(R (R Z5591 u96 96) u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,Z6791,Z3357,Z3357⟩⟩,⟨⟨(R u90 Z469 90),Z4566,(R Z7595 u28 28),(R u90 Z469 90)⟩,⟨Z1574,(R (R Z5244 u86 86) u96 96),Z1574,Z1574⟩,⟨Z2576,(R (R Z5675 u100 100) u107 107),Z2576,Z2576⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4820 u93 93),(R Z7769 u98 98),Z705⟩,⟨Z1873,(R Z5423 u93 93),Z1873,Z1873⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z5766,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3799,(R Z7030 u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7240 u98 98),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5111 u20 20) u84 84) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),(R (R Z5530 u93 93) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6647,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4400 u93 93),(R Z7446 u28 28),(R u71 Z324 71)⟩,⟨Z1358,(R (R Z5176 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2425,(R (R Z5608 u96 96) u107 107),Z2425,Z2425⟩,⟨Z3427,Z6818,Z3427,Z3427⟩⟩,⟨⟨Z525,Z4656,Z7641,Z525⟩,⟨Z1659,(R Z5261 u86 86),Z1659,Z1659⟩,⟨Z2634,(R Z5692 u100 100),Z2634,Z2634⟩,⟨Z3651,Z6917,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R Z4844 u100 100),(R Z7809 u98 98),(R u71 Z745 71)⟩,⟨Z1919,(R Z5441 u96 96),Z1919,Z1919⟩,⟨Z2827,(R Z5800 u107 107),Z2827,Z2827⟩,⟨Z3830,Z7073,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4171 u20 20) u84 84),(R Z7267 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u44 44),(R (R Z5556 u93 93) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6731,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4456 u96 96),Z7471,(R u7 Z340 7)⟩,⟨Z1384,(R (R Z5208 u86 86) u93 93),Z1384,Z1384⟩,⟨Z2463,(R Z5637 u96 96),Z2463,Z2463⟩,⟨Z3498,(R Z6846 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4753 u20 20) u84 84),(R Z7705 u98 98),(R u108 Z579 108)⟩,⟨Z1726,(R (R Z5281 u86 86) u107 107),Z1726,Z1726⟩,⟨Z2668,Z5710,Z2668,Z2668⟩,⟨Z3707,Z6944,Z3707,Z3707⟩⟩,⟨⟨Z791,Z4882,Z791,Z791⟩,⟨(R (R Z1974 u110 110) u118 118),Z5462,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2891,Z5834,Z2891,Z2891⟩,⟨Z3866,(R Z7120 u98 98),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3977 u20 20) u84 84),Z7152,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z6023,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4227 u86 86),(R Z7343 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2334,(R Z5578 u93 93),Z2334,Z2334⟩,⟨Z3322,Z6764,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R Z7531 u98 98),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5231 u86 86) u93 93),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R (R Z5663 u100 100) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6873 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4780 u86 86),(R (R (R Z7747 u28 28) u98 98) u119 119),(R (R Z650 u78 78) u93 93)⟩,⟨Z1819,(R Z5305 u86 86),Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u100 100),Z5740,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3760,(R Z6992 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4046,(R Z7201 u119 119),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5099 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2076,(R (R Z5515 u93 93) u96 96),Z2076,Z2076⟩,⟨(R u57 Z3019 57),Z6457,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,Z7416,(R u7 Z306 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z5595 u96 96) u100 100),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3375,(R Z6796 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z486 90),(R Z4590 u107 107),(R Z7605 u98 98),(R u90 Z486 90)⟩,⟨Z1598,(R (R Z5248 u86 86) u100 100),Z1598,Z1598⟩,⟨Z2590,(R (R Z5679 u100 100) u107 107),Z2590,Z2590⟩,⟨Z3617,Z6896,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),(R Z4825 u93 93),Z7777,(R u7 Z714 7)⟩,⟨Z1894,(R Z5428 u93 93),Z1894,Z1894⟩,⟨(R (R Z2771 u119 119) u125 125),Z5777,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3806,(R Z7045 u98 98),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4151 u20 20) u84 84),(R Z7248 u28 28),(R u65 Z62 65)⟩,⟨Z1077,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z5535 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u107 107),Z6716,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4411 u93 93),(R (R Z7452 u28 28) u119 119),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5180 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,(R Z5615 u96 96),Z2431,Z2431⟩,⟨Z3437,Z6830,Z3437,Z3437⟩⟩,⟨⟨(R Z544 u107 107),Z4680,(R Z7652 u98 98),(R Z544 u107 107)⟩,⟨(R u1 Z1674 1),(R Z5265 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R Z5696 u100 100),Z2643,Z2643⟩,⟨Z3665,(R Z6924 u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z4848 u100 100),Z7820,(R u71 Z751 71)⟩,⟨Z1924,(R (R Z5445 u100 100) u107 107),Z1924,Z1924⟩,⟨Z2836,(R Z5812 u107 107),Z2836,Z2836⟩,⟨Z3835,Z7080,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4179 u20 20) u84 84),Z7273,Z141⟩,⟨(R u7 Z1143 7),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2281 108),(R Z5560 u93 93),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 Z3191 62),Z6737,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4470 u100 100),Z7481,(R u7 Z344 7)⟩,⟨Z1390,(R Z5214 u86 86),Z1390,Z1390⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5642 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4757 u20 20) u84 84),Z7712,(R u108 Z585 108)⟩,⟨Z1734,(R Z5285 u86 86),Z1734,Z1734⟩,⟨Z2674,Z5714,Z2674,Z2674⟩,⟨Z3713,Z6957,Z3713,Z3713⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4888,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),Z5468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2900 u64 64),Z5841,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3875,(R Z7127 u119 119),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3983 u86 86),(R Z7157 u119 119),(R u1 Z17 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5072 u20 20) u84 84) u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2046,Z5500,Z2046,Z2046⟩,⟨(R u57 Z2948 57),Z6043,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4236 u86 86),(R Z7355 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5152 u20 20) u84 84),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5583 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3335,Z6782,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),Z4532,(R Z7578 u28 28),(R u65 Z427 65)⟩,⟨Z1557,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1557,Z1557⟩,⟨(R u121 Z2550 121),(R Z5667 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩,⟨⟨(R u14 Z656 14),(R Z4801 u100 100),(R Z7752 u28 28),(R u14 Z656 14)⟩,⟨Z1825,(R Z5310 u86 86),Z1825,Z1825⟩,⟨Z2726,Z5747,Z2726,Z2726⟩,⟨Z3775,(R Z6999 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4132 u20 20) u84 84),(R Z7207 u98 98),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),Z1023,Z1023⟩,⟨(R Z2081 u100 100),(R (R Z5522 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3029 57),(R Z6533 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4360,(R Z7434 u28 28),(R u7 Z315 7)⟩,⟨(R u90 Z1322 90),(R (R Z5168 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2404,(R (R Z5599 u96 96) u107 107),Z2404,Z2404⟩,⟨Z3384,(R Z6808 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4614 u107 107),Z7613,Z503⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5252 u86 86) u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z5683 u100 100),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3632,Z6902,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R Z4832 u96 96),Z7789,(R u7 Z722 7)⟩,⟨Z1899,(R Z5432 u96 96),Z1899,Z1899⟩,⟨(R u62 Z2781 62),Z5784,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3822,Z7056,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4158 u20 20) u84 84),(R Z7254 u28 28),(R u65 Z67 65)⟩,⟨Z1083,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1083,Z1083⟩,⟨(R Z2157 u44 44),(R Z5539 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6720,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4422 u96 96) u100 100),Z7458,(R u71 Z332 71)⟩,⟨Z1369,(R (R Z5184 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2443,(R (R Z5624 u96 96) u107 107),Z2443,Z2443⟩,⟨Z3452,Z6834,Z3452,Z3452⟩⟩,⟨⟨Z548,Z4706,(R (R Z7689 u28 28) u98 98),Z548⟩,⟨(R u65 Z1701 65),(R Z5270 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z5700 u100 100),Z2659,Z2659⟩,⟨Z3672,Z6934,Z3672,Z3672⟩⟩,⟨⟨(R u14 Z770 14),Z4857,Z7830,(R u14 Z770 14)⟩,⟨Z1937,(R Z5449 u100 100),Z1937,Z1937⟩,⟨Z2849,Z5818,Z2849,Z2849⟩,⟨Z3854,(R Z7099 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4184 u20 20) u84 84),Z7285,(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z5564 u93 93),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨(R Z3232 u64 64),Z6743,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4478 u100 100) u107 107),(R Z7491 u28 28),(R u71 Z364 71)⟩,⟨(R u90 Z1423 90),(R Z5218 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2489,(R Z5648 u96 96),Z2489,Z2489⟩,⟨Z3521,(R Z6855 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4761 u20 20) u84 84),Z7724,(R u108 Z590 108)⟩,⟨Z1773,(R Z5290 u86 86),Z1773,Z1773⟩,⟨Z2683,(R Z5722 u107 107),Z2683,Z2683⟩,⟨Z3719,(R Z6972 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z811,Z4901,Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z5475 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),Z5852,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩,⟨Z3879,(R Z7132 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4003 u100 100),(R Z7178 u28 28),(R u65 Z21 65)⟩,⟨Z932,(R (R Z5091 u20 20) u84 84),Z932,Z932⟩,⟨Z2054,Z5506,Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z6193 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4251 u86 86),Z7368,Z270⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5156 u20 20) u84 84),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2351 62),(R (R Z5587 u96 96) u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,Z6786,Z3351,Z3351⟩⟩,⟨⟨Z436,Z4548,(R Z7590 u28 28),Z436⟩,⟨Z1562,(R (R Z5240 u86 86) u96 96),Z1562,Z1562⟩,⟨Z2561,(R Z5671 u100 100),Z2561,Z2561⟩,⟨Z3596,Z6888,Z3596,Z3596⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4814 u93 93) u100 100),(R Z7761 u28 28),(R u14 Z667 14)⟩,⟨Z1834,(R (R Z5419 u93 93) u100 100),Z1834,Z1834⟩,⟨Z2743,Z5752,Z2743,Z2743⟩,⟨Z3782,(R Z7009 u98 98),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4137 u20 20) u84 84) u96 96),(R Z7230 u98 98),(R u1 Z38 1)⟩,⟨Z1044,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R Z5526 u93 93) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6563 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4380 u93 93),Z7442,(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5172 u20 20) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2413,(R Z5604 u96 96),Z2413,Z2413⟩,⟨Z3390,Z6812,Z3390,Z3390⟩⟩,⟨⟨Z517,Z4628,(R Z7633 u28 28),Z517⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5256 u86 86) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z5687 u100 100),Z2620,Z2620⟩,⟨Z3644,(R Z6909 u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4840 u100 100) u107 107),(R Z7800 u98 98),(R u71 Z736 71)⟩,⟨Z1905,(R Z5436 u96 96),Z1905,Z1905⟩,⟨(R u62 Z2789 62),(R Z5793 u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3826,Z7061,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u20 20) u84 84),Z7260,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2166 108),(R Z5544 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),Z6725,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4444 u96 96),(R Z7465 u98 98),(R u7 Z336 7)⟩,⟨Z1375,(R (R Z5188 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2451,(R Z5630 u96 96),Z2451,Z2451⟩,⟨Z3469,(R (R Z6840 u28 28) u98 98),Z3469,Z3469⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4720,(R (R Z7696 u28 28) u119 119),(R (R Z571 u28 28) u44 44)⟩,⟨Z1715,(R Z5275 u86 86),Z1715,Z1715⟩,⟨(R Z2664 u119 119),(R Z5705 u100 100),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3690,(R Z6938 u98 98),Z3690,Z3690⟩⟩,⟨⟨(R u14 Z774 14),(R Z4874 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1950,(R Z5453 u100 100),Z1950,Z1950⟩,⟨Z2882,Z5826,Z2882,Z2882⟩,⟨Z3861,(R Z7110 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4199 u86 86) u93 93),(R Z7297 u28 28),(R Z189 u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5569 u93 93),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6749,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4490 u100 100),(R Z7512 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5222 u86 86) u93 93) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2509 57),(R (R Z5654 u100 100) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6861 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z599,(R (R Z4765 u20 20) u84 84),(R Z7736 u28 28),Z599⟩,⟨Z1790,(R Z5295 u86 86),Z1790,Z1790⟩,⟨Z2694,Z5729,Z2694,Z2694⟩,⟨Z3737,Z6980,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1996 7),Z5481,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z5860,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z3883,Z7142,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37600 ok37600)
