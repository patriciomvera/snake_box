import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39291 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522875) (lf 7969930269934786052116) (lf 286725)) (node (lf 15235063971) (lf 1026940571136852058) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150422829054728552500) (lf 15235375299) (lf 15235375299)) (node (lf 14832836817) (lf 1103492968507588616) (lf 14832836817) (lf 14832836817))) (node (node (lf 79174032212100) (lf 3408231) (lf 6272631660065350516762) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 981870486714122268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 119852807815222) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644882660) (lf 6789095448238279049224) (lf 16644882660) (lf 16644882660))) (node (node (lf 1450129) (lf 9328721960) (lf 7305703377987562766374) (lf 1450129)) (node (lf 106114751766673) (lf 126450682740776) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 1026926274868215872) (lf 14027448525) (lf 14027448525)) (node (lf 1108019663920054450) (lf 7969930263337716285448) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437539397651) (lf 9329049654) (lf 8781532985775163473976) (lf 32437539397651)) (node (lf 136902151184565) (lf 8043591158634331406380) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973401685) (lf 128650377510984) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 7674755338759085572108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3211591) (lf 6272631657866327261206) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 85765531172892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 98963563282484) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 1103492971191943216) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 7674674281662374150170) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 8412679153700431380508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 1053958868151468086) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458690250) (lf 8781388844198808289288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7748434236364146507923) (lf 9329049640) (lf 7453376409769309945894) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1053947873035026472) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8043744303020015894674) (lf 8043744292016778559552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 7969660049559096819724) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 1053947874981527616) (lf 7969903271426765963326) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 7896071249239915102252) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 9150639015030982262860) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 7969669061156398088212) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 6789167513528898502678) (lf 4630618117)) (node (lf 56628540153895) (lf 7527046286976412385308) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 963869283820683316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933))) (node (node (lf 385031) (lf 3416479) (lf 7010528450110397169700) (lf 385031)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 128650377510966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 7969759126551875895304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519248530) (lf 1116987274916986924) (lf 7453376411968333201450) (lf 954862087519248530)) (node (lf 34638441930791) (lf 1053954470104891432) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1116998268758130752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510730462) (lf 6272586616372495335436) (lf 16510730462) (lf 16510730462))) (node (node (lf 990878240020267148) (lf 7516782603) (lf 8781587036667273412678) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 8043699245025388494892) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 1117009263874408532) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 7305658332095684329492) (lf 3408169) (lf 3408169)))) (node (node (node (lf 188423) (lf 3473755) (lf 7969849206241004863510) (lf 188423)) (node (lf 31339370061863) (lf 963856087936057372) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 864793387331960886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695919) (lf 918820095219302428) (lf 8191183121224739258404) (lf 1695919)) (node (lf 12819226795) (lf 954862082686615592) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 9150503897146556252218) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453340364479616499720) (lf 974931) (lf 974931))) (node (node (lf 3825393685) (lf 102263909990454) (lf 7453367408067613327408) (lf 3825393685)) (node (lf 66524279136309) (lf 1035947767908483112) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 981902372551442504) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 963886877818667092) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 9150620983040286703660) (lf 12953526449) (lf 12953526449)) (node (lf 14967070927) (lf 1053962167089184858) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7969822183543728963604) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 6051225692985136201750) (lf 286731)) (node (lf 12013887651) (lf 1117012563684425818) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 8043645206227906461748) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060556402896) (lf 1103463281961631756) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 1138699) (lf 3391851) (lf 6272640667264605274138) (lf 1138699)) (node (lf 102816082649251) (lf 85769423749148) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058123378647646346) (lf 7516782646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076801099) (lf 7674539163777948139528) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 117656804573224) (lf 7231952430489609371686) (lf 1543675923)) (node (lf 864788446912544912) (lf 102259413696552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1116998268757803072) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 918836587893719098) (lf 8191246182614638837816) (lf 85232590957989897410068490)) (node (lf 16644513972) (lf 954857684640120876) (lf 16644513972) (lf 16644513972)) (node (lf 66526426865737) (lf 8043735291414593568844) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7305649325995941199894) (lf 1597579)) (node (lf 99517413499013) (lf 918820090991149084) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 918833287546896436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 1103500669115629636) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 3506547) (lf 7453376403172240179226) (lf 95117487743109)) (node (lf 130304007577771) (lf 981870488190664732) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 1026938369496236086) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071985919098699946) (lf 7010510420318724866056) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5704491029) (lf 94567328563244) (lf 7969903258232626429990) (lf 5704491029)) (node (lf 1387139475112869908) (lf 116553870278696) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 963875880890449984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130777) (lf 6051207673089068548108) (lf 16712130777) (lf 16712130777))) (node (node (lf 156132597514252) (lf 1116998270033264704) (lf 7674737355146901635140) (lf 156132597514252)) (node (lf 104466155454618) (lf 864785693971841068) (lf 104466155454618) (lf 104466155454618)) (node (lf 121510733373595) (lf 8486466160781729382484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 7453178241490100633620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 6789194535126662774806) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 774704905331245084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 8634058110177997701172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074083391570215076) (lf 7969624018563054534664) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 9060139019) (lf 6789194542823244169252) (lf 1187975)) (node (lf 7449485359) (lf 954857684640038952) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 7896071256936496496698) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 7305703361494888349704) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 98965106786356) (lf 7969903260431649685546) (lf 1237015)) (node (lf 34638307581975) (lf 981901273039798312) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1026932871938015304) (lf 52232775720983) (lf 52232775720983)) (node (lf 135255903944894) (lf 7453178237092054122508) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6375596059) (lf 954875280248963148) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 954857686519414828) (lf 12953575611) (lf 12953575611)) (node (lf 1810589) (lf 9150566962934502342742) (lf 1810589) (lf 1810589)) (node (lf 3195179) (lf 8191102047635353419796) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3244383) (lf 7969876227838769135638) (lf 1237127)) (node (lf 26940786647049) (lf 1116978477548355612) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460469257547055112) (lf 102262098051126) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 6051207670890045292552) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 981870490002604060) (lf 7969876235535350530084) (lf 3288473613)) (node (lf 16040583343) (lf 1035926877187244072) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 8412679170193105797178) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7674728314962298044424) (lf 679987) (lf 679987))) (node (node (lf 5973155863) (lf 112159514787894) (lf 7674737344151785357360) (lf 5973155863)) (node (lf 3825655849) (lf 1053967664244621352) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 117655261069384) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529))) (node (node (lf 12953297041) (lf 116557293158484) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 864790088797044788) (lf 5033730115) (lf 5033730115)) (node (lf 1826975) (lf 9150621013826612281444) (lf 1826975) (lf 1826975)) (node (lf 3473717) (lf 7305793440084505690132) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 6789095455934860443670) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1117019160754192486) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 9150449850652492824628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806307) (lf 1103490770423824406) (lf 6778806307) (lf 6778806307))) (node (node (lf 614411) (lf 3539307) (lf 6494019610548032061466) (lf 614411)) (node (lf 8633913990596238000266) (lf 918820093407363100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1026932871938015286) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 6493992579054663139336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403094675) (lf 125353654517800) (lf 7969822193439333613606) (lf 10403094675)) (node (lf 3691421747) (lf 1053944574500093992) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 9150503900445091135552) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 102263910432826) (lf 7969930289725995352120) (lf 120407060603027)) (node (lf 34638576115755) (lf 94565516623916) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 8412679180088710447180) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 6272568606372032331796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 1026906483658653724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 43435608825923) (lf 8486457135990288580660) (lf 43435608825923) (lf 43435608825923)) (node (lf 195719848542244) (lf 1103496271471706186) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 8781559990880253329434) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 9150611967044938924060) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1026940568519524406) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 7674593206973476683784) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 954857688331354156) (lf 7453277332776530870314) (lf 117108525670547)) (node (lf 101716973740197) (lf 126450682888232) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330785941) (lf 981890279399964736) (lf 121510330785941) (lf 121510330785941)) (node (lf 1121531563521802424) (lf 6789077436038792790028) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537361549) (lf 116557561364552) (lf 7969930296323065118788) (lf 10537361549)) (node (lf 1564735) (lf 963864884029227052) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8412697198885266473044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 6493992585651732906004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 7231952421693516349462) (lf 11074117765)) (node (lf 95668720124038) (lf 8412526031313100505116) (lf 95668720124038) (lf 95668720124038)) (node (lf 8486466157489704943750) (lf 1026919678603984948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780391) (lf 6124985639985762959368) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302667) (lf 85771235426332) (lf 7453277329477995986980) (lf 1302667)) (node (lf 4228243495) (lf 1035922479140667432) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 954865381221662778) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 7010591485112017682440) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 963869285632622644) (lf 7231952435987167510576) (lf 5838725143)) (node (lf 93696104730989123407855638) (lf 1117009263874179112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1117004865827602504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 6272640659568023879692) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 981896878281670732) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 8486466138791496826924) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 6789194534027151147028) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2751537157) (lf 3514795) (lf 8191246163922941165590) (lf 2751537157)) (node (lf 10920724715757726105608) (lf 864776895194464284) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 58829979623499) (lf 963875879145439286) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 6789077433839769534472) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 7674755351953225105444) (lf 5436219409)) (node (lf 35737416605737) (lf 102258474139688) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434573) (lf 9150566947541339553850) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 7674737322161552801800) (lf 2007251) (lf 2007251))) (node (node (lf 5973155849) (lf 117657073008694) (lf 8191264192615101841456) (lf 5973155849)) (node (lf 4362543157) (lf 1117019159478976552) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1053962166686400584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 7969822179145682452492) (lf 3178765) (lf 3178765))) (node (node (lf 105563720745104) (lf 981902375839809622) (lf 105563720745104) (lf 105563720745104)) (node (lf 13356277955) (lf 981883680853508148) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 1117019159479058534) (lf 14967038159) (lf 14967038159)) (node (lf 3408183) (lf 7453376399873705295892) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7674539171474529533974) (lf 1335429)) (node (lf 55528894308389) (lf 136348502524016) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 981883680853655604) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1103483074916057126) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3309935) (lf 8781415875692177211418) (lf 1663115)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 963886874261880886) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130307900137643) (lf 7305649318299359805448) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013723795) (lf 128652189450280) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 12148170915) (lf 954868679756480552) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8486457142587358347328) (lf 14430134467) (lf 14430134467)) (node (lf 2040055) (lf 7231790286609372577804) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 954868683179196480) (lf 7453367415764194721854) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 7896044227642150830124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221012) (lf 9150566957436944203852) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195163) (lf 7231799298206673846292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 7453232285785140805654) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1116978477548240924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8043744285419708792884) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676963) (lf 6051162634893771505672) (lf 15906676963) (lf 15906676963))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 7305658340891777351716) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 9150638988642703196188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 1117012562409111606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 1026915282100977708) (lf 7969822195638356869162) (lf 117110136348821)) (node (lf 1098979476296319140) (lf 954875276826345512) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330671253) (lf 9150611986836148224064) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376496348) (lf 7674521151578461880332) (lf 16376496348) (lf 16376496348))) (node (node (lf 10537312397) (lf 126452897726536) (lf 7969903275824812474438) (lf 10537312397)) (node (lf 34638576148527) (lf 1053936877918814252) (lf 34638576148527) (lf 34638576148527)) (node (lf 990912328639266970) (lf 9150566961834990714964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 7969732111551181389844) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 7969822184643240591382) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9150395794262824747036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 9150620987438333214772) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012120989734) (lf 7010429355525432049672) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433735) (lf 85771235541020) (lf 7305739405685070168100) (lf 1433735)) (node (lf 11879702695) (lf 98959670804520) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1035930175722291258) (lf 14027448523) (lf 14027448523)) (node (lf 7584211025) (lf 7674674271766769500168) (lf 7584211025) (lf 7584211025))) (node (node (lf 963857191810515078) (lf 98965107114036) (lf 8781478938181588418608) (lf 963857191810515078)) (node (lf 1515577) (lf 1053959967663112232) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1035944469373550664) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 6494019602851450667020) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 112159246647372) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047669808) (lf 981879284283686956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1576312102422429726) (lf 9150639020528540401750) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522861) (lf 7969786154746709934100) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4899282953) (lf 3457381) (lf 8191264178321450680342) (lf 4899282953)) (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1116998268757737526) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711999717) (lf 7453160220494521352200) (lf 16711999717) (lf 16711999717))) (node (node (lf 14026940557) (lf 9328574504) (lf 6494019617145101828134) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 116553870131240) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 918839882200711232) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7674755336560062316552) (lf 2023603) (lf 2023603))) (node (node (lf 1261056277933637640) (lf 126452897726518) (lf 7453367412465659838520) (lf 1261056277933637640)) (node (lf 4362543145) (lf 810742494550982700) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 125351842578504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7969876222341210996748) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 117656804786262) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1116991671687888948) (lf 13624729795) (lf 13624729795)) (node (lf 1827037) (lf 1103473177297993736) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3162431) (lf 8191291198819703324692) (lf 548869)) (node (lf 11476983971) (lf 1053962168901124186) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 864790089333997620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810649) (lf 1103496267042521096) (lf 1810649) (lf 1810649))) (node (node (lf 9195012228) (lf 3457383) (lf 6493992588950267789338) (lf 9195012228)) (node (lf 129204361732267) (lf 1026906483658915868) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 125351037042742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2031846) (lf 7231817306008113594376) (lf 2031846) (lf 2031846))) (node (node (lf 1712273) (lf 112159514787880) (lf 7453277330577507614758) (lf 1712273)) (node (lf 864788446912544912) (lf 128649974431784) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027432081) (lf 1035933474257174592) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 8191291192222633558024) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 136348502523958) (lf 7453376419664914595896) (lf 50031738724379)) (node (lf 12886417588) (lf 810742498443296812) (lf 12886417588) (lf 12886417588)) (node (lf 66526426882121) (lf 1117021358502264904) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 7969903243938975268876) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3227975) (lf 6493992586751244533782) (lf 1597575)) (node (lf 99517413499043) (lf 837755296490520604) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839618) (lf 1116991671688036404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007363) (lf 1103492971728814136) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 8191183115727181119514) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 8486466129995403804700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 116555749425206) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458690218) (lf 6272640657369000624136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1220629) (lf 136348502523944) (lf 7674737338654227218470) (lf 1220629)) (node (lf 1482805) (lf 105560632983592) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8412679173491640680512) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8191020978444014092300) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1053947875249963072) (lf 8191264200311683235902) (lf 1286173)) (node (lf 105015911211163) (lf 8043645201829859950636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1117004865827897420) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 8781325800401094754324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 7305676347593705472022) (lf 2483200005)) (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 9150548929844295155764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901))) (node (node (lf 385055) (lf 3383707) (lf 7453250307880231714852) (lf 385055)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1117021358502264886) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 6789194527430081380360) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 954862087049461892) (lf 98965375074356) (lf 7674737340853250474026) (lf 954862087049461892)) (node (lf 34638441930775) (lf 112157702848552) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834291348) (lf 954875276826345544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16510730430) (lf 6493947545257412608012) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302559) (lf 9329049672) (lf 8191327255104513048646) (lf 1302559)) (node (lf 11732412989545260630046) (lf 8633995055385167888428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 8412697199984778100822) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 7453232284685629177876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3490139) (lf 7305793441184017317910) (lf 319495)) (node (lf 26940786663433) (lf 1026906483658768412) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 102259413696566) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581133446) (lf 954848891969896476) (lf 7453340379872779288612) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 963869282075574312) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 7896161328929044070458) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7969849198544423469064) (lf 974899) (lf 974899))) (node (node (lf 5972877333) (lf 105562176487478) (lf 7674728336952530599984) (lf 5972877333)) (node (lf 35737953558569) (lf 1053962166686400552) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976631495) (lf 1026938369496236104) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 981901276328181844) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 1053936878321745964) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827035) (lf 9150639022727563657306) (lf 1827035) (lf 1827035)) (node (lf 3375413) (lf 7305766418486741418004) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 6125012669280108625942) (lf 548875)) (node (lf 15235113123) (lf 125353654616164) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 8486367063997741006900) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1103483073708097556) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 3441003) (lf 6789149501329412243482) (lf 106507)) (node (lf 6862972516324592599178) (lf 1116978477548503068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 136347495497782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 7969687068957837836296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 117657073008680) (lf 7305739406784581795878) (lf 1812111379)) (node (lf 105564995960976) (lf 954865381221548072) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 7822338327135587500096) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 7674755362948341383224) (lf 102815008792731)) (node (lf 16644571321) (lf 963864884029079596) (lf 16644571321) (lf 16644571321)) (node (lf 5973385289) (lf 8634031101774372962380) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 5682272796012252938260) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3408201) (lf 7453223278585886048278) (lf 1335443)) (node (lf 125906229502117) (lf 954848888546983964) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150503893848021368884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 1103496271203270726) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3539315) (lf 7674755346455666966554) (lf 95118293082253)) (node (lf 130303739125925) (lf 9150566931048665137180) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 1035945568885194806) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726117) (lf 7231871349203642138632) (lf 15906726117) (lf 15906726117))) (node (node (lf 5704687637) (lf 864785695515344940) (lf 8191264187117543702566) (lf 5704687637)) (node (lf 11363446580124630417428) (lf 117653516124200) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 9150548936441364922432) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130745) (lf 6124994649384040972300) (lf 16712130745) (lf 16712130745))) (node (node (lf 1279038238836817932) (lf 112159246352456) (lf 7969885260326791331908) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 9150449846254446313516) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 8634040113371674230868) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7674539170375017906196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 7305703369191469744150) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 9150359765465805717532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 981883682330198068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 117656804573195) (lf 7010555471708161441828) (lf 1302673)) (node (lf 3154468903) (lf 963864884028997672) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 864793390553235514) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7453277314084833198088) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3691175955) (lf 98965375221812) (lf 8191264189316566958122) (lf 3691175955)) (node (lf 65425170161703) (lf 1026937269984591912) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 1035940071326974024) (lf 48934106488855) (lf 48934106488855)) (node (lf 991345) (lf 7010501415318493364236) (lf 991345) (lf 991345))) (node (node (lf 4228112407) (lf 954875280517398604) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 9150539918246993887276) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 8486529212276024311894) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 6494019607249497178132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7453376400973216923670) (lf 1368199)) (node (lf 31338833158153) (lf 837755297430192156) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460473106039078920) (lf 1116994970222805046) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 7453376408669798318116) (lf 5435957261)) (node (lf 1450033) (lf 1053941275965161512) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 8486466146488078221370) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 7969876220142187741192) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825377289) (lf 116557292929078) (lf 7969885249331675054128) (lf 3825377289)) (node (lf 66524279136297) (lf 125351842578472) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068439) (lf 1117010363385823304) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7305739392490930634764) (lf 3227913) (lf 3227913))) (node (node (lf 1286289) (lf 116557561593940) (lf 1286289) (lf 1286289)) (node (lf 5033746499) (lf 98960878780468) (lf 5033746499) (lf 5033746499)) (node (lf 14967070935) (lf 9150639028225121796196) (lf 14967070935) (lf 14967070935)) (node (lf 3506485) (lf 7453367392674450538516) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7231817313704694988822) (lf 1106053)) (node (lf 55528894275619) (lf 128651921064042) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 918833285130944564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1103492969447112726) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155211) (lf 3162479) (lf 6789167515727921758234) (lf 1155211)) (node (lf 8633913991695749628042) (lf 9150503880653881835548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1035940071326974006) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 6789140484234552836104) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 126452897726504) (lf 8191183122324250886182) (lf 12013707411)) (node (lf 3959857203) (lf 102262098051112) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 7896161332227578953792) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 1116994971498381370) (lf 8191291218610912624696) (lf 120409073885339)) (node (lf 34638576050203) (lf 1116987273641377836) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 8486466156383682871372) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490073) (lf 6493929535256949604372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3244363) (lf 6789149499130388987926) (lf 1089541)) (node (lf 1026919682631049378) (lf 1035913683047612444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56629748359235) (lf 8634031088580233429044) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603336999258325028) (lf 1103500669920936016) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 6272640672762163413028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1035913683719208988) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 1035947767908483126) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7969741112153366380552) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 963864887317676076) (lf 7969786166841337839658) (lf 117110136283283)) (node (lf 101716973740181) (lf 128649974579240) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 9150566950839874437184) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 7231799293808627335180) (lf 2007277) (lf 2007277))) (node (node (lf 14832345243) (lf 117656804573256) (lf 8191291225207982391364) (lf 14832345243)) (node (lf 35738356244535) (lf 981879282807144492) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867210) (lf 8486484175180238897236) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 7305649324896429572116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7305739397988488773654) (lf 13221601413)) (node (lf 1035923583015338118) (lf 8486313007608072929308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 9150611980239078457396) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 6272559592575707807752) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 774704907143184412) (lf 7674638258362913259556) (lf 1433739)) (node (lf 7449468967) (lf 1053936877918584872) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 963872580610621498) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 981883684142137396) (lf 7305739412282139934768) (lf 5838921751)) (node (lf 93696104703966975552176150) (lf 981902372551442472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 963886874261880904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 6494001588452941152268) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 1026932874287022156) (lf 1302679) (lf 1302679)) (node (lf 864796144299262110) (lf 8634040091381441675308) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909938767) (lf 1035945569556414550) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 7305703368091958116372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899020805) (lf 3375461) (lf 8781541974282720559126) (lf 4899020805)) (node (lf 10920724719606218145800) (lf 7896071240443822080028) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 58829979607107) (lf 981890277923356726) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143297191) (lf 7010438362724686807048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 98965375057960) (lf 7969903257133114802212) (lf 9731940489)) (node (lf 62125695672361) (lf 105557411676200) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 9150620990736868098106) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683465875464) (lf 119856096297014) (lf 7969930285327948841008) (lf 1261038683465875464)) (node (lf 66524816023605) (lf 128650377510952) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 119854284357704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7453340366678639755276) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1026938371845161046) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1026919677798301748) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 1117021358502314090) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 7674737328758622568468) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7969687076654419230742) (lf 1597573)) (node (lf 55528894341157) (lf 136348770959472) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1026919677798449204) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 1103492970520854566) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3342703) (lf 7453277323980437848090) (lf 1155085)) (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 981901273039798326) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 7453223270889304653832) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 7516520455) (lf 7453367402570055188518) (lf 14161207443)) (node (lf 12148170899) (lf 963875879145439272) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8634031095177303195712) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 963875882433953856) (lf 7453376422963449479230) (lf 8043492070650799079562)) (node (lf 1414164371814563866) (lf 9150422824656682041388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 8634103159368411021388) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7305586274501646270484) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7674593214670058078230) (lf 4630585349)) (node (lf 1026919682631049348) (lf 6641602571436743295004) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834057990211) (lf 8412679166894570913844) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789637) (lf 6272523563778688778248) (lf 15369789637) (lf 15369789637))) (node (node (lf 253969) (lf 3539321) (lf 7453232293481722200100) (lf 253969)) (node (lf 1062946280693907596) (lf 1116978477548830748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 1117018059967332406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929895) (lf 7305676339897124077576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 94567060602924) (lf 7453340383171314171946) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 963882476215304232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 9150620994035402981440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577847519) (lf 7969669056758351577100) (lf 16577847519) (lf 16577847519))) (node (node (lf 14832345237) (lf 128651921014856) (lf 8191264204709729747014) (lf 14832345237)) (node (lf 34638576148511) (lf 94565516771372) (lf 34638576148511) (lf 34638576148511)) (node (lf 999919527894007962) (lf 9150621005030519259220) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 6494001592850987663380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 8191183113528157863958) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 837755296490635292) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 1053941276368257076) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 7231790284410349322248) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695879) (lf 837755301926486044) (lf 7453313358275015016484) (lf 1695879)) (node (lf 12819243183) (lf 864790088797028392) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 1053944574500208698) (lf 14027448519) (lf 14027448519)) (node (lf 7584210993) (lf 7969822176946659196936) (lf 7584210993) (lf 7584210993))) (node (node (lf 117657878806662) (lf 98965375549492) (lf 7305766433879904206896) (lf 117657878806662)) (node (lf 35737953558581) (lf 117655261069352) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 1053958868151468104) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 6789167508031340363788) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 112159515082828) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 9150566939844758159404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312102153994270) (lf 1117010363386036310) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3178801) (lf 7305739396888977145876) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3506533) (lf 8781559988681230073878) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 918820090991411228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 112155286896694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16644882660) (lf 7674521149379438624776) (lf 16644882660) (lf 16644882660))) (node (node (lf 1187977) (lf 102263909990440) (lf 6789167522324991524902) (lf 1187977)) (node (lf 91882494582086001678942224) (lf 117653515976744) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 954868679756546112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7969903241739952013320) (lf 1859795) (lf 1859795))) (node (node (lf 1261056277933621256) (lf 128651921014838) (lf 7674728341350577111096) (lf 1261056277933621256)) (node (lf 66524816023593) (lf 810742495758942252) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 1117018059967332424) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 117657073221718) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 837768491569725492) (lf 14161600707) (lf 14161600707)) (node (lf 14967054545) (lf 1103483072902791176) (lf 14967054545) (lf 14967054545)) (node (lf 3440955) (lf 7969903248337021779988) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286727) (lf 3211583) (lf 8191327227616722354196) (lf 286727)) (node (lf 12013854883) (lf 119855828041818) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 1103500665089097736) (lf 1810641) (lf 1810641))) (node (node (lf 9664798854) (lf 3539303) (lf 7010501423015074758682) (lf 9664798854)) (node (lf 102815948431523) (lf 1035913683047874588) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 126450682888246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2031844) (lf 7305604282303086018568) (lf 2031844) (lf 2031844))) (node (node (lf 14027202705) (lf 116557292929064) (lf 7969786164642314584102) (lf 14027202705)) (node (lf 105564995961004) (lf 7516635176) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912791199888) (lf 1053947873035092032) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007269) (lf 8191327221019652587528) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 136348770959414) (lf 7674737348549831868472) (lf 85231410240267290920763402)) (node (lf 136352328261812) (lf 9150395803058917769260) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973401673) (lf 136347495825480) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 8191264172823892541452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3260743) (lf 6789140491931134230550) (lf 1204363)) (node (lf 125905692565667) (lf 864776894657396764) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 7822338320538517733428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 1103492972131467326) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 7453340374375221149722) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 963856089681149980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 1117009263874179126) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458493610) (lf 6494001586253917896712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1946329107) (lf 136348770959400) (lf 7969885243834116915238) (lf 1946329107)) (node (lf 31339638464533) (lf 1116998268757737512) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 8486466149786613104704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 105562445316160) (lf 8781560010671462629438) (lf 15944730714125)) (node (lf 102816351084699) (lf 8412580083304722071596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 8043744303011894837332) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 7453250300183650320406) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 7895981168451274506268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 8412697181293080428596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 7453115184498247565320) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 9328459783) (lf 7969759141945038684196) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 94562832187432) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 136347495825462) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 7010555456314998652936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957683957892) (lf 837768496066019380) (lf 7969885246033140170794) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 1117004865827602472) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 963882476215304264) (lf 1761367) (lf 1761367)) (node (lf 16510599358) (lf 6789095450437302304780) (lf 16510599358) (lf 16510599358))) (node (node (lf 2080595991) (lf 136348502523976) (lf 7969930299621600002122) (lf 2080595991)) (node (lf 106115691405487) (lf 9150503889449974857772) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 8486484176279750525014) (lf 1810645) (lf 1810645)) (node (lf 3522857) (lf 7674593213570546450452) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3539291) (lf 7453367393773962166294) (lf 581639)) (node (lf 31338833174537) (lf 1053928081825644572) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 954865381221548086) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 8191020976244990836744) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 954848892238331932) (lf 7305793448880598712356) (lf 1187857)) (node (lf 12819226791) (lf 981883680853491752) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 954865383100809274) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7305793433487435923464) (lf 811091) (lf 811091))) (node (node (lf 3825393673) (lf 9060286518) (lf 7969876242132420296752) (lf 3825393673)) (node (lf 4362543159) (lf 119854284357672) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 1035945568885194824) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707))) (node (node (lf 1302685) (lf 1026937272333533268) (lf 1302685) (lf 1302685)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1117012562409291866) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 7453340371076686266388) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 6272586621870053474326) (lf 286739)) (node (lf 8338730055520019054755) (lf 1117018061242564708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8633941016587685855284) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3457387) (lf 7453232287984164061210) (lf 221195)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 954875276826345526) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 6125057697579801018376) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 119856096297000) (lf 7453313359374526644262) (lf 1812127763)) (node (lf 105564995944592) (lf 963872580610506792) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 7896125303430559924288) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 963872584167505978) (lf 7969903268128231079992) (lf 120407194837147)) (node (lf 136352328261812) (lf 981879282806997036) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901717) (lf 954875278705459276) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3457353) (lf 7674584207470803320854) (lf 1597587)) (node (lf 125905692565637) (lf 963856087935942684) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 8043735278220454035508) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3252619) (lf 7969903251635556663322) (lf 112711552868493)) (node (lf 130303739125901) (lf 8634103132980131954716) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 1053959967663112246) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 7305658325498614562824) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801187861) (lf 94567060275244) (lf 7969930279830390702118) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 119852807815208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 8412697187890150195264) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 6272568601973985820684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 156132597465100) (lf 112159514787912) (lf 8191246189211708604484) (lf 156132597465100)) (node (lf 102816283967642) (lf 918828887084433452) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066907) (lf 963886876006727764) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 6125057704176870785044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 7453277321781414592534) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 810733698457960476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 9150566944242804670516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808365607) (lf 5682263782215928414216) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 85764591550471) (lf 7231916400593078714404) (lf 1433745)) (node (lf 4228243499) (lf 981879282806915112) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 9150449853951027707962) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 7674638242969750470664) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838659603) (lf 954862086109429812) (lf 8781559999676346351658) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 1053958868151468072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 1053954470104891464) (lf 52232641372183) (lf 52232641372183)) (node (lf 991297) (lf 7453223273088327909388) (lf 991297) (lf 991297))) (node (node (lf 6375596055) (lf 963882479503720524) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 8043744281021662281772) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 8634103164865969160278) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7453250299084138692628) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7674737329858134196246) (lf 1630343)) (node (lf 31339370061833) (lf 837755300114546716) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 105557948629046) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 6272568599774962565128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 1053928084040663068) (lf 7674737337554715590692) (lf 3288473609)) (node (lf 26941189365801) (lf 98963563118632) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 963872582355566650) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 8191237149027105013768) (lf 2023669) (lf 2023669))) (node (node (lf 5972860937) (lf 116557561364534) (lf 7674755358550294872112) (lf 5972860937)) (node (lf 8120639543) (lf 1117018059967332392) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 1026940568519524424) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 7453313345080875483148) (lf 3293449) (lf 3293449))) (node (node (lf 1581213) (lf 1117009265149542484) (lf 1581213) (lf 1581213)) (node (lf 6644359235) (lf 954862082686631988) (lf 6644359235) (lf 6644359235)) (node (lf 14967070927) (lf 1117018059967430756) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 7674728321559367811092) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3391811) (lf 7305604289999667413014) (lf 1138821)) (node (lf 29140078370853) (lf 128652189499498) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 954862082686779444) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 1103500666028621846) (lf 6913024067) (lf 6913024067))) (node (node (lf 1269899) (lf 3260783) (lf 7010528444612839030810) (lf 1269899)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1053954470104891446) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 7010501413119470108680) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161191059) (lf 126453166161960) (lf 8781478932684030279718) (lf 14161191059)) (node (lf 3959873587) (lf 1116994970222805032) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 8043735284817523802176) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 6789068428839538032652) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 105562176553024) (lf 8781587028970692018232) (lf 120409073901723)) (node (lf 32439015923739) (lf 837764093523214380) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 8634040108973627719756) (lf 16711885015) (lf 16711885015)) (node (lf 3522841) (lf 6789077440436839301140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3260747) (lf 7231871356900223533078) (lf 872488965)) (node (lf 1026915284114751620) (lf 1053928081825529884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 954862084565925940) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 5460866824533992112136) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 6494001601647080685604) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1053962166686400566) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 6494019600652427411464) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 963864887586111532) (lf 7453313361573549899818) (lf 99516339626117)) (node (lf 99517816152213) (lf 7516782632) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 8634103152771341254720) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 7305586270103599759372) (lf 2007261) (lf 2007261))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 8191327254005001420868) (lf 86322065875085)) (node (lf 35738356244511) (lf 1026915279751938092) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253867162) (lf 8634058127770183745620) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 7453223277486374420500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 7453313350578433622038) (lf 11074183301)) (node (lf 126455045701766) (lf 8633886960198017777692) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933166964805) (lf 8634112153373526245428) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 6493920521460625080328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 810733703893778460) (lf 7969786163542802956324) (lf 1695883)) (node (lf 7449600047) (lf 94565516541992) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 981886979388538938) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 1053941277911760948) (lf 7453313364872084783152) (lf 84023517546408279781031942)) (node (lf 93696104730989123407757334) (lf 1026938369496236072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 981901273039798344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 1026932874555457612) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 963864885774172204) (lf 1581121) (lf 1581121)) (node (lf 52232909938719) (lf 9150621006130030886998) (lf 52232909938719) (lf 52232909938719)) (node (lf 3440941) (lf 7453277320681902964756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2751602697) (lf 3391845) (lf 7674755344256643710998) (lf 2751602697)) (node (lf 10920724719606218129416) (lf 8633941003393546321948) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99739700883462732043010058) (lf 1053947873035026486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 7231799291609604079624) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187981) (lf 9060139048) (lf 7969930278730879074340) (lf 1187981)) (node (lf 62126769446957) (lf 4832280616) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 9150639005135377612858) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 8191246156226359771144) (lf 2023651) (lf 2023651))) (node (node (lf 1261056277933637652) (lf 125353386082358) (lf 7453340390867895566392) (lf 1261056277933637652)) (node (lf 3825639465) (lf 1117021358502264872) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 1117012562409111624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1035945571368353878) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1053941275965177908) (lf 14161584323) (lf 14161584323)) (node (lf 14967087321) (lf 1103463281693196296) (lf 14967087321) (lf 14967087321)) (node (lf 3522871) (lf 7969885233938512265236) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 8191048005539336503318) (lf 1138823)) (node (lf 55528357404677) (lf 774704900767809564) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 1035926877187407924) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 1103492970789290026) (lf 15369789635) (lf 15369789635))) (node (node (lf 24740957921293) (lf 3457393) (lf 7305739400187512029210) (lf 24740957921293)) (node (lf 26941055082509) (lf 954848890426392604) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 1026937269984591926) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962027) (lf 7674584199774221926408) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 9060614184) (lf 7674728331454972461094) (lf 12013756563)) (node (lf 12550824099) (lf 981890277923356712) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 954868681635692608) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539944263818) (lf 963875882702389312) (lf 7969885257028256448574) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 864785691287486508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7453160227091591118868) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7969741119849947774998) (lf 1409392645)) (node (lf 1368103) (lf 774704901438930972) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 8486466143189543338036) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789605) (lf 6493884492663606050824) (lf 15369789605) (lf 15369789605))) (node (node (lf 647185) (lf 3187075) (lf 7969741127546529169444) (lf 647185)) (node (lf 1062944631225090188) (lf 810742494416699432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 126451354222646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 7453250292487068925960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 810733704834072708) (lf 94567329038380) (lf 7305793452179133595690) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 1026932871938015272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1053947873438023744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577847487) (lf 6051225687487578062860) (lf 16577847487) (lf 16577847487))) (node (node (lf 14832345229) (lf 7516782599) (lf 7969930297422576746566) (lf 14832345229)) (node (lf 96111964126363120197550110) (lf 1116987273641525292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810651) (lf 1053958868554301524) (lf 1810651) (lf 1810651)) (node (lf 3326247) (lf 6789149498030877360148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7305766419586253045782) (lf 1105927)) (node (lf 31338833174565) (lf 85766739247132) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 9150639001836842729524) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 7305577260705321746440) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433759) (lf 85770967253020) (lf 7674674287159932289060) (lf 1433759)) (node (lf 16040468655) (lf 98960878764072) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 102262098165818) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 8191183105831576469512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117658348609670) (lf 1116991672695062580) (lf 7453340386469849055280) (lf 117658348609670)) (node (lf 31339772813353) (lf 1117010363385823272) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 116555749425224) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 1117004867103031372) (lf 14966579355) (lf 14966579355)) (node (lf 12953575609) (lf 1026915280557473836) (lf 12953575609) (lf 12953575609)) (node (lf 12913148743045081579550) (lf 9150612001129799385178) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211569) (lf 7453313349478921994260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79174032212100) (lf 3539301) (lf 7969930271034297679894) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 954848888547246108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 116553870278710) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644882660) (lf 7969669054559328321544) (lf 16644882660) (lf 16644882660))) (node (node (lf 11879456905) (lf 105562176487464) (lf 7453250308979743342630) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 119852807667752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12396716465226540220432) (lf 963875879145504832) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 8191264170624869285896) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 128652189450294) (lf 7969876246530466807864) (lf 1269787)) (node (lf 8120705081) (lf 7822230229749414133804) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 126451354222664) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 7674737324360576057356) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8633913994989921583156) (lf 15235342531) (lf 15235342531)) (node (lf 1827033) (lf 1103489669972656136) (lf 1827033) (lf 1827033)) (node (lf 3473723) (lf 8191264177221939052564) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155659) (lf 3244351) (lf 8781623037976501747732) (lf 155659)) (node (lf 15235080355) (lf 119856096477274) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181763) (lf 7896071253637961613364) (lf 42336097181763) (lf 42336097181763)) (node (lf 1777873) (lf 1103503963624030216) (lf 1777873) (lf 1777873))) (node (node (lf 9664798852) (lf 3359083) (lf 7453223280784909303834) (lf 9664798852)) (node (lf 129205167038635) (lf 1053928081825792028) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 128649974579254) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 7453178234893030866952) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 116557561364520) (lf 7010591501604692099110) (lf 1204243)) (node (lf 97318457409680) (lf 136347495350312) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 105560633049152) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8781623031379431981064) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 102263910105146) (lf 7969885253729721565240) (lf 85232590831888008332066826)) (node (lf 136352328261812) (lf 94562832269356) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901719) (lf 7896161338824648720460) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3293511) (lf 7231862349700968775702) (lf 1335435)) (node (lf 125906229436579) (lf 85766739132444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 8633995059783214399540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136398098442) (lf 3473779) (lf 7674728324857902694426) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 9150548916650155622428) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 981902372551442486) (lf 130305886871693) (lf 130305886871693)) (node (lf 1062978719843958954) (lf 6789149491433807593480) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3557007381) (lf 94567060127788) (lf 7674755353052736733222) (lf 3557007381)) (node (lf 1387139475112869924) (lf 112155286896680) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 8634040102376557953088) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1693419988264353848) (lf 5682272791614206427148) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 156132597514260) (lf 1116998269764829248) (lf 7969930293024530235454) (lf 156132597514260)) (node (lf 104466155454634) (lf 8633941012189639344172) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610379350171) (lf 8412679184486756958292) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 7305604288900155785236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 7969759134248457289750) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 8486484157588052852788) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 7674476113383164837896) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 9060024331) (lf 8781415881189735350308) (lf 1187979)) (node (lf 4228259887) (lf 918828887084204072) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 864793387868880954) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 7231916385199915925512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954862087519248516) (lf 864790093561856052) (lf 7674755355251759988778) (lf 954862087519248516)) (node (lf 34638307680295) (lf 963886874261880872) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 981896874993221704) (lf 52232775721031) (lf 52232775721031)) (node (lf 15973728446) (lf 7231817308207136849932) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 136348770959432) (lf 8191291228506517274698) (lf 4228112411)) (node (lf 106115691405471) (lf 7896161321232462676012) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810637) (lf 981902374027870294) (lf 1810637) (lf 1810637)) (node (lf 3162411) (lf 7969741118750436147220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3211615) (lf 7674728322658879438870) (lf 1122439)) (node (lf 31339370061861) (lf 85769423601692) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101460473106039095364) (lf 1053944574500094006) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 5682272789415183171592) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 963856091493089308) (lf 7674728330355460833316) (lf 1140957193)) (node (lf 16040452263) (lf 1026919677798285352) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 9150539925943575281722) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7453367386077380771848) (lf 811059) (lf 811059))) (node (node (lf 5972877321) (lf 9328721974) (lf 7453376415266868084784) (lf 5972877321)) (node (lf 66524816023607) (lf 1117012562409111592) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 1053959967663112264) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 1581215) (lf 1053958870366240852) (lf 1581215) (lf 1581215)) (node (lf 4765294659) (lf 1116987273641852972) (lf 4765294659) (lf 4765294659)) (node (lf 1827023) (lf 8634112179761805312100) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 7969849205141493235732) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 6493947550754970746902) (lf 548899)) (node (lf 1351717) (lf 126453166243942) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 864790092018352180) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103492969312894996) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3506539) (lf 8191102050933888303130) (lf 352267)) (node (lf 8633913991695816810634) (lf 7896125283639350624284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 963882476215304246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 6272631650169745866760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10134659219) (lf 125353386082344) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 1466419) (lf 1035930175722176552) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8633995066380284166208) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 981886982677020730) (lf 8191264197013148352568) (lf 102814874558611)) (node (lf 1531963) (lf 1026915279751790636) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9150539935839179931724) (lf 8120901705) (lf 8120901705)) (node (lf 3293463) (lf 6124994653782087483412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3490121) (lf 7969732112650693017622) (lf 1597603)) (node (lf 125906229436549) (lf 981870486713860124) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8412670159695316156468) (lf 1630279) (lf 1630279)) (node (lf 195719848542276) (lf 1103503967784779846) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552966797) (lf 3375481) (lf 8191264180520473935898) (lf 112711552966797)) (node (lf 97318390243469) (lf 1026906484464451612) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 117655261069366) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7453232278088559411208) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 954857688062918700) (lf 6789194546121779052586) (lf 99516339626131)) (node (lf 1387139475112755220) (lf 125351037042728) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530389) (lf 8634058116775067467840) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711884985) (lf 6493929530858903093260) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537361557) (lf 116557292929096) (lf 7969903274725300846660) (lf 10537361557)) (node (lf 855786745484361882) (lf 954857684640268332) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 9150548947436481200212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 7969786155846221561878) (lf 10000375941)) (node (lf 127005338427555) (lf 810733699665920028) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575865442438) (lf 8634103146174271488052) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 56631493189671) (lf 6051198663690790535176) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 85764591550475) (lf 7305703376888051138596) (lf 1695889)) (node (lf 7449468971) (lf 1026915279751708712) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 918836583665827898) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7969786148149640167432) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691241495) (lf 954862086377865268) (lf 7010591507102250238000) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 116555749425192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 112157702848584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925761) (lf 7969732107153134878732) (lf 925761) (lf 925761))) (node (node (lf 6375858207) (lf 963882479772155980) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 8412679162496524402732) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1026938370301657174) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7969759133148945661972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3342687) (lf 7969885235038023893014) (lf 1122313)) (node (lf 10920724719606218145828) (lf 9150422815860589019164) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 50032947060803) (lf 954868679756480566) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008828350631) (lf 6493929528659879837704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 85771236016156) (lf 7969885242734605287460) (lf 5435957257)) (node (lf 35737416622125) (lf 1116991671687872552) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 9150548933142830039098) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7453376393276635529224) (lf 2007267) (lf 2007267))) (node (node (lf 5973155861) (lf 117656804573238) (lf 7969903263730184568880) (lf 5973155861)) (node (lf 35737953542185) (lf 126451354222632) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 1035947767908483144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 7674674273965792755724) (lf 3326217) (lf 3326217))) (node (node (lf 1581201) (lf 981902375571374166) (lf 1581201) (lf 1581201)) (node (lf 97322144410151951708749891) (lf 963869282075590708) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967070879) (lf 9150639029324633423974) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 7969876226739257507860) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7453178242589612261398) (lf 1204357)) (node (lf 55528357437477) (lf 1117021359777448042) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 963869282075738164) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 1103492969715548186) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 3285391) (lf 7453250302382673575962) (lf 1400971)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 1117004865827602486) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407546245291) (lf 7231862342004387381256) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10403111059) (lf 128651921014824) (lf 7453340380972290916390) (lf 10403111059)) (node (lf 12550840499) (lf 105557948629032) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 8412670166292385923136) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 7010429357724455305228) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 105562444988480) (lf 8781623057767711047736) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 7527109346167288709164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885013) (lf 9150548943038434689100) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 7010438369321756573716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 1026919682161262724) (lf 85769423487004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630151028807) (lf 9150539922645040398388) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848296484) (lf 5534653800828964536328) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 6789149506826970382372) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 1053928082228723740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 119854284357686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 6789167505832317108232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 981879286095626284) (lf 7674674290458467172394) (lf 117108525670533)) (node (lf 101716973625493) (lf 136347495497768) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 1026926275673751616) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230805) (lf 125353654517832) (lf 7674755370644922777670) (lf 121506572230805)) (node (lf 35738356211743) (lf 1035922479140896812) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253801626) (lf 981901274516242516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 7674584206371291693076) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 7674674279463350894614) (lf 13221666949)) (node (lf 126455515504774) (lf 810733702350274588) (lf 126455515504774) (lf 126455515504774)) (node (lf 40136939708425) (lf 1035926877858742324) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 6789068426640514777096) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 810733704162213916) (lf 7010591500505180471332) (lf 1302663)) (node (lf 11879702699) (lf 1116987273641295912) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 1026922976333332538) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 7453313342881852227592) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86871553228934) (lf 1053941278180196404) (lf 7969822198936891752496) (lf 86871553228934)) (node (lf 93696104730988573316399126) (lf 1035945568885194792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1026937269984591944) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 1826975) (lf 1053954472319729740) (lf 1826975) (lf 1826975)) (node (lf 35738356228145) (lf 9150548925446248644652) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913148743045081579550) (lf 1053959968065929302) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 7674638249566820237332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899086345) (lf 3424613) (lf 7969903249436533407766) (lf 4899086345)) (node (lf 1400875) (lf 864776897878818844) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 105560632983606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7305586267904576503816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3624206347) (lf 8781623046772594769956) (lf 11879456909)) (node (lf 62126769446953) (lf 112155286749224) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 1116994970223247418) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023635) (lf 8781541966586139164680) (lf 2023635) (lf 2023635))) (node (node (lf 10330573028832359645192) (lf 125353654517814) (lf 7305793459875714990136) (lf 10330573028832359645192)) (node (lf 8120639541) (lf 136347495825448) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 1053967664244621384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 7453367388276404027404) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1053959969877868630) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 98963563135028) (lf 15235326147) (lf 15235326147)) (node (lf 14967087313) (lf 1103464381204840456) (lf 14967087313) (lf 14967087313)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 6125057705276382412822) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 810733698323644444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 1053941275965325364) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1103490772168654896) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3482023) (lf 7453313352777456877594) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 9150539909450900865052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849541) (lf 1035944469373550646) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411765419) (lf 7969732104954111623176) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 7516520459) (lf 7969876236634862157862) (lf 14161240211)) (node (lf 12550824083) (lf 1026926274868150312) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9150539929242110165056) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 7674512144379207122956) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 981890280943468608) (lf 7674755366246876266558) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 9150621000632472748108) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7674521155976508391444) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 30239724216359) (lf 774704902646890524) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 8634040095779488186420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 6789032397843495747592) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 3219847) (lf 6494019616045590200356) (lf 385035)) (node (lf 1062946280693858444) (lf 94561624227880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 1117019159478976566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 7674611221371986198536) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954848892909928580) (lf 1116987274648551468) (lf 7453367404769078444074) (lf 954848892909928580)) (node (lf 1098979476296204436) (lf 1035940071326973992) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 9150639008433912496192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040845503) (lf 6125012663782550487052) (lf 16040845503) (lf 16040845503))) (node (node (lf 121506572181645) (lf 9060614216) (lf 8191291226307494019142) (lf 121506572181645)) (node (lf 11732417495893935505438) (lf 7822338316140471222316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853205) (lf 9150639019429028773972) (lf 14832853205) (lf 14832853205)) (node (lf 3375401) (lf 7231871355800711905300) (lf 3375401) (lf 3375401)))) (node (node (node (lf 73735) (lf 3440987) (lf 7453340372176197894166) (lf 73735)) (node (lf 22542605918217) (lf 954848888547098652) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 1116991671688364084) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 7453151213295266594824) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695903) (lf 85771235688476) (lf 7969822192339821985828) (lf 1695903)) (node (lf 11745452199) (lf 918833285130780712) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1116994970222919738) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 7305766411889671651336) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1543675913) (lf 1116991672963498036) (lf 7305793455477668479024) (lf 1543675913)) (node (lf 3825655861) (lf 1026940568519524392) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1117009263874179144) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 963886877550231636) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 9150611975841031946284) (lf 12953575601) (lf 12953575601)) (node (lf 14967070935) (lf 9150621008329054142554) (lf 14967070935) (lf 14967070935)) (node (lf 3244337) (lf 7674674278363839266836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79174032212100) (lf 3359079) (lf 8781623039076013375510) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 963856087936204828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 117653516124214) (lf 129207314784459) (lf 129207314784459)) (node (lf 1884388) (lf 6272586614173472079880) (lf 1884388) (lf 1884388))) (node (node (lf 14026940553) (lf 9060286504) (lf 6789194543922755797030) (lf 14026940553)) (node (lf 106114751783085) (lf 125351036895272) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716465226540187664) (lf 981890277923422272) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 8781559980984648679432) (lf 1728691) (lf 1728691))) (node (node (lf 50029859676187) (lf 9060614198) (lf 8191237175415384080440) (lf 50029859676187)) (node (lf 8120639529) (lf 7896017206044386557996) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 1117019159478976584) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 7969885229540465754124) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1117010364661170262) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 837768494254080052) (lf 14161633475) (lf 14161633475)) (node (lf 1827025) (lf 1103490769484300296) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 8781559987581718446100) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p39291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c9035379820a136c0715377820a4dd626e80e2a66f004499b8774a6e74b14052407f82ae005c03f4087809a021a9b8c2dd06154dbe36e84faa6db17f42ba536b8cca094a9b4c08f25554d9e40f8766a6cb017c048875d26794d8e94d8820a6c3068c0f8533980d64ce29afc65526bb228c440535b87d64cca954d2a901894d661659288a6af2084418c8bf10614d5604b82d701c5121e04c8486a6a7017c062877d117a1d9c03d800125154d461f081f089170264245534f80d60b64071534d88c213e29a3c1c7011a4d1a9a5c0cf269303841835347821a4d161a492aaa68700d40525341819e0c2a99ec4c500be0fac99e533f80be4cf622d84408f031e04062533b907a13ea3c0c78125ae01ea99cc66b089d1e1e3c380c4a66f22b43ab5335852a0c1a999c68b08f54cc63be80c4a5174a2c123532ba6560312451c8c111461baa90fc055243d4cbe1c983bca65b4b5c3ef52a9a552092a995c7831013225c404532981964c9e06e830aa64b0a5418152f987c24be294ac011018a4a543aa532390da1f3a990c06903c2156c0ac481b915a206a98fc1fd057520a64068828a63b0f6c185531b90164c66436879ea62f49d497652c5a58a031298ac77f01894a5e1c980c5252e0612989c10f11394c4696b877484f70e4c13d527f80d649fa987c08f04f54c3617882f31a791fe646087f8a617225c3e6407d80ce01f2984c3370e5e0e32983c845101a1dea982c0cb06154c0e13e80a126031f3c4368778a5ff0b6418552fd81ee0abc18152fb812603dc15792d2a5f30abc186475b8eb6211254dc12702562a6a97bc7cf002221b43ac425185b2094297ac7e90f87227c3e1527f85b249fa459c8b511654bce3c280c49093230442452f186260ca2977c313073101f607e807ca4631f1c91882f8a59f07e49679288a5db0c4c19352eb81ea4a0a974c4df01c54a9e07992a6913b01a444e52e7866e08c2972c3dd01f607c296ac31325a94b8e06292950f914b8645e87c6a5bf012c90952dd80ce03fc04252db83f2194c12652d9915a1eda96bc8ad0ed5020e0248082a557018406292ab02a94b56193926f07311fde46187f6a5671f2495982fa8ee722fc3b95285a50a0bea947c6eb251e21ca969c05101614b46047806303f24afc967c27d259b1ed4965c8bf0f914aa695487b6a593018c95f52c7818a028c962c77d117a1dc2953c093008e02c23aec8290eb703143ae87868ea71ecc3dd87530eb61d9c41392a6a5871e0406252a7a54e01ea411c8ad10454b063dd886d104d4afe0fc8246a57b06e40f852bb87d6153422252b996e609e458952b78096481295ac0a105f21dcc959c8bf0fb901f6024807ca563012490952af89b2038a956c8ad0f154aae3c592a9915a1e023f0c75b0fc14a9e0018440a507024c0dc9282a54b0b94951c06b04a14a8644b879ca53f0f740f8529d917a1eca94dc8bf0f31207e45e881ea533031494bc799252b22fc3bf419d812a0672949c0f300f94a4608781568f1b1e3444b87b8a51f230c450423b812e08ea910c09924414a363ad87ba91132304444528b8f7603143ad878484770b8414742338466006411d528983f20912943c2f9250b03143ed88bd0ef94a0e02780b0a50301ac172927f83f6094244ec1df02ad1d7e3af889ca4fb0b6c901527b803600bc1185279809a47ca0d0c09503411fd627386088ec71d8c3fa526fa4de1fda103c205040e1c0293bc183034d49d645887e591821f922a7c7130872153a939c20100612f7617b8bdc8fdf230c3f752718dd20d42937c8c30fc549b62858526a4d7054c1a848a5914a1baa934c7a5109722d4425485d90ba230c3d147938e321d0a3b0c7610f25499e03c85851cf91d963b2885d0b4149962d1839924c7218c43887fea4c3211c92fc8c310b949762d1925b8dd6217c45a88a4a4b3211c429c8c310a5495e0938328a4ab0ea41d5831d0519494e19492518f4a1f9e45a87e6a49f00ac016862aa49b082c171828ca4970b8414552498b961ac420d84b6a48f15f4922c5090a49490e00b802d084949060ff81fd075948fe1d483ad012e07f4170828ca47b0f241d4523b8ad2158c0905239866a044c09e457787f215da91bc09909c20fe42455235827a00ac11b52338f6648c645e87da900722f4401522f80da112c391844880ff03ec03f522d904a48ae44b878ca453112c913c65d0cce1c02912c317067108060ff82010e01488e03684e108914886271848aa43f0cdc09e521d81f6074c0f8521b89d6038a90cc1150a41485e2e384bca42b1bd437d8572a42703ec9025211866e051a907c10f027d483635a8738a4171c0c38c8730a4131a1433f871b0e61481e03380fd010148160338080a40704041f0830aa4031c648ffc71f0cf515de04c84e1090515c62bb86f70ae147f63028738a3f717dc39c51f98bf21ce28f8c09907e647c28fbc4db23eb01b41f8844aa3e7019c07f807ea3e3126c26c8482a3df136c22451ed8a32146c37f86f1067247ae1178227006147a635a86f123cf173c39c51e585c60a3a8f1c20305154786238869090eb230443a51df8de2477635a91db8b8e1ce28ecc4710b49475e08f819aa3ab144c28a8030a3a708ac57651d1862a0ecc1cb425984060b7c12c51cf8a1a16828e6c36706f62c128e5c24106c609ba8e4c43908cd) (ReplayFast.packedGroup 6 0x2c435a85c70e721c2438386ef1c1e1a9c54d8bfc8f3301fc0418eaf211a0e4c0e381d301ea0b1c034815702ba041c0878fc30f3200dc076805f03a6023c1ea81f1034606143cd879d115a225c3b587cd04fe0bc403d816d2252157c303912108b6449a3ccc107002e00ac1c981c71c3603d404782c701261e6413490bb2632068c0de81850f3a225c3e6827f052a02d49c2c23526fb1ac439c4799806e041c00b8393038e03b402f8e1b011e0b1c98c81a3030a1e6c3cc88ad117e1dac3bf87dd00f6031417e816d26c313cc8948607224d4c6607a8093016647740585293a5264b360349384a5270234083810f030a06947ea407f80fe020a8f7c6b50571201e13e87c90f9e22fc43687dd0ef20be405083d526c11eee14c82971e991e2e04781c707264b340c24785808e01a4949407f80d2074c03f4407802e484a041c4070106445c8ae90a522764dec7b9878525be438a3c2c2c5011a07e414c827d0f9e21b43bc80e9007e02840d292b11fc9020e041909b220644c4826808d038e0e4c16881f90692201a041c2c726f6020c3c59097208a3d7404681c7021a0d2421dc43b09e34b7c861443b81d2018c03381f504b60a7401f82450f761ecc43688bd0f0a1d643bc878f0fb6031400880a502aa0bec1f2843b09e215148a091ef228d1e2e163808f03f24c6480b8f3707260a043e587c9115a22fc3d887b70fba1e2c14c80e903f24b7c815825b007e0be410f83d5265f0c8c1c15319869207e40478063058e4c647a4829904fa1f2c45687b72512096c995d2130096421a98cc349039607e404782c70726201a041c2c700ce43f484690391eae023c0e38393021a0a6413f87cf10da1e7c0c281a501063f0a941c6b5096d1e2e03182c7068641541309288880f101c3c5911722ba429489d8ee120be018c162808d03f207140b3815f23423f9407a92830bfa0a548d1827d0f9222fc3bf937d0c0e467a969c01f005a112a967c08d26311e2e203878b220643f4757908d2072023c1c981c7021a4cac0c281a3011e0b1c07a92cf011e024c140827f03ee0a5496990baa6570e4c04782c7265d174e2e981550f1e4e5c1e145d38ba64cac1e1532f8f3a225c3e6827f02be0a549758fc28f17101c03182d10f160d2480b904d1cf2411404681c704c60e4c0fc82810f961f243e788ad117e21b43b587b70efe20143cf82470c964cbc83c81c701ea075c9c983d503e24e6e04681a3037206140858f9ca7270b441df538f82da41da997c0ed018a4df4269907520d647dc832803b00f6118c405c60720ed1e2e16880630f163a1c84d9097202e098c04781f925121edc0af88ad1f521f2c975829504f91e2e168808d038e202c04990451d7a387407a816702be45247e681b9009e4bac05986b50a6b180c39c4407880e14d43c5910321fa3abc84690391eae0b1c0478393038e0a6413f92cf8f9222fc3bf92cf225617f498dc16722514b3e02f82c726fa449c0b38c618c0e44a23c5c3492736405a29ac407259e101c630808d038e14d488190fd1eae0b1c1c982990f5a09fa29ac1c7011a018c16885351d9644c48268f63072607e408680e7006a0a043e587c9115a22fc3ab878b0f6e1dfc0088155049a03141f2843d0a8a192c261916708a301b4228453585a2071c046853510170e4c0fc880785021eb63e488bf100a0f0a29ad0451d7a3d740768167229214d42fe81c705a2098c0af8fcd02ce45240b29135006a018c046914b0c0e1d148a3871926fa0e1c3be8323066e22f486187ad03ea0a7410f453587aa14d42fe914a8a6b04341688063038e02341e08807101622b4436878b0f0a05542e980c4886306ec29a8146880f445c8ae90a522763b8482f8f7300c60b1404681f904c603b40e2810d006a0a6413e92d10f961f243e7864b115a22fc43687570ed61dfc3ee8779002201ec06282fb014a101c21884f32332466c8fb919e98c34e8463092cfa11a3a1c84d8f49212e018c168826301160a649674c61a74202340e3939f038e02341688c61226241341c981f9021a4c660c492cda6160a02630c2d118c20f5498c826327264b340b391490bfa452457e86030b6d4c660e3808d1d7a39e41c9932f021a4c6c0c44c61a71e4c64630826327264e8c9664c619d7a0e4c1d58c60a6334e74966810d26323af49d1c1670bfa452298cc2d100c6071c046839326314b361688063011a411479b839325120a64966827ea73b0b440e3808d04c60bc475e8e79072604349ce538fa71e32d46398cb705ea2e3435786a70dea1d129d0d3a1211a0d2480b53a1811a071c9cd939fa20643f481c8f57058e0e4c0868299273b062413f930ba6161e729cdc1c7011a018c1688349209a39e48228f3704c603b41c981f9006a0a6414087cb0f921f3c45688bf10da1dac3bf87dd0ef201ec06282fb014a130c279848d20ea4e660818504a72f21b4405539385a2018c0e3932f27264a2298cd28903124c643dd5395a2620f5c89a53938f6e22b44035391a2aa098c76b538f8b764e3637b874486874e2c81c834322194e2e1a4834120a920de40688368f2f22f43cb5389811603a414e803f01414e1e19b8382a70b074c0ab536b80d64daa9c1c1d301c54e060fd8234a5c74b8c14051e5812e47929bfc4e70ced4df607884c901891e0e3c180c4a6f7011c0339292a40f)) (q (ReplayFast.packedGroup 6 0x4b6e39092d18bca1d02960c2b50e714afe161829700860c960fb832504fa087c3d887caa5771ce414a864304654ad60249204a55306949255293858a096c918c0e9007e0a74918522b8c861ce290ec0fb243a4adc861521d81d20b1401f81f5053a09143da929d0ee61f6c05082f903460f5490e443580c609143dc928d24561db497981550986151403d8011086a0f942249140a5174b648eb52898bfa181c8a584c9228d493654d85048ed7013c3b5480585024b2c40247ad8f5a0a02925c10b0f1548e69608440a46b1f3440483bc8ba7073c2e9443d858610f2918c08b256948a60459372a44b018c945522380c64aa2908c06d2451230e26693648ea701943a9478b859a1e2a13dc08f04f52306077934c917f024499948bd81224d6a45ac2d1268d22b603292da9157133c95d48a980aa48d2040c06d0101229e0369378914b131c99f489f81164d0a44dc2cb25a1226602a92e6912f0154908407b80be01ea0c2c08d030909160318244814b022c052427d811e09f20c3c08d030d062604681888883019422040a18116028223bc09108ed10fe032843e888b0194222444380ca110a124c06304910936031824c848f018c123424b80c6092a0aac06102a911d6048847488f3024423c40a38116028a053c08b014d0a06047828088f7024423d427f811e09fa449c8b51149215e45a88568fe722d43f94877916a21da1f7c8c107dd1f4e46087d28eaf22b43ab47b1915a1ec2438c8bd26611d4645e8750902722f44494801902620023f6c8130fd91f6640987d88f8b204c3e247ab90261eaa3cac8130f29218e438886290b721c442d484f90e2213a41dc871107520be438882e8f5321c43d4488d913e2232441c89f110520e644f8838905b227c4164879913e21e23acc8c30eb1221e461888690ff230c43f480d901a226a437c80d10dd21164068844903b203440e486d90da2262435c89710d51d5645f8754903322fc40c47af917e1eba375c8ab0dd5228645486ea902b229c375475991421baa1f7c81507dd00463ac80108eaf1d5c00847558eaa00423a8c7510021478e1c981c7059a0ef28ebc06326b1466e26d933884a301ac128515d83aa4b927bdc09724991f3e04b924a8f93015491c44838132120a05cc093017102d604980b4867b1c2419e448581321212244c09909110956035825484a701ac129425780d6095a149c09705250a2e04b828a851b025c146428f812e0a3a3dbc09723c50a4604b82908a7b1c1c29e444b80da112a0abc06902ad0576034815c810b019c04240b3812602ca058c093016102de04980b682b701a40ad415980d20562324c7050c91150e38385428a7f1c1c29f453b8e0e14ea2a0c7070a810cee384833a867f1c2419f43398e120ce2398c7030e611e6604a91d6833702540cd4199812a06620cfc095033d1136036844c889f01b4227444980da11223c2c70924491dfe1fc92228efb03fc95b404d809a484a12cc06b04b11dae0dc9318818b12c439c408385d24ba203fc08300fe031488b443da46209f2062d13b03f24294046915d058a4e7c7f280c51ee603a414c803d034a4c0a062d39f1fca42943c28ee122ba074c89d806902ba03140e491a30ab60ede0b691a0818b00dc13180ed021607e404682c500c605b48d0855f0ab6466c1db91a280ff020c03f8799018a426c88191311ec602340e382d1072607e414087cf10da1e7c94941258abe3dea062c125212e43f475e826301da018c0e3808d1c3a4e7c7e681d3058e01a40ab815d0056005c08d8119087a07d4861816b02da44d48a4855f0ac2156c8a087012296134c062872f0c7a1df41c58235117a0f5414a87db05f110f613180ed00c6071c046803702160b1c0b691490abe156c8a0914b076f134c062928b0efa1dfc45e88bf0ece1d5403d8433002104969cf81d3058e01a4047843d1f5242347438f49006e018c0fc80ed04c60a6413e87cb0f921f3c45688bf10da1edc3ee877925120be40508125076e055c016876a887b4e7c0e982c700d2071c1c993a102ae0b1c047839303f20a043e488bf0efe1f2c45687b70eae018c0e3802d020e1e2c9d180ed04c6031495f84c30c964e940d28037002210f42258f7aa74b192c2618f1d006a004421e844b1fe14e8e72f81a51c894e860478f571f860a6408581a504fe4c2c0c2539f83a64a4603492908f33020c3cc909b220644c4168939383f201a40e98157002e041c08c810f075e1e723ccc07f01061e6484b93931d794e763138030a72b1ab439c539383a643f4034815702ba043c7e6939307aa4e540b691490b2a0e2a9c9c1d300d2055c0878fcd006e005c0ae80f504c6018c0e3808d058e4e4c0b69148a72703b4049855f0ab645048a584d3018a4a1c3be8295117a02d43b3807b08b6115c8a384ad227d1f5e3f487c7913e1f5a3ccc07f01061e640fc81d3058e01a40ab815d0056005c01681070232043c1d7879d1d0e3ea40768263006e4e4c3d9c1f900c6023c0e790af0ad2156c85490ad08ba01ec3b388bd0f661f1c94483bb05014e4e70b9319037a3a1c01b826301da07e407a808f058e024c034876b04fa0a5414b80b5270a421a54dc4b123f91dae0fc8063011e1f2c3e488ad117e1d5c3b587b70efe004403d92bf018a10cc32584c3089642a23cec0f501260e4c3c581a30166) (q (ReplayFast.packedGroup 6 0x1df47a64e0fa6b6484c96f915d0066436c7a647bb85321eec96f8e4484ff3be496f90f0824b098c12d81f900c60b0c04781d501ea04941ee937b03e2380474d81b9037a014472f92e526e639e477c81c502c603c477d85fd1dfa1ce426482b525e602d499186ad261a09f2092c26126f64e42022c27f008a001403f8e0f019a040c07681f9058604947c393a126160a6401a827d25661f2c99192d70ef201ec27a889e9f0f049407681f90586023c1ee931326b207540fc80631f023cdc0e281671f06463c9a64f858992132c7c38f84a69b023c14092cb262a13242fe8f84824b07e416181251c460a649a692e104f904960ea80ed03f20b0c1ee93470ece4d3478e8f81006e057c0b6807b1e6e3e0c22d812502b94d363b3877101da0a6401a889f01424acc03d81a509ea3fe29a3c1f925c24c66140918f871e0f4a707c27f008a001403f8e0f03aa03b40fc82c3100e463a985cf6d02ca4ade9cf8f36a31f07e4031808f26263cdc0e281671f06181c2fe8f811f0a13249798783251a21ac12281530bb53e1e39f8f869c1f00140fc804500fe0754403827f1c1e388a403c0ed0586023c14c8035100d436e0d180a09c473c740b58f6c9c1f07541ee911a95370614985828087df0e3c0c2427f808a03b400281f9011e01fc0ea80f507de4d1c07a80ed00c60b0c047827f02d605b4711918d269a436c0289319037a181c2fe918b231e1ce40e484c9056a4ce443880b5153645e213fc0f501da018c161808f1fba383c0b8827f1ff63ed40289319037a181c2fe8ff91ffa1ce40e484c9056a4ce443880b51fd62a6e41e848d11810fbe07a81d501da018c161808f07ba07c42e481b907de4b9495b805115354ade07a803702be05b470990770c0e17f483a90790e720724264933920ca4b0c23090eba5ae01ea54dc0f51c1e3e740b38ffb0c0e3fe439c9379091a383c0e281671ff617f47fe8739099212d44388feb107a23022b0c1c502ce4c547fd84c90bfa3ff21f7c1d501ea0f740f881b903f20b0c1f7876725c209f41408297071e3ed41e9815f02da0ba481590f302ba17f42b0874087df075407a83dd03e206e407681f900c60fbc3038a9b02da4d348794a9b8bfe03d407682c3011e3ed47078ffd052e2a6c0e4827d25964c54261850487df0d6407683b1256e042c01b815f02da01ec9d1846107de116c14b902b21e643ac938c55f02b90fbe0fc80630586023c44d827d25661f2c96c8757048a185421987150dba1954440888507de1d8c93853a3a69a43c295bc0ed03f23ed47fc82970072226c959807b0c961b74230845b1ffe3fac7f884e923e93dde3848703070d03163ac87e2808b001403f80c5256e03c40748e451f0249e47bb80450efa3db47a692bf25623c72022c1f905860f7496f87bb1e9a09f402287cb265f1ec4997821ea56f07e404792b726b239129d0c1f90586023c7c0918b053209f49d0843c84ff07e4161829704fe09f49d0c36525174a2c3e540c580fe03d406280f126f6380477c876b1cbe4dcc76b92bf1d3601449d0537383aa0f742ff86071df6058c73c889d02ba04641d6934387a61c8425bc2e90e81031607a807f000a4dec700876b1cbe4d3474d8051263206f49d18295016a4dcc76b816102de39e477d80c51c0207540ab815d023604649a185610d621c0431f84b6a6e7123470081d507ba2a6c77c937325ca39e29b9c3dd03aa018c161808f038a058c77d85fd1dfa1324438883d26e613f29d1c0511c0203d40ea81f90586023c13e843d25661f2c1ea92d9048a0d9476b93731df24e868fe8a9b26f30ad405a53738dba3bfc174838307a60cc41d6534d83f20a5c9a6827ea6c30f9c220535985324d629adce4527464d6c72f52b781f64adc9b0536589d2038a9b0c1f90f764acc0fc874f011e09fc21e82991e994d6e01e80a0a6b310f49a6c74f25654d1e97581b9052a10f41ea81f0a5670b0c959827ca68700ac08c833b0471216e42d88a08f930cdc45487c9027a18f408a87010e560e2299fc7630dd54c061f88428a5cf00fc0fb912181424c0413e47dd8d5e0aea13fc08f052e07dc21e4005858601fc9738f57053203a400287dd1d5e09a413690bb221a0f7413f9313066e40e41c6872f263509fe1ee8f57006a07547e181a501421dc4970827f071e0f4c066911b83e2225e2e481c08fbb03ec9588fc3034a00f4050877125c209f40fb92b7217500167ab80e905320754161808f0fba42ec44b8fc3034a00f4050877125c209f400292df1d5e057c0b69039225205742ad855f225644840e484d310e1225e44b910d25623abc0b2939f2071225e7ab87dd217603a414c81d50586023c1ee931325be40e47578061038a00d499f80cf0206449c0b39129112e068c05087750ee21de496b88710fc201ec27982fa912f449c96f8eaf1eae487c44b802d0b8a14dc2c885fd223612e4224912b08c21254890854d1a894cfe01a806101d20a64161808f03e2068c05087750ee21de496b88710fc201ec17d816726c11f7607482990586023c0fb827d087a4b2c3ee874f05f50fde0de873887eb0fdc1fa8700a673014415a9333896a02d2981c1c910e14b9e9bd8eaf1c364b9c981816b22194cc625a8738a5cf4dec757807f1c364b9c981c76b1f854b9e1ee81d502be40e4972c89d02ba04641d683d305d2) (ReplayFast.packedGroup 6 0x3c72757c1012611386e0fc8ef921563fe4080937b22da3e04954919e98c30ff41fd87008f2f45c47578e1b000a1e5c07780e7224e3d5c90d816d18c11e5e8b88eaf0f2e44340b29039000a4b8c9cf8fc2a11b023c16692b50f0e003c414843e8f2f00148b88eaf25c63f0c02f908d27ee3d5c01a90bb224e4c6c0d18797222e4c4c895479787c204043cb87712796028298dc10126a244ae303931b207142ee8b88eaf000a423402f92e31f8649f49fb8f5707c2040488b912b270e42ea895c1c7059a07dc71092b5034613240f881d722554fde1f081011c364bac0dc92bd05660abc8fc81f1222e47f485d912b0386449c0fb93f589924ad2971c10100be4234085816b02be05b4886903922520f840e993510346181c2fe912722560724264929725ca445a94bc08f059a4a5a95ac08f059a0e4c9715171800a03f495a8005240e42ec7e1908d03ee03f49bd8f57255245c29f9cf87072d4a2e9e0826525154fc61f08f7723f94fbe0fc8fe527c23f729f6c4db08954af60ea92bca7d7224c42f85a0a7d34a2c7f28f7322ea0c94871528b83f20e4c94593c0a7cf3b849258e5ea7cb3ed412e8fdca7c707e47708ed727c30e4c945c34125160a029efc2db06054f7616d810107be0c0a9edc06d01c5446e1f081d322354be607b92f8a7b304141854f859f0a3e029ebc02502ad4f5603481df01c54f4e16d80f706154f46015813ca79f1c849e6c5e50e894f2e14a830ca7834f047b6535183a64d429e4cf4d25523ed29e3cf3725523e729e2c1e102ad4f0e35686a6a7834aa47ee52bb8d9e1d0277fd3132772397c1c7810b15351de61ef82db01264aec0718e9b0986097498c81c91dfa1de42738eff1dde194c992889aa77f077c1ed92e4a76b4ed498a53bd802e48129ddc01524094ee60ef82db07b60f4a98cc2cb03f2023c03192f326464c629dbd37b1e6d4ed618192cb052a09f29d9c2dd06054ec616e8306a70701a49c153af838e071482f53ad81ba07c291ad23505014eae331844aa7530ac439c534787be0404881532b82021412984c3e103e20374901434387aa0f848f1939f06853f567ea8302a5cf0b6c98e52bf83c60f4a3cbc393059a1e5c9709293001a0a0295dc3df05b64bf2949c393038e061293cc3df243b07540f8521b9f8606fe975804f037e3f528b8d11722db0b6c8aec3df0615440e16d830a878f0f1c071509b85b6078c9bb504d83c61de27eac2b30e713d8e09f814702260ce221dc3e7087d0c9601e8324809715140ac40458d5e0af2002c045000a426c8aa804b1d9605940b5904d273e3f52025d1552206012c12e915c80974554881843b01ca44c4165937b009510ee898937b1ec6440c165843aa2cf043c0ac408383be01a4041404b9ec603ac8b6927922c2010495892051faa012c868832585360c9221dd2130092012c7ea90d1024b06947104005808a0014092913508763af43e4c16502d641149cf8fcc89e30fd4214443ba26a098484b937b1eba10ec0e284f088773d7489a8261212e10ec278d045243a0d949cf8fcd034a4a4c278443b811a0b14086834508751de6174921a887b186c3534125800a0b14022808f03f21de414c80e904fa1f2c96c8125213e098421e836523ad1de60028045024a3d2484f82611c2e1dac7d4816b257e4cac743407f89ce1122022c07f008a1de43e49102a2bb4b7c8684e2185364b9a3e4d13103f2426c04682cb1ec60f748ae8ecb01ce00d49d48fd5262641340e2810d0f92059c8b78e210346448414d930921a138860ea81f90596018c0f886070bfa0334067916d22e24d1c26487672586489403d87570c9610cc1f2844b22cd1f260fc82cb1c42097c868833700aa1f240d181bb257644829d4c0e703aa0234165806302da057c8b7904d02ba15142ad855f22e2459c0e484d3274f1e0c43585daa74318f43805121806a039c890515da2ba172495881c0a65f0c4c1cb52b3892a028a8a0c5cb0a791de600282c5008a01fc8a090971e9207e414c80e903aa09f43e5932325ae1de49978e8704c600d403d889f256613d4403810321554cbe96f915d210e068c9735141800a0b14031804500fe04947ae80e907ba4cbc75e8263228241149898fcd02da45248a6c72f0715450604681c502be059c7e691490c0e3d7401a9147229a21c43b3807b08c2116c89f914100ae0fc429b8425242f10a43589216a29b132c264914d0e7e452a997c3dd01d24b7c8ae90c3034607d414e825b007e02849978774800b423400290fc808b01fc9bd804527423b2a9d2c4db08914e8e1988236a74338849ad876b209a057c7ea539181ea07c2926c0f524994de632293738e5e1a12022d37b00fe011470e8ebd26e61dac7e65373a6b6057c822535b87ba12be0ea92e4837f03e40df84af01654d663258682a67700bc213530b90e21e1c3b3882926750116985937b008a098c0928e86a69b080411a533b80f6000c21f530d8e061ce2022d37b00fe011470b8e8703aa0f743b58fa925ca057c80b530b800a4232878c54d02a9436e438933a9f0f20043754e0f8e721ab405a44b7896e0f4a13fc55b02b90496002807f008a0494131826104b607e413f92b11d364e4419b83dd07051eee1f8845084ff0b0c13f8f6d1fba0a6407481a5007a448213fc2c30f7609f499187791c1e03c4074827f1c8a)))) (q (q (ReplayFast.packedGroup 6 0x19467ee816320a919361f081f103464f9c9bd8f1d24963dca314c629273915862b084c909a646da2b0d1c7098e46ea1c8c66d0ce21c021a1c809077d04960928797059600141a183911f52158485586510c9a074c80b81671ead19461658063011e0f7c1f087cb214a427c7a4826502e205941a08035215a405c8eb810f03a64a349908159215e1ecc2af92f309a642a22b0c3911f52040416581f90ac2194485282db03aa07c40d181b91dfe3d22328c5610596193408080dd03ae42bc264865103a6405a328c2cb03f2018c04781cb2769193670b810103e2068c0dc81bb21763d2471090868ac30b2c031808f07be0f843e590a5213e3d24132817102ca0d0401a90ad202e475c08781d3251a4c840ac90af0f6613249794391820205ac0af816d213e405c85683e103a6181c2fe90ab215e0e4497290a48723132416581f900c6023c0e792f30f064c8c436886b050209f41c882950ac24ecc8584561839e1b1c329864d0ca217642ed850d10b6154a1a1c005020204943cb85610686440c0028797024a15841a18e131c493e168ba81712341384e70980dd27b1384e08082cb03f207c40d181b90376181c7c2939f1c253e16086816723310d0e16581f907be0d0a712c0050f2e04942b08e250ac204041ef81d503e206ec0dc81a305b60b2c0fc8063011e4c4c70981c5276a07541ef82db020207c42b081b903460b2c0fc83031f0a0a548904effa64a4482712ceff1c493ed613287789c4b04049938101059607c40d181b903763ed471290bb20713ed608081f900c6071c95a878b021a4dc47da4e139e6e384c71090bb20553ed69cf9075099641ea77fc2cb03f20d0e1f0834322ea05949cf905e8f970f8408092eb0372013c15982af01663d8c3cec5cb0ba71c1c39c4561820215842e98efd03a61e741ef81f10c0a45c23cec5d31dfa074c3e5856102020b2c0fc80631dfe0e4c0e392b50502130c3e692a10f3a3ffc7da928a8f3b07e4165839305021f3440481c707aa1e741de83412781174e2b083e10ba6075430392e51ffb3ff40af938e9ffb3e740b38ffa8ba70f8408081f900c6174c0f891a30c0a202e04981c08ba7070c0e981d70ba6057c0b6880a8ba70b2c0fc8063011e3f947ce85d31ff9468e7ff810103e2229c0d186070bfe468c7f28ffd1fe2071c26992b49fff040406e82dd03e2068c30385ff1ffe468e085816d23331e2c8d04fff9fca3ffc7fe81c709ae4ad22b0c1010ac20f7c0ea81f10b9245c69e981c0a0f33fe40b5918a9dfb1f2c82a816b1f3915862b082cb03f23bfc94581f90596158477f839305021f3495081c70f9604043ce8efd01ba074c83c939b25f53bf62b08eff0f3a07e4165839305021f3495081c700c64ad426187cb020207c47da81a31dfa1e2c028810b27ca4fba3cec1f905960e4c14087cd1012071c1ea83bd07560d049c58fdd03a6055c08580170f393bfe8ba816b1fc91f2e0b2815f1fb9158608083e10ac207540f885c9038204041f0856103aa0b6c0f885c926b61f2c7098fd48f9707540e2815f02ce3fe47fd85fd263213247fe456182020b2c0fc80630f9615847f2815f2236417a2b0c10107260a04965856122364f1a2b0c08f02be15847fc47cb87c204048b8801700a21f2c7f2815f259a417a3e5c2cb03f20e4c0e39079050203743e587cd03e24b649508eff27264e6a8b8c3e102020b2c0fc80631dfa4bf483c8fe51c4a057c82f9351037a3f5283cc2cb03f2018c1c981c7256a0a0426187cb0f9a4b649508eff1f6a074c0eb9075099241e27dac09303e2038c034939a9dff057c1a48fb504be475a77ec101011e037416e81f1037a0eac77e919f1fca38948d2816d099646842fe873923460acc0e480b510e2123425a883d1182466277ec1c7256a1e740858ff909963ffa402c5cd0e711de616581f927c104963cb82cb03f200140808779024a4ac47438e01100a486c16581f900c6023c0e181d503a6075c7708e791dfa174e1c9810d0692174c9674125859607e40928e871cbe45c40d193e70c0e17fc77d8efd02de058c0e48ed71dfe39e28b8c10122e249e4871517182024d4473c860702c63bea092c2cb240e04947d49087246a068c7109170a46b3abc84f816f1eaf181c8564125a40e0b2c0fc812503463d5a88bd17502de46827abc10126f645b47ab4125a40e040475781248ef300140808797059607e4031877925623a1c7008ef9222e201490dc1f1034606e40dd8e451c4242ec74d50e39dae0b2c0fc8ee127c60e4c0e3834106f248d285dc1010e720ac4186480587be3b841a1c393100a0d0a44bc5e50c111de600281010f2e07e40318e1b2176438c7438e5f222e3b5c0b0816f1cf23bec034921b03464f9c3bc8896a437445c08085fd03e23bf41ef81c909924ad477050e3800a1e5c85d82cb240e438c7d4909f064b421c12e832522e34dec7a450e3800a1e5c85d90e322574dec44b50e3a40e0404092d37b24f20b2c9f493e5224e3dcc09290e2a24f07e49e0825d279142ee16590bb1d0e481c9bd8eaf210e3d240d18e20a1770f8470d8101059607e4031808f2176397c88b81f103464f9c16d93bf1cf207140b18efb0bfa3bf426493b4a22f070c0ea81d71dc24fd477e50bb8202481c9bd916d1d5e068c7abcf5720733dcc71090e29eaf1e2c9e4810b1c42) (q (ReplayFast.packedGroup 6 0x4c86207840913694c6e248848f1e31401e803838aa6331d2c69e53098e9a4bf63a78df2a5a31d3c6f252a99a664a263a58d30a3af212c44550078e3a16548eb87312512401a83fc74f18e9401e954871d23ae07540f885c90b2a0eb404a818f259a4b427d1cffd1f46057c0b6907f0d16411a7d1d00702ce3e443458fa2a00f3f3c3459006a5f73c840b38f08a5f31aa43568482a5cb058c73652e39cde39540b18ecea5a30f3c2f287410c1215c426f93daa55307542ca871d03e2172404b85e50e82182404192a9256f01b42b852a98e3a075491685950bca15c4945c4e90e810d5608180f51e3d0d361a686e306a9492e38e924aa5130c5c1c1527d806a1244051527988ca118483446738ce6094a925c5950bca15ca8ebc1d523ad48d616d83d2a45b025c17080e2a43b1d543b4521b80b200c28ebc3d305d24b428e3c3010d6a02b415d51c58c921ac435980b8a3770b0c0fb829704f946962af91a383b2045c0ac51a189ce113a890c4e12241467e0ed83a305c20f4a8ccc3a30f9d0c3615980f701690c1618680cd060945d63068630a2e321fc439516d90ea18c28a5c25f244945262e28738a28f171429d513f8a2e16d20a3c111033105060a38017028144ae288853aa24f165c881512187f2112a216c62f10ee222a211c423003610b288dc7ed064d445e37e8648a20716fc288853ca1c711fc21e50bb862e0eb2858c84910ea18bc3728524a15f14442a050ad84560cf2855c317067942a620d8540a14b143c29f509f8a1e14f2843c8870fa141ee20d8648a0f349bc978505f850e0eb282ac84b0ff540e630d86a0a057170423f85b29fff170c7fdc1930b693f9642f884b0a4d3f5640c883e826f04dc2a04fcd8c3e18740184fb583d607940714f8582720cf27c1c2e90dad1a5636b86950e713e063fb87a29ee70a1c3514f65850e0e9a7abc31307393d360fe828c9e93183c3494eff8a16169277ec7210e913b86031882710464a349618009048d3af604980f501c53abe00b82309d0f17042dc4e3187e21122712d35d0cad388e02980b29c430e4c1e14e1d866e015411b4e1b8ee6208270bc0ef01ce03b47b24e1388824d9c03d4e0183ae040c9ba4a9b80c21534455922d02a9216e31086a08f9703a4249804124511f263d9916b08c6457a3d9c45708ba4592023c04701651eb608b92cc8f2f1ad425f478b8b5a1e623bcc7210e85194607e80868c9b1914213443d8a2e16f42ef85b2886b04440e881af033110c6119823506320cea1dbc0eb0082125405241bf8d5610f203ec199033a047c2d94005800a01f40df90fc864b0c1c157c0e10a0906fe0928ebd037e1f2489a41bf824a3af41f08325037e0abc12f90c3066e4e7c1c690450e5e059c8a441bf9c3a03bc0739147037e3d72157c325055e4e7c82242af824a3af484b8325055e3d7401a808d038a04340b3914908620edc93e913a876f0b441db44319c3a07cc0fa90c300aa0cdc44c843127510abe1f08101011a4bac0dc92bd055e4d4489d90c3208a4ebc16881f5007204341dbc34908690c9608081251d7a3f340af816d208a4524192825f21864be488d4325a12e04042fe914b0392181c8a393510b924a247e68037038203bc0809097011a018c70e935b22761ce416882b310e21d9c03d8461227e014c999412581fa021203ec0050f2e0494072807d00ea03bc0738325076e19347a4909f0ef205ac7d4464d876e19343bc8f6d02e219423bcd2eb0372013c15982af1ec61c1c8fe464d876e3bf471187790c0e19323bcc09300d20b6c1ef808321360c243a082b30dda47f2326c2cb1f0a4fbc7da816d23190ede1db8f490c9a3ea40b68f56876f0edc32692b702ce19463038f828c9b4bac15993f0876f193430383b71e3a05b47c143b785964d6c9c983b71fc919363038ffc864b42ac7c0864d20f20c940dc87cb24391936718864d20ea057c0b38ff9238a4bac15985348c9b42ac165935b2726467a192d18b0ef2467a03ec07d064a4ac4743432580fa193409280e50f2e216c002407d8c9a1e5c165800500fa3a1c7d4909f240e0c9203ec64d024a03943cb800500fa181c32881d30f160f7c0f885c903824dec72f8ed702de3bea3c5c6070596438c903937b27d2449c88b93e480fb04940728797000a01f470d81d301d61e2c16d83df03e217243d68e011faa39123d6c1d301ca0f7c89581f08f17049400287971c3603ac32682cb21c6481c3c58e131e9a09749f4478b8f2e19349bd90e28c9b04943d6864d273e1e2a3d6c0e5010a3a1a3c5c005024a03943cb81f90c9a4d440d185c9277e4f9c9bd81c08c9b01f409280bb01ca1e5c0fc800507c219349588e790f5a0b6c9ec464d8f16181c326478b9f3a1ecc8b692a920bd19360868a9b0f1645b43264a9b83463aba326cfe502c6468203ec64d024a03943cb800500fa216e8b6885a80fb02ec072807d07c239e477c80eb1c8a4af43d6464d824a02ec0728797059607e40028e1b01d6193470b82db07be1ecc0ea81f1034604348c78a9a9c2f438c9038e1720be4154815825d0ef1385e9bd8f1d02c2384a326c0e507c24c9c32647ad859607e4770839306921eb2326c0e522da1932709d18b01d63db242dd2b121c51ece9db8e788c9b03940fc8e1b01d61932328c6511ff641dc0b0918c8ca319440b781691f39) (ReplayFast.packedGroup 6 0x84604c8097037e034c01392a3052a024c1088899013a0f841ee8e7f0b7a171c4a990cb08e6027c7ac8e3b04c63d42239c099012e236482288e8843b163439342118422034c01392a3052a005404b90b3043a3cf485f421d81a64f22108c0d3004e4a8c14a80c7012e02741088ea304d20c1c87c421181a6025c9e49412813b031c9dd40899296241c9eb81ed01a6009c9518295018e005404b8095046a25c4044891111d625dc47992050b7a28040c194068113025c04c87370d4a0a540138015046a034c95180930112025434488d111f2231448c88f3043a08442de890d03063d048069089212e02740a7814b08e61d5c84c82d309a24b0a479c09707ba23ca344c09701321cdc35280d3004e4a8c00a8095042e420486190b3218e254c344863110fa1f6414f8f3d84c6484c74749719296241c9eb817313fe07b44b88f3d052a009c00a8235012e403c10b83dd21813cf614a8027002a08d406992a3018e025c04a83b11e7a085c4758977240a16f450081832012422279ec0c7002a4ec490994109297034c14a93c9120e07b413c8737052a024c0128015004e0f7479e83931ec23d2c90f82311296254e2de89529e7b1cdc14a8093004a005401380951e863cf490f8231129623b42e285c713ce275c094809f1e15241e9eb817313fe0a5400a83e107ba484c4838e7f04f23d0c9d58f3c9cff034c01392a3012e025480690892122425473f8349281d241e00a921307ba0f840f680d3004e4a8c04b83890e124fdca069411120e504c751826921f1241e04c809511a223e40c1890d087a16e42db894f1216141c2e890fd120d504e12f825b1d69504606980272546025c85990bf11e63a3ca07c26311f1503639c8015004e0a5432182349eb3024c04b8f59034a3f2a9fbc3dd07c20a54049827907263d849d58f4a9ec30a6c14b8f60a757026400a8097004e08d40df93aaa19723840c189d09e87024c04a829b052e3d0a7a5cf4b0532432a9d5c74b1429496604c809524b142163a588eea01f1d2c50549718e9624824a9d3f711d9252e04c8015012e009c0df86a7046a1bf419e4945909e22e4393417383da05ca4a1c4710d1923ce8609021069242ca46bc4710b4105ce013802507020c849eb817311ae25c44798127128523ce00a8381018e481447948fb8b2623ea479c94f012a049c4a288f312a6060c4a5815302c6057c4a885931d15252e04a8e6700f2252a4b8c015018e481406a802911b223442cb88fb11ce054c93388de91f71c0c80748d782e6009400a8381027a009c190870306b24f5c06a8029012e025447d88d911b6235c18a83290fc61fbc2cb897111ce403e287871d242215d24b8c3152755253e04c80950b7e421247dc8fb02e6009400a8381027a0d644b0894311f20c4c19487eb0ec21ea44a7817b00f2259a4a7c57b2206069c0c1897282e70e041ac894f02e625844a1896d06260ca43f587a9109e236404c8095034e060c4b985bd087a16e44b88507201d253ea068129024e253aa06c8d7025623929d5c71702a650441a8417381a6009c95188fb11b60c541ac838111ae0ca43f5876111a2009400a813d018e48141ee817300f2237a47dc025002a0e0409e80d3004e4a8c063920506b24eac4a288fb06220ca43f5876107ba50340b9c1731cb20d24728540d80f2261a9d5c025002a0e0409e93e727ae0d641c080d3004e4a8ca0680d50052165496d85e5275615c2a06c315012e0254a0783290fc65034a088153069227c40c18fa4a8233e441c98f8aa81f02544a989510306054c7c5540d862a1fbc3fb8399030627c4935c71724d54f9e04c80950b7a49662f185b6a2771424807c5810a4d27fe9eb8993201e07b44788183141216f44c993d7201e07b447881831412261404c809527ce16dc2dc89ff0ba2141c28889ed21fb1c5c0a985810252154492c8526a08b09e4238913b208a0d2487e540b8c1e09e42388692a813149ca02c32921071fb44284f3d8126025c04a8f3d21020a6484150858a2216e2807c099002a025c0138095280a0a548079085046a06fc50b827907ba4252842d00f280a034c01392a3124a031c00a8095240a50241ee9084a813026404b8095042e28340df8a1704f2501e73f825f211150164c283151282403ca0250098692399c12f9008a01f034c01392a3076226141f08925018e00549028095279e27fc0a9900b1cce098c80754058126025c1cc87fb10ee0f8415d82b70d661abc1078a0d27f2285a9ebc0d127ad500e2e88744a803196c38053ff84f20e7434793fd911a1ff29fdc21722e94fe63078630a7ef060c50153f58c26224a9f8c7f90fe14fbe1b588d0a7d31c2439c53e78132025428b85b8a7cb1c7439849918e9626429f1c2d927b52ce65a58b3908162ca2105c20904161c029f0c08f05864bca9edc1fb04a54f2e26683eb088a4d5c23d53c982024f1e1f08302a78313441f5865308894efe3298442a76f121424585c1227d4ed604884cf10e14ebe16881cf2585087e12f81f5043d4e76080939b83aa038a9c9c5c709421ce29c7c3e106094e2e080938783ae038a9bac4e9089d4d9e26d8504a6bb0b5c153935b83fa0a2a9a8c1d505b60f7c1e9515b87c20f748ad52b780d24ada999c5171ff54c9e3078634a643016427849d3a45a038c04a83ac93574c844d5840d13a5))) (q (ReplayFast.packedGroup 6 0x4bc43f5884f22753d2e84192f09e8f098c12f90c89e8b1acc1158f43a22e0ce27a0c82d10b1244e33c89129e7f0b149124f3d8ea6091a79cc3e708aa10fa799c1f51e4f0b4c1234ebf89f243ac4204ea38036008c014802f23aa14fa73fc81b106539b6274844a9c9b18843544cbd85be0aa41834c2f89462a5e1f984828b5b16b40d04a15840e4a8a508c29505320a3475f4a0f8b3a06221e1c1cf05aa0f0a505c1c5021a0552504c061039a4bca503c4010e01280e0898019063204f24ffc2cb049927de0e5815493e30de41b88aee93cf108402a864893c7139434d84010909252e2c88473273e252a4eec88d10c1276e44387e293031c3438787110e961d3465793cf25b60ba463b83cd197a26044bf86d303de038a4a6c7ed11761c9a471c8e3024e04ac54b48e394a204a461748d5929a235409588e2929b04a4093894c93af3ecc7dc854b1f19273e0358253004e038a4c9c58702a63cec83e849120ed217618a818324b906a642e81a893231c7c3a0498f8a26109a4c6c40d0a56213442888790fda18d4373832a93171034371c60f0c5d1b8637086e32811261628b85b3224215e24b8c40b0c5d25860ea922c929f11fc25f4937892e20ee41d887a885b183c216868c926b0c6c099833c92631aec309868c815f1ad405782ba925306b493485289223014c05c48ed8c5a19fa475c089000a23ac38180d501a6026404b867f037e1acc36b87390e321d042fa873091d7034c01392a3000a022406a8099012e19f40df842b0dae23ac4c08921141e286c50a836b048243ec886868b222923ae069802725461d2c5088985124a285c4af82410d760d7488a48e98c1e239e31888e5a23621f2215c093012e1acc11582bc800b001421588db9322264a469d04921fe0d248a7442b800a258404493d70132009400a809503da254c46d898d0856165c4c5813f0a1204a40a990fd1f163e742e8859d0c0616dc4c7442b8112482a002c08927ae10ac0f688e912a6001449a920b11a602640128015012a165c09f89310a1204a40a990fd1f163e742e8859d0c0616dc49b40058112254c0f693d7000a239c47288ed04f2482c0638025002a025c2cb813f240a054c7c8904102d639b2472c95311ce031c04c8029004a005404b81bf0e3223ac398859711ca04fc46f92050852054c2068f991cea05ac8284005811224444a993d7129e166c0c1920b012a024c4b8809f012e165c30186070bfa24a4002896913ae273c4e8c27902a640324b4c099012600a400a9217097100160638015240a02640148097012a1a1c0df8903000a10a44e7815312d1253e044891112a607b404c8097012a27744ed8279000a253c38c87310b2e026404b81bf27ae024c01480150852278c2e385bd0c0227c44e881531279278e48193d70126009400a813f24b227c44f189d1013e04a40a98f08929f254c04c8095140627dc4a785bd0b6e16e44ff89e693b7276c38c86030e6127761d887190e6217f43a249db92a60c541cb87fb10961c6492c873113e2165c4f188f1825244ea474c1ed085623a404493d7128223c44ed85c713ba496450449dd928207b447880d3012e009c04a818313ba285c13c9093201a0d14951908893bb026404b81bf0d5a1a9c310867a93b74f5c06980990126025c013809513ba027c4ed8279142e4f9c504818312e2094c500c6210d921aa24edc093012e02547a0818327ce28224bbc0791da525ce10b863692db0c1c1f149698126025449e89d1135a1674733901908c2404a49ec93d1e72123c799493d8922124c8334929a14640741a2908e9223034c486c027254510ae474898501124f5c49e842b11b3165c905442b83da23640c189290132024c0148015012e02544b6890d0b8e25a404f8f4104f225f40df897708562442486c96d03da23640c187031252031c0128015012a243409f9205025239340b28f8a92a716549f2493da7ce25ca474c8e90e962602486c093012e02548498f4504f2027c4be939512d123a6044893d121a23a24a5c50f0bca1c842b9490d83da421438391490e96253c0498095140e060c4868279142a1ab44ed809f12963d12486c74b012e02544a948e9927a07b4474908501124f5c92c890c93ff174428390fc921b24343a58097012a240c5038a15030609e44a9d09312970dac490490d8e9603540698099012600a404b8027012a276c503809f03063d044b8827904a62854364862125f21a92481c099012e06fc0498029002a1ab44a548e9811224f40f68099012e16f42e3895304f2240c47488e108e24fbc89a490384f2025c04a890d2196424c1b58902921b02640498097013e3d747ad847106d624324a9c93d03da171c2de895292e33d1479383451e7d254e04c80930052005404b80950e9623bc50a89eb140e276c0df8183013e10ac5058911881e3d1a450c8a111e7213c2924173909e2282044c17313fe02244798911127b1d2c49e494b885212fa488c3e10126025c15d82b70e6e1abc359874b1302285438883151416183c1078359004e38749fc887310f21d6445b85070e4e15ec2c6853d13d5241e31888f990f21fa2479c173132227fa462c31124ad1a261888328811305cc4ff8089132111ce2e28591213d0846362886d25e502269eb81ed120e252c044821111a200541f083dd242639fc0c185bd1219) (q (ReplayFast.packedGroup 6 0x3b3c7798e7d0a9a14146fe86b50d5a12c4499828d1fee39226fec0671c0a1ce22a3c4a91422174495b80db01b20324036806900ce004c01085050a8e37fc7648e770a921ce435a86ad096224cc1468ff71c85151e06480db0a0a1744033854708aa38346fe8ec700ce4adc06c801300421ce435a86ad096224cc1468e411fef4e14a144e0da8465082508c06d00ce28447fb8e0d1cba37d473184552842396a706ca111fee401422b845d1c1a50847f7500580da01a48028f9aa2fb0f849ec4ff780da3fdc8be8ff508ca3fca8bec45d08b640027fbc06d00ce4f5c72e4a1180da019c5088ff722fa3b5476d8dfb08aa404c769517d80da01a48be918702ce414a8becff708ae1174714917d202746fc8fe4ff780da50dc7fb845d08b646427fbd18708ca4612508c4a928322842715ce2d08c6389a701ce2b08c2389a508c5d10e72036c06c80c907c2182499586b5061112a606c8ff720262844254845b08ae11748da8e03235a480c8c851ad88b6115c22e91b51c52036c06c80c9235a14128dad43b236a17dc8d84e03942212a47fb90131c05400e0fc92249f1b086c1978e3391f218da701c45708ba38a47198e029c53508c7144e3388ba115c39c91bf0bfe46d2701c45d08ae116c035806900ba008c0098021225a38cc8d8919120fa45cc39c921701da098c320909321ea109c7c68039091a1ad425a8f89053a380ca1944a99fee404c508806d00d212a4801846502ce41b2801d00300da0364034805d0046004c010918720de46f4716846101de46aca1d921721de00e4a0787390c82480c2138f8d22d612349c986b5096a0b148dc8f7f098a50c28e1c2cb259146fe06d80c9275512a65088ff7202617fc25451ada41a0c1a717c99905ea27a2703c2eb04c64112254c0db019201b48e18e2f08c611948d691bf09525052508d0131fee01b40338e07286e284477990031de2117c772806700da008490b8e99287601a473b8dff1de2036402e80230026503c39c86412406109c7c68ec9091a4e4c25a86b501e20b147778e43098a00fca18c29d1c0648a2508d43700ce0364035806900ba008c00980211422381473e8eb31e02114c775943b242e3a7c0fa940f0e72190490184271f1a3b3c24684b50d6a03c4162825b1c9200fc14e94311c0705444994a11a86e019c034845908aa39ec774854b2876019c70180d90046004c010940f0e72190490184271f1a3b3425a86b50d5a24cc5088e46a877008c00985392873171c212543780da019c76a8edb08b23b62703cff7202617fc7035435853a4a12a19c2c503ea0a74a18d229014a10dc3ba942fa5b2091a6fec06d00ce38146ff84551bf950b612d8f3ea85703640338021052a0a2ca148e39052e38eaa14c299053a3a3aa13c9f913360bd449954258d921d0a7c6cf8d203219eaa11c02300261c1c38284289c0f01b40338f051dea116422a8f031dda381c254c023002612a429c84249c0f019c0368ef51e0a115477684591e06381ca10c0db0192505639c93ab89561412809c607202546ce29b93aaa02746cc7fb80670046004ca0a85fd1e06114c8098eeca8370364064830aa757506c9d5541f898e019c02e94211d72023c16588710ee2507c34280db0192019c01180130d621acc32180b5090a3a5c7208ee705361244052542181b20084a0e828d283f1aac342541d8d661a12a0dc5372125506600f80130e121c1c0a149e59df2124c72349c99356272420589e4a82b46cc033806d0bfa3bd28d9d4152365505e06d80c9093a1412a0ac45708c2181c03685fd237d46ce8d98ff6a02714dc80954138a0a50463588684a81f008c0099012a367008c00f8013236614dc2148425281b04fca03c70527df1ac48f351b380da46cc22d85fd235946ce30385fd2365404e21484250d624eaa801c06d00d6449480991229fef400c03680671cba4fbc7f984651fea17f47fb53ef80ce01b48018e5d1fee01a47cd85fb200b059c7fa5003a7de117422d9407200a181c80154078bfe17f480053ef80ce399403393eea63b019c0358e5101b2032416882c51cb24c7472a53f78e4e1d6445753ef8bfa17fc9ebce6308b239829e4c7e90f8609c29ddc6fb0dea15d29d5c01f0026050c09f92958e12479a92ed2570e71496634286830c32192292bc0d901921a143598306a12f0b1402e92f3251a425c12252178c8a38727c6c7231f1946263f2832ea29f172c84f4e0d8046004c38387050852383289ad1852237115c8bd49d98e0a1ce435889d8a153172c854510187d611d287cc21b0c6d43ae85c8ed4a1970de447a50c7848240ca861c00f0002384a860c60d0c5d42fe2309062a173116c2309176a16717049f450a380da428c22d84611fd1428e03680671cba114c72d509984f2410284bc14f02964a5284ace1b0145424e01180130c8210a2847c96506d223fa844c45b231142163598738a1030e04905501f8a96407a822c06d00d6019c756901da17209a488050198e3a3e32809c06d00d6019c22c84651d59403e0628326a01b096c12f8ece91cb23948ba50099c9e058c7344f9d84c605b47d84f999cde058c72a4f9180d601a40338f911cd605b47c74f9180d6019c0b381631ca13e3603680690a1e15d27c5c24d0f1a05527b0c16b02be415a7aec7e506513d6e15383029eb3170c39c4f518256) (ReplayFast.packedGroup 6 0x7c477a83e107ba181c0e68ec91dbe3bc416280f10692132446492aa8eb7019c03680690ac3058c73b43098486019c03680691cee0c240b18ef28787008c00985c528710c26033806d0ac23bc412180691cee042476a8dff02a6054430185fd1dea1cbc39c941d099201ac03680671d5a0364064876b07860b141688ec922b60c221e1ca1100d601b40338ead01b20174010878325864a8440492d90eb63aec145828d071e1a6434b8eef1dee283c1e18e8507463b7a508c0d900da019c010808f01223aec777869905191dae06c80c900da019c07893c71d911d6e0fc82cb26b209322b0c06700da01a473b85ff0c0e3bd42a48ef28a8f1bec2a044f788a63ac2256ce4708a63902254cec708a63b32121c243095a151c25480d900da01a4033805d004213dc6fc856114221d6c7728e771cba181c39c81cd1de21dac2648e4301160104075849524063b2416284fd24521b7414a82991dee3aec34b828c8eb728442b0806900ce1d6c72d8e75039a181c39c8ee90ed61cbc72080eb283e00fc74b86430d091d6e303845309a6158406c806700ba1d6c3e581cd0a9a1dac72392031d9a380e716808b058a03a43c34df9848612b42a38df580da019c76a8ed308a6181c76c44b181b6032425885049423007c00986010b8a172409f875a8f9701a40338e7508a639ea3adc067214639822b0c067003e004c3848707028637d227bc243095a151c036806b00ce3ab47538eab08a63ac4300872f00ce01ac6fc85608487151c036806b04861d6c23084f70c0e448a2b0c9fd0e7113de2a3860709ee090c256854700da380c29a44f78eb61184121854700da00842b08e1109ee07e40fa8a1122861f2c8764e1180da3fcc508c72f13f915863ad8461095a151c0368607226913de2a3875b08c2090c25485d101b601b403480230e5e495c4fe906d22d20734076826309ee231c342864b1e7e1ac435584cf090a15824fec0db0192504a403c29d014913de06d80d901ae032403680230026008433d86b10d561acc28284850dae0a3405a91b72382450c27b8f7c8eb7090c2568547095201b403491771fd2389c83181cd142246a407784c90e5e180c39c880700da01ac88c925722be098c162875b26b2091a403c06d00d6446401081f903ea44f487287cb855622623adc06d00d64464162805d25b24a3496193e1011644f47ba82ad25d513de3458806848701e422d8457095212b40348a1120ce3fb42a6890908b6115c256806b223a45ec2a28547003e004c2c8813f02860cdc873825f03ea12a422d8457095a01a483381cd22f601ac88e84d301b206bc0dc9203214e385c8b1808d048610cc79f44ad8a8e1f2c3978023002612b421285370952384406d80c900d213dc3ad845b0a0a3e7c2a689fd0e9627e23adc54709ee004c01184ad00ce109429b8e11095201a4725854d139a036c06480670a0a27e427a8e6089ef151c3e5872f071212a42e8806d00d2151c0118013095a109429685790df214dc2138645067912b62a391b30a8e13dc03384ad0c0e3982256c5470f961cbc2548e1109ee38a42a681cd0b8e134ca11806b24ba1d6c7cd84ad09463f147eb8ff901220fac1214f9b8c0e3c7a3add42309a612342e38e29039a1cbc92e86070eb63f5a714c5c7284601a4a108f9e93b312cc9984243858a098c076805d258601cc4119097088a003412192aa8eb7039c01a806b1f8a0174009802104c60b14a1992291f6e0a54322823489ef12a470884d30f9601a4033845b1c96153471480671f4e4c740348e4b039a123402e84f709fa03ac71a84b313b113f63ad84fc89ef13dc7cd4fa78116024471a84a31cbd3e6e033931d00d2392c0e6805d274d38b643785da9c531f2c9b985469c231f2c2a384a900da28447088ff300da019c72e8e2d0e5e01a47cd81cd099203bc0358fc100ba3e9c71492c30f624b64342862d0c8a3ecc01c825f03ea0884122832306920e1c1ee8fe29f4f166c03680671cba38b439780691f36073426480ef2846174402e8fa725861e1c96c886f0bae15142cc85c50a5a16cc9c9806d00ce39740348f9b00d63f0401180130c9a01e40a98fb303ea09127d3c0c900da004c0458091011a3c6c7f88fa70362128c0594e2d80d601b47e082c505a23f4c7f183db283538a606d806d0116024478d8c2f1fe1384670885469c3f09e48e84e118a6e503a706c8510fda0cba3e5c7cb1423181c2a347cb8a8e01b403387cb0a6e24ce72b8fdb08b63f7a3e5c54712661f2c7ef49339266019c22d940f1cad24ce2a3806d1fb61f2e0118013236610923d9c9810e4d151e2a38023003e004c2e385c90b8a10943e5813f0f651f2e00f8013027e01b403387cb1cba118c7f447cb88ba115472d47b380da019c7318ff508ae3fba2a3c4a90a8e1744304454780d2151c3e5845708ba38a43d9901320d11ece25487cb1422151c22b845d1c2215342e892b71c1a24cc3d94e1180d6383488f47cb8a8e01b403587cb224a118c70691188f97151c03680690f96384483784632026418a3e5ca110a8e01b43e587c91c3e50823e5c4a9039a151c06d80d9019201b402e8021058a059c71691fd237e46ac92694170a0a1e5c7bf91b90d5a133c14687cb1fef0a648a2493384c624222a3ca110952174495b80db01b20324036806900ce004c01085471c0a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf44f8494f8b82253a7d9c4d5277d3e9e07592b29efb04149b34f7b85b64e727bac50921f93d8607a92bc84f70b3413d48bf89a222fa45ec4cd117922b616788ac915701944554edf8b863b7a79fc20504a9273602c89cc8f6313143d8476b83ba1daa79ec2dd2405240e2e389028ce70b9c3394f398b864cca44fc0e7113d3cd618b83a69e4f1aac81c45ad83ba16b2782c59320311e2e0ee878a9deb1a747bd47b785be1eda75cc699094e0ab475c8ef501693c0e24384850a220fcc2a04ef9890e121401783ff1ff60a4277ac01900360a3407084849ddf1cdc3a087470dee0e8c2da4eed8ca637d276fc1930b6d3b2e39b81931d7716d437f83ac9d730334067828d005e1212744c4eb05c6038a742ce851d36098c8684e8584b6097c7654e8389ce15647184e478df20e9a721c21b054538be0fd92a29c5b04ac89d4e2b843218c2714c3c90e85389e16c82569c2f085c138917510ea1f0270ac02b002e08da708c10f002e00b4214914f084d381e0fd82549c0b31849f64e03a5f21a8a6ffc3dd200d37f618b83a89bf303e405b4df789ca0b8c34f86d69beb430c79e49ff83f227fa528c5eb227d291e02a81449423171429e416f82de392a4fec0fd061527be1d682a7247d277e207840d164d16b608f85ac808f03cc02349cd854e191449cc1fd0469235628885b49193189401847cb87e24e923d8c3e9091e11d23d7c6631cd91d6e80e82630eb513de07d80848963045c44e44ad895a12c451d8219148d12c610a821714a112b650e8a310436287a0d9c1b30b7a066a254c287057108860fa824504421ebc3da43c39cc605947d0430988be125407584c707ce0c2479c8823108213e2184c45f092a0104075858108223f5427c42b5810a484c067801b089106163298f2680bb0ad402e818506121174034845b20fa115c83491bf1c2a47f2184c06900ce37dc73e845908aa39ec8098e74856b181c02e8309030a0ad439788d5030a017415a83c30f610ad603487cb08ae116c83342438b96150202ec24302be12c430382430246061418484b11192273403680690bfa017437886ed0af101760338185119212c42fe805d1dda114c781405d861212c449c86030e72061426981cd0486232427b83090962048c4e684730a8a1cbc06c806700ba480c25482b51c0612b215ac0c900ce004c05a86b3055a0ad44e4867b1dd23ae474b864b01e2023c49349398c061cbc49c49cd8e5e019c2cc87070b8a150428886070bfa277c2298eed0a9a24e44f7845301b603240338023002627342418ee7092216742568e8313e706c405949df8bfa036c06b80670046007c7818ee90a9a27bc49c89cd09063be42ce84931d1212b40d8819a9273504439c492f8a161492493c1f52859232625883090786232246ac6410d09232e3da82469193508c39c864126e51ec6a1187388ed716bc0cd44f780d6019c27b8eaa89e7148438044b18486057c121816300ce381418481850486048c06b80c909623bac2298f0109e607c430285ff0a864adc782854d13be102420689cd27de27ca279c1230c0a47f42a188d48963090c091830900ce38140358eb301ae008c00f801300420f0c25883e107ba07b47678ee30e720d248498641220614f4213819b0dfe477c25a923d270a50ac49344b187860614033824302460c242588f01098e01ac75980d901ae032402e8023002607c40d18dfd2406424c3208ecf0a7a427c21382c501e247a424684b5284e39240a8808b007a4b1a258c0671c0a404a184c24300ce0c24258815f02c63b6a258c309030a01a40338e7108ba4162184c24300ce061403483091ce2116c3038f608613090c0af8df500ce090c0af8dfb07861ce48498641043f165c34241858612090c034806d030a057c8294185830a090c184815f00da01a40b6906e830b12c4a11824306122324036812300d2181c39793790ed6057c03b906d209640a4465905d043e3cd449c81850362042c80a421f80d201b4035815f206e00dc02e808b053a13cc09385fd043e41c43d884c9275d13ce14e82c5246224bc1ea87750f62087c1918384830b01a4036806b206e0b14a11860720da032402e8013127206c40c290150f3e4a8404681c70fc21e0c27984c505f641ac14a84a3016924e606480130166180c998418580d201b406c8021034606c480a81c725260614821838f05160ab429a48cba6f21cbc465492f853a0282465c0d901ae0f741e990ab070d12c618482430962057c0368069217e41b2258c8c900da048c06d80d90192008430387c90c0a17fc2a192b7119612c428286b10d6a1ab414688d5284e27f449c892f081a15f48d549fd80da38bc2be8ff71efd23560f688d5070227f2465c60500da1ce43038e2a91930364901476b9c0e01b4822875b84be433a184c06d00ce090c76a83090eb51d5604781f90ea91d6e033806d0eb63bcc06c86070bfa3bc477a876b11962844033806d00d239dc0e684c900d63ab402e82c501e24e9a3b5c06d00ce1d6c779860700d239dc2fe8ef5039a3bc426481090ed607b42e4806b1d5a0364064859111923a149018ec901e222d48038ede9423480c76448c980ce01b477881a300d63ab46ff80d900ba06c47218739011600f407590931dca4acc90187711d920b14438476b80d601b40338ead00d239dc06b80c90bfa) (ReplayFast.packedGroup 6 0xc441b0900eaa1309dc35c868ea9b722c443a884927f2536c29348578e2e215aa83c38b0f0954168418528a927524c3f1485782a6215aa81c40f081a353aa80c5090c1e2282a7fc31106be4ebaa7ec8f9264d53ee10d93790fd221e487c54f9843653b242bc8570b45239e38c873106b2239aa76c3110c1e142438b94eca287450c99347658eca21caa0cc32928321542a7bc07904e9505e0959416a9eb142ca79c40d0b164d62a78d3312275518e0159462818b086c188850d0e2e03149bc54ef84360c44a76c75910e64fe2a75c71729d30c4406254e789ce4e12a72c40d1141538e188835f294d2b3610c8acca9c30c4438b8892a9bf164c84f41738e2e05ca998d33110995376202846d0971536e091820f0679429e85394d6a9b3057c8274af386e22bcaa6bc60f0d1d535609b841528c1534e206892ea9a3086c47454cf86d22faaa66c7e50f21532e30987150d7653261208656a98f1e4c2758fd4a98b17b423e85b6a987203c3e9829e90af215c2a854c19dfe52fe4ee868ca97b00bc29054bb879e1e4c1718f34a97314a48a186e2a96f1adc39c449788e2125aa5ac35f20bb086c9df482f90f620bc2354f4988e2103c497905d109a05f44468f49075952ce38c945a993b32740a98da6a96351041d6802b005e148410554af925e52b68a18636a95706bc19e54a987160ceaa04c3110a165022a53c12b0651529635c85d12709528e08d815aa9431c7c3a1549f8d7252761d88792a9370bdc5ce54998a32495aa4bc05d137d52562718486a927497c2d1542186220854a1054918ba2523e1d88fd4a91b1ae49c2548b80ba26ea9d7c12b275d49561e49254a913138c24254878812491aa42c6b90e81496e92d91d88ea31d4440b8412a8d71684a3585a4928b251449754838ba21682a40c1c101ea02d2a3fc50b23b151f600c802f08493ce62f58f38882f105c324437b86da2b641bd8be8a8f70bcc14f401d87520eac00e831d28dd252602e8948803b025400e946ca8df51bca325479812a009ca205477a0b23b6c0af8fe0a5670ddc1b892b2a8eb121ca39c4e309ca4e12a35c17d28d551c630986bb0d1d51be06c828ca8db0ea41d5809728c151ae2e89260a8d3025404b83aaa8cf054c83b5465a8c200c4a31c18f2881518618e831f0061202e04a880aa8bf187c1064af386be0dd4579525587560ea404b86f924a949869309454a5674acc63c545d87621d12260c4c1097d516e1c18730a4ab0f2492a83ab28b30b8c3a15457874e3bd4380545587921d12a29c41b28a30fcc242544f842a0c9aa26c50f0b2614ea816c4e90891409e813902d08c2114c74c502da05a15348765027a1ca153481354198fca215242bc85710bd3f8e7f19418a027049c809544b813e494aa24cbdb1a664d9c65c54478dce0cb2a22c02d003604f2a21c6250e0151061d683a905c20a32a1fc711129a0c9aa1ec15304364092566c21b159950ee37e83a6a4a70c44093835f24a606aaa1cc057084d50de0918688920f241c19754338b7e144402c80550a8150c628588f2a85b1424479c40d131623cc43d542b881e4172a14d2a30ced509e207840d1a99508e0958526a8430d74193541f80b210a2858c40f216150762079359a6b221342924ef980364812777c0f501613b2e39b8ecb1df213947774f4984ee3d22a0cc3c91c8d505e2c5898ca80b501429552b5a56a21eaa0ac40f0dc5504e207862e832b06541e8938d0b6950463f4940f90f245d29f7c311018a40529ebc3110e2a1d629e3c05d135d4efe18883268b6316c4380531d83264c729d7d4051c594eae428879502f54e9e0a9939d90a21e540ba53858e321d029bcc31106b60c9a998c60f26614d9e188835b04360c9a9acc8790dc54cce02880b8940f0ffc503533190f218c298ec5b50de21ce297cc6f70b694b2602880b2a58f23e41964ff186e63fc295ec4d90c114ad6427852aa5670d74592529790ee18ba949c6b907621d1a937c51f032e16d2930c6f92479497620792449c8f391c3a252578e421c02918c71b0ced130624584d9098104de2e5841d026d485e088813ca3d327144c1835b00b94706931839ca37f31743a68c0ca3730b5c14951b7805a006c0a151b5911a3d228d9c01b046d46b68418524a323048c19451878e9a34f28afc5190061456e2e3930ca29f1c7c30c8676a28b49bc9975143909e21ea89ec71f0ced44d61718746a1fb1bec37a856e83b30764873c1170335436e45887e510920ca485fc6e90a4d3f8e1e48fe2a14f475c29350058e2a4012851c60f1c55425e84b836f06b62c1284bcb2306ba31da849c15324cd41c6018831f20db146c380505d8a163bfc9308524a0a703c486d50459b7a1d3c68d5043980a1d3c61a503988721952349c89311161a4a814c40d248d40762248676a03310e47fa501586b61a22809c3610d11107e20f822d845a1922803cabb025a3702802c89311153fee606874f18b53fde0e880e29fe71fe48e84ff186c231d27f4c20305be0a4a7f1c7470e8a1c7c6fb4fd7819a032c149802b03313f5638c87449fa707f411b4ebf81de3afa326c0590c993ede0e392969e8f071c95a45db8992176a54dc1cd153538861668e20918703bc46141b383a206ca254c6af0951201e01f8806941f09947a3475580c61d524b4c5c712d127c60e48a0e86fb)) (q (ReplayFast.packedGroup 6 0x24ee3a5874d1a3914962078c0a818b1494062893b1bc224ec4fcc317063e1be437f85e525b64f3c1e783d103d6172450281570af225749b2493b83da0c5c18786ff112227a44cd89f90c1e24eca9a92b3294e4acc3f1875902561b8249dcdc90a1224ea4fccdaf179636fc6528d1f1b7214344fc4a05802a050c40540c5933e03124d0c0791d3d267e4d093ce818b03144cf498d825626324cfc3170dfe22440f690451ff634844cf8be30e9e2e9a4cfc21b133e36046608d3d081a4d9c841892e933f1d3c682840d295d03160f680c50c1e0c5c18786ff1122267c2858a05214e1d3c5ea8bbb171a2e42502ca050436450c2068bcd0e9e35a41b893ae979b33f4a768c6c940b142c3078a05188230845fb8b8d8e2e5392502c74f11e6300a4cfc60f133e2f345c68bb30a121c5c947898a933f267c10d8a04933f30243a78c4a818b0c5c4cf80c497931aec81c40c5979254f43079043018a344c637850d0c69267e37f88918bc63ffa292c5251122267c6978de113d134be8df88910a4a267c6978de187924f3a697cf391a5e142c7a488f31aa134be2e48d2f1bc146fe448899f03da2652448c8910a4946b65f3821b18bd450e8a1892ea14f2e8ca188b9c91234f3c1e489a1112227a697e8d3e9123179489a92db0d724f3c1e489a1132a3ce44f48de10a1622444798bbc92bb47a44ae48918c1e215ca3c889102fa530423690a7125e213443c93270436266a853c405081a2714a624891a8c61724a2083ad003209dc0a194d70382222c448809b10961f6472194d29bc32f6c6268cb91aea086ca8b8311081a53f24f4cf39279e26841e492db0d72251c28589e9214d269e4d3874f143127a60f581af1bfe0cea4d0c95303d637fa31ac7170c6920560a9836520a21cbc834470b906220fa31ac60f29dd14960f685c90a4a1bb439c86b70e3e1c643858ecb128e54d431a89a11a7e183c40a49a1864627a240acbab18f234ec10d95128c6b1c6476589472a6a265438f88150e9e18d469f48158e32205462f485787a2062c1d448158e32376ca9a8815035e52a240ac719198a48fc19c833d06b2048c9d385268c6b183ca3c89a71a56304463c8d411a761aec9ac90a7080a05f40c594c108da531489a85d110ad149640a899f0a4a54d431a8de113422f9469f8da11986103c8d693669343183c7a48d11178a365c4d08c969bc336bc5e58dbf1a3e183c4d08ca48c6b20544cf85250b92265431a8d2f8e1252da605c40d1aa118d66158f49237d14967658de31b722f6c6e48d990c1e14242078525109a21e431a821716cd284e2068972933f172435b930c92b3054c495c72f20a1205649589592a6a2054384899b133e27a63a789e893f3183c4d049e99be62f9c6ed950f198a183ca7549a18e2e53a49b3499f92b254d440a87091336347c69f8d2b0c1e31e438b831111421034684499b982226663a78c5e902b2564a9a8ecb28c651e4a5895252a561c041e7860b13320c8c40a874f17ce33146ed94eb2a1d20563059479175631e44d38d2b04361c5c18888152a6e21e48ba8d3a93332654a3c94631d9652c4a92952b079e1c040c589592a6a26643a78a1918be54cca989465040252aa4ccc7010c1654ac1e7818b02fa51e42e48d41134e34fc6089533263a54c4a9b94651a76080435d833d26b253040da94dc932b347c3a78dc092b33b2c4a3d2d11a6524ee65c94eb289124ae765946328f21c0ca5895252a561c041e7899f1332251c4ac892b0e9e24ec4fc8a1329f225fa495c92b1342258ca7c899a92b3062c3818ecb28f254cca9b862b003210a4a9349478a16251c3a789592a52265462d49598042004c4ac952f06b2525a4cad52911e630824a3c9472a52303c4f48c0c928f008400989472a5e26541ac805c93d3142c38187010c1654ac1e7818b02fa51e4a9495372a76302a4ccc99f28f2518c7658703296254944f4899917932f243a78b9e933351e4a318ecb29625494380860b04362664062c74f194603146d64999a8f2518c76594b12a4a1c04305952b079e26646378d130e2e0c442869537102a503c68c49e99a5e1d3c61a89e92a5134be4cc95291809267ea3c94631d961c0ca5895252a7a267c6908a0504362e8c3a78bd89a4334bc3a78de0940b28143a78dc729da32da502cc7329da34824cfcecb133e1d3c50295291895267e765899f2a523022a9ecd150e9e36da89ac3cf226a0e9a8f4d1e9134d54ee35d93592982101423694c4aa6f54dca9cc5e71f6954de3a086d31f6954d6285850d1b5d54ce1fa8401298954c609a94a8aa5f08d419c552d80ba2652a95d4570e8554a6384818b1d9651e4a5d81af067a080411a801b00b2549ea629473091554960c586f70a42008c1fa83ff298a51661e79459074d53162e4931d036212e298ec5030a02038a765d4790b92064c2f183a92882065476f931d079e008476581eb298a038aa6ac6ff29a9548e2e6853c93bb27748ec54fda9fa0c9a963c21b258e4c9aa90c7230e02232631188c8a7ef1c449fb551f85e6413aa8ec4150a81546e02c84272a3300bc11a54858ba25212a8bcd3306de2d9aa8ad2b306fa3042a69d4d31845544e188928f22e9544698384f8aa1f317c9b38cc4a14f0c5c91f83ad067a09dc09190a6aa1b17c43a0550b81e21b741649284a7ef0c441b093f6a01f) (q (ReplayFast.packedGroup 6 0x1ab44a74f6187ba3d82a60c5bd14a106462e18190a25716fc895508d821e056a7cec1c7211912ee12f8f9c897312ec39b84b8a473194c91c8184a96f0c0417f80e2a5d3015c921813ea0ff1c643a082e91fa932d638f86d50e8531d609692f098cf015c2124a6586360cea4bec10325d125ee660907f29ba25eca60874492f73304a5b85e3196a17f42f385e929ba25f44bd873106b2539463a81ef03da0f741c080e314ca2fd4093945918ce53b693b925125e151663a182e328b20eac08e819aa9d707bca6254e98bc61d1aa60c3dd298153963a78cc0a9835304a6ec71919861d2c66054c183da29941e48c6712f625f40f794c50bce079c3a08cc109ca137ca6e807d0c1216dc2bd8cb524d2530465052698a1604a4293926924ed53763018731296d536ea6287430e8a53561f194d385ba4e2aa62c3cd0796038aa60c597296f1d2c66154b189be1d02a3bc3c328ed52be15f82bd05fe0a4aa55c6a30f6e19da25fc093013212faa54c095013216e2a53c50b0a514c662109318a8f307440d04ed180ae050a56dd10704be3b421bec37d15b5283e1178a0ea8df2b942388adea89309e414f5133871a4322862c4190a261502836c72320d93d7e04c944883c7078c1d44ebb9d7644cc7b3829b21a93aee75d8297053a3d7a75dcf4f053243120c8c1911d75519616b828aa8c709e41cb4fa780823e9a5fcc36906ea2fe2a2dc31706750f0e1e1816b02c239f28b7c1db03413abe0158eaea25344a477d826322dd51261f98030a87f0b84149427d8d1609f21ffc3ff090550f60ef8158a8630b941294adb86ee0dfc56d540f89ce112a8b4cecd22c6115c8b45061a91216e27f3d0611fcd283e8f59359025e0cea4fcc9f91d26283c85b53f7842a09ba9d3c21525d94e4e08d8700a6cf04bc018536587160ce29acc319063600c298cc41926314ace06f844a93f327e495948ff80ba23fa993c2e704a54c6609c92c6a5fb0e2c19f52c7926a0cf418c803093f309a412d8ea6826f27e409b5061a58e4182968c4f523914b1e0af8ee2a56743fc5078ec2a3d30c843805197a32e46fe1b28379160d465e63c83691649461e5798ad906ca2b6a8a1c5c9261944e608981150e0144d63578738a1ef04642ba50f38e5e45ea853c1f91e8d3aee28f85b486f70deca8a43c78c361abc14386a3078e064c2e18ebb0e7e0eaa1e3c61b0d5e0a1c35186a709ca501c241802301320f1c055905982020aea1bdc37706f50f1e36880e307a241621e2c3c5078d418e1208270a0b3062c1d550398d5e3b2e2e4873898173b2c2c58c0a9d97344c2c28cfa826f04dc68f49f98b1a27e2605c58119f92f1e7ff8edf171b1474242401d83da0072502cc410b0630824fcc5871a252576853905892833b2c2c585811ad50a266e085811bb504de2c08d2a803b00741448137129618d62c3858f0e9a33f209bc1370af6172431a85e5279e4adc1e883cf20720094502493f8b1a161c5e341378af60c5c49f8139171a0cec1ac8136927f17242bd831728f2215c31a85e5112e44d495b931c8c6b1d2c3a68d071a5215f468e449d893a1ce2144cc0b003a15ec2e4895d0c6a24fc4a089f90512535437f853a93f3250449f857b0b92419c4fc85e525b6225c89a84df1f692576605801d0c6a15ec87990f70a0614044ae906313f217949e78857226a274a831c57b21e6418a87bc57b0b92225c83150f38b920a2437f830f0a7a14ec4ae8123080a535450b92c712bd18d6605801d0af652ca144c6350511429e2c585811acd41666d585851ab5302e18b9479003a15ec42b8c0b0bca44d495b90389d9736bc2c28d5e98171c2418b8c0b20b23b2c8538719296254a40d78021002608d419e50a79816418c00e5067979616045eb5063932a16046ed874f1a554166765946328f21bdca9294b0a08b38cc1934e75a0ce39d422d9062803b07b400e4ff18aea4f142b74f3999fa054c6364d2198ea054c6934b8da8f2215c14483cf2071007600e892d8e4a1a1218fc05d12590c763a5918684731d2c62d41378e96525a062c21b04322b5a00ecf390b92031438387390d6e08e414486ff0a7a14ec09b8415035e0072144c5c928f2215c1d3831d05120b8c3a186f70a7604dc20a946e863b2e3481c42398b92031438387390d6e3ce44a58d2107a218d437f831d063e0e7c29d8137047205649c984ab0c121cfc82283872a2a44e47f891970d164632822c6f928b5410e86290f30d1643da31ac3d1079e252ca3c9039004251040d78a110a0e1bdc4ae873106b2252402e948b12ca26cc31a892ca073172498e900faa7218227fdc3f108993fc65f28c5d198650f46ec4f498c1e1a3279cc21f018934860f680c518170c5c09c833d067651e438385c90e721adc79c8543181610742f38d2107153ce618b81390676165c1c54d2f80ba2712690d4bb046a00847da4c0b8a8612ac30440c583da03125c6c021051903160628b8d062e34845c683170dfe0314697874d0e9631dc60788911816142c6984dc982a64162697c93b018934863a68c0d174e31d410d8ff1062250fa605c60f27ed2f8e4588726971b3b2c5c680c517c61d344c08c0f1a3a34c469e8ba90436142c307900f18ed2f8e3a580c4971b0314765874d171a4c625e6c74d0e962ea25c6c74b0e9a260449d8d3118ee142c1b694db0e4d) (ReplayFast.packedGroup 6 0xd5471a961904d200e4b0d561f82024572b0ec1591e11586e077807aac33116c2298e35009a3c62b0bc29704b60bea409c0f1102620f426a845b09fd58561f480871e313d6e06782e11eb5400e0479002ac27467c785561184b6098c7868e350efb583c3be8f1eac1f582c96f8e34ac1b194c26a882325b211040078184ac1703c4169826328a3116c7765285893651428ccc49b1e310e7e1628063244a4bcc94281f303f221b414a8f110d8246643e78687073e5102b04c1cf038e3c8c2d78f0aa3e747cc71a560783864b3408b815d1e1607242f28f22ac0b0b542658449089615142b4864b1e46073c36285db10d62252b01c65307ce13542225079a0f24bbab00d36d0af150063309400abff1acc92c55fdabfa3bac22d91b0abfb114c22b8f00a5cb015409f4f2f8aba155c3804e53a5ca394a794cf2905360a5c7974f299e520a6481155fb9a3e29e40968c1096fb15b43804a43803202cc15b4a3b96fa290c0958a3a96fb049c0948b7c9fdb4c6c7f64ff9abf63fe42498f1eabf712542478f1ca7c7006c225414580ae051227dd30709f537ee12c93e305792a663818709071a0dec6fd4a53875a076c1d34403953204ac529405b8dfa0ccc19883190636100c02d80309fcb142c7f285a0abf304740cc49438c26250a405c1390b9a202aafbc5090afe149a25fc6b1097d57d628581290a4d57ce2e293e8897f172c20d84beabe31d343a589a4a97f11c4a5f85a0abdf0a6c14c8fb0abdb1ad48f34e4d8132025c72655eb8126025c15d8093002a025c01386b3046e0adaaf4c5c910151f5e9d387d7289138ee71d95e91c720a5c71e55e985320a6c748536381a6034400283d2a17716f42dc4a1b8a6e10a24d4c9a90e9e286a75ac097012a42ea455c8ab26c627c271dce3b1d1e0a7475a53c9a7920caaaf3c02f005a0c82af2c6192b655386286847129c2222c34645478b96106c2a3907aa8871c7ca2155e388fa17842d955e1812e02640df422d8d66108411644a9850e12a4aefc2bd01ee02caaeec61f044a41eaaedc70521095756aea8c36abb31d2c60755d78e0a1c0c34255d5881e30aa124c1f504be092296ac6e7064d221610c92d48ec71d8c442528fa51e18ba4bed3cf25b6225c1e583cd12f9574e68f95d18e963472ae7cd5d0e96357aae6c1831831205e40f8816ab9703aca9384912129572654f812b14b1571e0ab802b04a5571618982790739570e35786210d45532638a94c8a9ab0e04a6a55c1a5ea4fdaa6ac3c9298e3f54a6a8792a8af0e943c59456ab7f0c4438a824106ba513c32b95bd90fe1f8aaddc6c90d4520163838804ab7308641ae831111d156dead68676ab6b0b9494092a3040a0ce2ad9d54f0ced56c62ac877ea1db3a7422e90eca677006499d55af809e02e2098c04f006204c405c55ad85ca2852ad5c46122c956a62e5841b0a75534e27594d2ab4f1b249c255a58e4217cc3a255a389d6138c42d41e383ba078aad0c51707fd567e1208315069d4bf697e838c9cef017c03080651ced567639b82baa47307d412f92389cff0fa423b8e7f08252f0e249829b17851d96285860f081e18bc2388764ab3711cc2e285912b33015c29d48d78a1a235a2d8c5b10759565e02b813c8ed71abc14383ab074e1bf408e876b0d4d565608881150b69564e2e68540ab230d04168824a9ddb1354776558f81ce01eaac6c6d709d61d12ac5c2e3052553be38a824129dd562626d844eab0f53143a255858b96150aac1c6e90aa556060818608a47313541f38455247155fe22a83e703f2135491c557d96da2bbc10d8ad697e7183442e4b8f842a085c6294b7996f22fcc10a8b8e96f3086410b8b78921b2434071557b84c640f2abcc3371151412e8278e6f08ba412aabbc029084d55d689c813caae7082c145557183b60e8c03e556f89c62a5aab6c20326d555ae10587cea65b4cb417c55698cbe1c0265eccbd0e71559e213802d0279174e2e285d2aacb0fac2668440aac7027c6a755618196037c282555f82360562a28c4d928a1556e00b955aaabb0c541cc4b3f83c20572568cb3f013e2b423aac2cb0ea9556e0168426aab300bc016832107e9555e265829d2a155556533874b14d1554e04782c3052e4a1a40ec81d0ef555463579142aa9f080c16f92a2809301240a153bd82ba056c06593bcaa9b13841fc84508017002c0079224aa97143c2b955178d56545a465c4d70d8d1d563aa88ca9d0f11fc74355498b7a178c2da554785ce095a0efc1df02b93d760958f5ca57b178495e85b2aa8b04b434453aba75614aaaa1c4e30905550637f86f90ae5419e09c9102927f24fc833553f8d5a4c32a9ec0591ebd54ee93185a2aa732cc459986bb166954de034946d022e00c2957c1d1012a040c957553383a20662053c3eb099a019404881c50f0e4c5441b92cb0ee611d49878183014d54c635a8304a6df03c49b745678ace158c105478180be1e02a97c20704a954ae33591f4aa53025c16f80e2aa4f13341f5843eaa4b045c3b550f1839a43c2a8bc61b0d4523562df88d4aa2b090432c482b909220aaa01c3b12805544e076807aaa1f18847b954fd8d3e1212a7cc3130eb1487690e807aa9df0c541d9834ea9cb1c1c380852f067953767b9828728753dce3578f729c43071c710441f8d6a107a83dc6b120f5201e0748806929f)))) (q (q (ReplayFast.packedGroup 6 0x98c41a8f1b099a3c7491d864b23863c4434f8674a4771b5c465c69b0e761c0241ace091069225670484d31e3620d61c88e6c8e93007c012804501ca4c6c07184df1e3d02f608b8f0b038e0ec43ab8f0f023202fc00f802500560114792874901ca4c6c0718f1f09b6137426c8f1b1e463c74329859d017a225441a88cb117a3ece34386751e2102f698d8f1f09ba3c8c26c8f1d0b3a02f42ecc86b0bb11d2679281171e16071c3ab8f0f00c6023405f87490f9a1e0c961886b104648dc2a2923b1e36194cb018fb3088a3c640079225009a01e471a523b8a8a045c78581c7005a15a479185db27da3c7a91bc04502b91f3608c811709ae13542688f231e363c7491d954c8e9301143a4872302b91d2679281171e16071c1d887571e1e018c046811b023202fc083802d0056382438086210cea3c440fc83930f9a0a043458f1d246e1e0c95081890b3648843a452378232045c01684d7099613547918f1f1e3648ec9d247cd811a02fc08387cd25964a8498a818909aa13442cd8f1b246e3c7233ac3a9052519be33786750e0158ae23d838f2c5555a6704804502ba1c8cab440bf817e0b043abc02b254502fe00f80251e1e0b441628f171e2602fc7bd42a79c125002060c73f1e4502fe78782d31e4a139478e84e91e360fac2758f2305963c441628f1305a23c5c06080bf0582041c01586cf051a0a4c153838f07463c3478581f513e21e6c3ab803926d5594e9c2838aaca3139434d93b6ac934b6c017844c94170b4c2a686531415591e26582d5258555fe78b951383964e3eb038f08a6e7098ca894f3d8ab62cfa44dc4f71c6a3824787889b04ca097c78a8f0d271e0ac48fe489b8d723c3c32584f71c6a05c478a9203271e0b5c14a95c31e22226cabf868b1e324a1478e42cf859e073c9a38f16859f1354167808f2c8e4dcc3298f3ca6e7023c16784d500ca4c6c3c3882908b601149b9564780ca4c6c3c3882908b601143259373ac8e110c78493538a8a0572413c4c709c622d478e933d104e21b4aa78f11059e45f634586c69e8f3c440f9827d859e09f245ac64b116a3cf67138f0e916b13dc71a864b098e4c6c03280450ca63c9427582dd0dae1cfc3438f1703c24d540718f11012a07e47a38f0a83c301a478481651e7a3c520e1d28d13fd0116b2480452ca23c7c45a8f1b01be118478c91f50cc607847924045aca23c7c02284c903ae3c8a022d6511e3e4c6c8be80451e1e070c27b81d303a2075471a8f091e163c5c04682d126a605941318f1503c23c4c79e8f24a63703bc9b5517d8c9645f471a88b51e36037c0658ef9089545f632588b51e36594478f80451e1e018c0e180df2ca6112c89083e507e23c7478c8091263600ec8be92c30f02206c13284131e2a18b49b95653808a3c3c1689656916b22d4b29565980763c6221dc453087522d6b288f1f098e011478784f703a2075c0ea8e351e163c8c78b80ef0a9a22d2b2ac4d32caa3c6ab28d6512c93592471a565783aa3c5ab2ac4d7099e3c9478e83f90f5d594e0e98f08aca3181c8be564f84160a4ab22c0ed26d713dc71a4045ac920112102c66b04a501160228f2503c238d2022d36b03f6080c78882052c8a07440ea8f0b075e3c5c1c980452c9b3c447868f13056e0a5c560564581960374951801903f6481471a81e12c8a3c92b25c1dd0e8959260658084a6d703749b556459e1a09a40228f12ac774a8c78741e183c245f60e992fa83c3078402f80dd03a607440eb81d51e123c2c7918f1702ca58ec78a8f0f2c8a45f416a808d0386037c3c388b5101a15142a686c51e36192c22741e189ae56c479181e125f556c626a84d709a23c6c79195b11e3958ee0b28f1502924bec03080dd2c7645f607680ef1e2645f478f56478a9a110ab1dc1d51e2e0b540eb8f2309ae0744785808d038603743c3880d2c8a58ec362564581ba480c78986dd1f35011606f80cb01ba19949d886d704b20112b21d54f011e3c42b20c2a7060d58fe0778780ac7b13a4228563b8c96095a9c1c1012705466626283e908ed084632582111e3e0b7c78882d91e260b9c79280610582038406693e12c5221b441186c70d163c743358f1b088a0f9c8cc850484230b7c788808f05b23c4c1738f2500c20b0407884cb0dba0842b0bc3930311581679286dd099603c432582c101c21514b028f0900c2072c7c58f0f05be3c449f0886d0d893e2e0e580610692001c96192ab25b200341264007800e00247c552338dba03c416082e505c23c3c788960f2c223c348e192332c2d58162239604ac730b0416c82db1e1e3c5c0fc8349141709343c68a0aa0a71b748295637a40a38d2b1ac2b7052e09a4562539382324e4ab19c1571e1158c62a2854d2c3958be0e681c91e121eb4785562d8ad23c8ab15c687052558a604782cd258558961aa95c7898e13142658f1b1e3a3c94331954ca4370fd490d556d83c205629dac2c105860b141648f111e1e55b4792481fac32019478980f104d200e403d8767103e571c78782c52c163c9427584e51e463c749da9527039a07242a28f0923463c2aae3d6191e2603c4134803900f61dbc422876d0fc21d9c40f96250c96589c79284eb09ca3c8c78e95270a9a571c78456279e2609a407882c90dba096417d82971e21589626180f1267a3c742728f252c471b7427f562181f6) (q (ReplayFast.packedGroup 6 0x3c5c7888393002e033478982e71e1e0a9cb2681f9017e481471a80e1005a00ac965881904f60a0414a8687046a122c31686451e3a3c641f5847108ae00ec20942a784c658da13fc08300ea3c941738f0f00c6045c78582e91e2e0b8c788839303f20b747899645017a038404680bf020e00b43da92d925964a6c961828103121334343827e810301d4792811b02320a9a03ac0bd0106045c785808d0236046405f8e0901023c4c16c834700ea11dc9138f1a88ef3c3c03184d5262a4c6c78f889b08a3181c7904075868e1ed404180811e260b647878063022e3c2c16b8f1103f202f404680bf0f9a4c542288f1b030a049403a8e3488a3020c07092d2868f045c785808301023c4c16d8f1705ae3c441c982d91e1e07e405e80e1017e041c01692cb25360a040c486870d1609fe2cd848b1e3902060408f0f0232046c015956904a9020604180cd002e09fc13196111c6a020478d427fac8a09fc79184d7068d0d2eb228653124e1df47864347817a018c08b8f0b011a02fc961882325e64a3402283471e36194c0c2800f26a611121a3c08301c2046c08c802d1c12484213fc02d04fe132c26a8f1f08f63c6a13fd64526d602f403181171e16023405f92c3010603840168045068e3c6cb06845d04fe3c821a3c569089102f604180e1019a045c785811b023202fc016801f004a02ec0e481c71e463c5c82684f71ef60b947928e351e263c3c13180bd1e363bb422e8f3d1e4102f670483468107045c785811b023200b4704808308ee3c6c05e81c91e460d1e2b48450817b009400f80450106038c1aa834b1e4a4e0c78986dd09960d1c07280bd1e2e1d5c78781171e16023423c839e88f715a49d2447988ee3c6c041802d0c96112a23bc34b1e4a0d1c012801f008a020c07187571e1e02fc07284f706aa58647768e3488a3489c228434b868e009400f80450106038c07280bd1e2e1d5c7878063022e3c2c046811b023202fc083802d0056382439e873f0e023c8c0e4834b1e3a133c2ce87830f0e4a84435883713e217741c7854508ee0a4c78890030c961b5a23bc6870c4211ecb1e83eb1e350d1e041811b023200b4704834724223c6a1a3c025003e020c05e8f170eae3c3c1a38f252c223dec7894347805a045c08c811b0106009400f804501c638243ab8f0f280248ec07280bd1e2e018c785808d017e1cf4380873f1e4607243c38837068e3c741a5c69b2cad0d1e1f5859d08f61a1c36b4083817a3c5c3ab8f0f00c6045c785808d023202fc2618477068e020c1a58f1b0ada584478981251c6a099478a83ad27710d2e04187571e1e11dc1a38f1103f2130c06780bd1e2e018c08b8f0b011a02fc08384e709c213a47918f1d1e4a07242ce868b0f0e4b3c41b838f117e585471a826504c63c549dc8f1281071d5c7878477068e3c4408b8f0b0236020c78d84e709c213a479185bb1e3a3c940e4859d0d160d2c5b1408381063c7c3ab8f0f08ee0d1c78884c300c6045c785808d017e11e42b6cf2509d613947918f1d039216742ec878288f307e426181171e1602fc00b81850ca61ef48018829039211e479183eb09c63c72041c477068e3c4426180cf017a3c5c3ab8f0f022e3c2c05f802509b6020c26e8f1b1e4a3c8c32981c9200511de3ab8f0f022e3c2c08d931b0e923c7c79284db09ba136478d8f230b763c74329859d09ee38d40768f130c0e3c8422e889b1add0d1eb0384c3019e02f478b87571e1e018c08b8f0b011a02fc00b878325e64b0c3c392a1251a208c41b83471e4a11dc27084d91e363c7c3298479001e0614b08915d1e2511e606788a52c6d11de08b8f0b011a02fc26187571e1e018c3c192a10f0e20dc1a38f252586208c0678107002e00ac78e834b05260e3c4f88f2309ce137478d8f1f0ca64cf4b1b434b9e3a3c94261808d017e018c3c388372586208c979886d0d0e3c9c1a5859d1e46139c26e8f1b1e3e194c1f586c1088213d423b434b898600b400b847b08f20fa424684271e310d1e2618107005613a427584e51e363c8c78e859d13e20facb1540bd8eae3c3c03181171e16023408c80bf020e00ac1d881c7017a1d2441a92a1068e130c27484eb09ca1e1c78d8f231e3a20dc2ce89f107d60e4c7d9847a868f02f408d81191c12500441a92a1017a1d2408b8f0b038e0ec43ab8f0f02360464083802d005648ec2b683471e3a594433a92211e22166cb0b4347805a02f42b68749022e3c2c0e387571e1e018c08c811b247620d440492a10762041c0158e09214e19d4788873b07263edc710870103120d2c1a3860b0b3e224c3d281aca14f018c70486870e761c0434e90a68adb02f43a481171e16023405f81c70eae3c3c031802d0232046c91d8787106e20d495083b1020e00ac7048f232cb63c742ce89f107263c4433a869d0d0e1c0423d83eb1e3615b4b1e565b9e165944b2bc48b090a17042da565180c61a1c34f90a7a14e3c4291dce0924763c8c26984cf1e363c745bed63d2ca22df291dce09112a3c6c91d84cd1e3922562b4963c906b02f43a481171e16071c3ab8f0f00c6023408d8119017e00b47048783112a3c8c41a84c7098a3c6c78e85690722553241ac02d0232046c05e81171e16071c04680bf0eae3c3c03187490f06009400f80450986038c44a8f230f720ec40158e091e3e4ddc07f8f131c6a) (ReplayFast.packedGroup 6 0x62478e400b802e002c21b40818d3e562a005d64500ea3c240e681211e3615340078f0b017e00b401582630016194c7928081011e02447888f1d05c60626272869f0526065c245408180ea3c2405f81cd02ca3c540908f1b0a9a041c95592fb06923c5c1ee914c80173b840058444801f003c04040bd8e7e3c5a007c00f1e4a007c012804505ba1d2405e800f1e4a01d478481c5011a048478d8061017e130c27284eb09be1e1c78e8f231e3e20a40c44081801e3c9403a8f09038a02340908f1b00c202fc789964505fa1e1c414808109ca13ac26f8f1d1e463c7c0c4c3eb0a9a586421f40819e26591403a8f09038a02fc046806105fa1e1c4379315259609247878189068a3c541a48f170102003c792873f1e460d2c78882491e1e07e40908f1b00ea3c242a681c5017e00b402285dd0b36167478e848b0d0e0a041c783dd07a50d2e0908f1b00ea3c240078f251e2606241248f0f06923c5c39f8f230a9a59140e280bf011a018417e878710de00b42ee859b0b3a3c7434f848a85fb01d478482491e1e06241a48f17001e3c940908f1b09a603020c4cf13010259140c482fc849b17f4790418982423c6c00f8025008a130c263835501c50206b22800f1e4a092478780751e1207140908f1b017e041c01680e105d20b8c78b8f1106920e4c04082fd031213342cd8f1d0da2122a007c2491e1e01d478481c5011a048478d80bf0ca61354007847b1e2659141a5824d1c6a0d2423c8f1688f7003c0908f1b04923c3c32980751e120b5c16d8f111e2e07e4b1c83491416152c1268f231e424c6c2fd8f1e801f048478d82491e1e194c03a8f09020e007c0128045001e039498d9645080e038c78f8f1306920d1426e84d91e2e3c547918f1d07b6463c455400f82423c6c26a82491e1e194c03a8f09038a023403080bf25e61e1c9468829049a11ec7899611030a003c0a9844488f701d478482491e1e09341a28f1506923c5c0908f1b09aa071405f808d00c21e1c41492f310da4c5494d8653020e00b402283db07a60e3c36381890d0e166c4fe8e3506164f640678f1f091611de99e8f1c849b048478d84d500ea3c240e280bf011a01843c3882925e64a341248f0f0ca6488c1269611001e07d478984411e1a01e49038e34880f048478d80751e12041c00f8025008a039498d80e31e3e137426c8f2315363c72124c249075f00ac12a424980564a943258f170cca197c12442fd82423c6c03a8f09011a071408380bf2556152c790854d049717f4791424982423c6c79284d500ea3c240e2808d00c202fc083802d0056020c78996452546553c98a92f301c23c4494d886d072606242cd8e03091645f478e4121849201d4784814f00ea3c2412484771e1e0d1478a83491e2e101c71a83af0496192c03080bf005a005c00f8025008a382423c82fd1e26229c1ed8f1f07a64c6c38f94610242097c786865d0cc61c04792811f1e160234979886d0d8e1a1c4f74121805a009400f801700ea3c2412483491e2e02fc125864b075e101c71a8479008a0d1478a82fd1e260f6c1e99461114e3c7c98d90031e22467c7858121011a146c91281f51e1a3d6c22442fd80ea3c2412483451e2a0d2478b83dd04960bf4336867109d202fc1d7864b080e38d403a8f0904920d2478b8479005a005c00f80250056011470483d320e2112217ec0bf2c8a0ebc125864b080e38d413190031e2201d4784824906923c5c792847b073e0bf404683d52c2511ee792802d0dba3c7c96d93a485fb59141cf82fd001250bc3ef447985b60b847898f112c8a098c80144778cd6092a1d7c017075e10de9098e34875f130c125824900ea3c240168017003e009401580451c124bec0b295b11e2a3c9433986710cda3c3c1a48f1705d20f7407183d320e25892153c0751e12007c01280452136041478b934f06923c3a125c02d0896092403a8f09005a00ac07080cf04a63c3c1a483451e2e3c546ff844c849301d478480bf020e00b415384c309ce138426d8f231e3a3c7c0e6809126364aac2a2844d054e139c79180751e12130c0e684db1e3e4c6c08380bf09c23c7404892ab0a923c842a2806125e64a3406780170c96481471a81651e2a19ac3978f0f0b3227fc12582490c06145478882631e1a15044e68f12854f005c1538f1f23e60a9c78f860700ea4bea153c02d08920ebc79184f7054e38d21d7d31b005a112c32584490a36151403a8f09017e041c70481cd09924aac04680071e163c3c08e866e868f098c9b9800104890a9e03a827f8ab24bea123c78d13fd02f608080e281070b643ab40818f3e4e5c991879b25b207e41a4827b048a0bc48f14075817e041c0168e09022e046408d8f0b011a020c05e80751e4a0b7417482e305ce3c4c78b8f111e1e59141c980630102091c78d88951e462df478e89f1099e4a62123c04502ba020c03a8f2505ce3c3c1718f1103f202fc00b80cd05ba3c4c1538063022e3c2c1748f170726591408c83af017a023408d810700563824b26824703121e7c95093230f0609ec26982951e4608d42b593a0848f005c04180cd00ea3c941738f0f05ba3c4c15382e31e2209fc0fc80bf048e481471a80632c8a02f408b8f0b011a166c1a38769262a133426384371e3a3c7c9b991f12cb10d1e2cd808300ea3c9416e82e90232045c17183af1e16))) (q (ReplayFast.packedGroup 6 0x97c0c28f0c83eb020c78f931b1e26002c0368249008a0a9c9aa81850986139c27084e91e1a3c8c78e8f2503ea024479982d3251a0bf491242a781063c7c98d8f13001601b412484f71c6a017c0228f11011e0b2c8e192d9251a0bec15380e30986139c9798f2305fb581c5048f08854f3c4404c8915054e3c7217dcf11011e4c6c27b8e3500be0b7416d8f251e2e55fcb2342a78cba198c3548f250d1624620c2c1851e25002e041800a801f1414007920c8497126c28241e189ee38d422e84508017002c78d8249008a3c7c0f08f1d05f63c4404b9355269e3c3c15380691e1213dc71a82fd11860b4412542fd8396092a17dcf1b049213dc71a8f1f03c23c7417e83411e1e0b2c17d938f11850d06005804500d60b6448642fd83c23c7478d8f1f05fa4bfc78742fd849213dc71a933d10424b2c0fc82cb11864dc4792957f04fa0b6c99241e19e363c7c26384f71c6a116c98d800b0492017c003804501324d3c78781e1054e3c44185937105b63c9478b957f2c52208c96c8443115a1514167c3492c390786005804501324d3c7878f1b09ee38d41678f2505ba078407142fb898e13dc71a845b2636017c1658df504ca3c541ed8f172afe0d24b1492d913fd0b3e27b8e3505a60bec13283e11e29061616b964080173c6c0708185061609240058f0f07aa038406d80d509ee38d402283e107be3c5478b826505a20d04ac887b90f7a202441482cf1e4a0bec78f93771e46073c1e042fb89ee38d498d9450859f13dc71a808309ca11dc78f400ba6921cdc6fd86651e4a4d2414a824909ee38d40058f1f104e2642005c4c301c2036c06a804526ee1364791800b1e3906160708185060e038427b8e35059e0ac4786826b24063c52167ce090e7106161248f1b09ee38d470480831e3e06149d884e51e3a4cf4414876f050200e49d48f0c830b130c78d84f71c6a09240418f1f2636116c3a990c31c123c940c28f0f05f63c742718f23059e32f478842fb89863c6c12484f71c6a020c78f845b2636430c3a98f25030a3c3c236882709d9002e1f5800b088a208496582512a9e3d1a005c54d00163c22140c45b2c35092e1ef8f1684930924787864b04964dc479286531e3644841408f1f1efa47dc26d8305001e1e5a140c24b05020a9e16b830a8503092c9b88f2504923c3c3298f1b0c96448478e84f71c6a3c441268f1923ea0384185424d8d1613bc268803b08c23fe44768e7e8497192c12593b1060e0b6c3c9868284970bfc0418f1f0c961a0c1258f1b116a0f7c7ea424b8c961a0c022824b09ce52342748f24849701b40718029089509263258e26848f58b47844211852e0bea025c823009610fa102c007008a055a0e1c4c708a64d820c4cf1b1e1e06240e18f0c83130b14032931b0986001c022960f1e4a13942758f1d1e4602441f596190311070e17580e1008a13dc40f8e34831f3c942728f1d09d63c8cb0c83eb0122019498d84c3000e01141018f1105860626b1792c3104658c421f4121824213a40aad649040904860808045139d047e003889d25f502fe30d8648817b00e416496451dda01ec787876700d64b8402282c923763bb478895291e1d020e3038f2109ee38d4003857b259a4bea03ac3f10f5d003e2e385048017001c022804a800f382401681211e36003c785811d023e001c26184d509a613347928f231e3a16bc465848a800f007c0128045000e3c8c04181551e4a13ac071835502423c6cb0c81551e4a001c791818f09ee38d403a8f09017e018410880830016062498581cb0179063e0aa8f25031e3c3c0038f23003e009427b94d31c6a098c78941558106001c79181551e26084403a8f09031e3c3c00580bf02423c6c3298f8b2c3e3c5a0aac1211e36063c78780071e46020c00f802509ee380471a960b1e3d020e108818f1e1e048478d80751e1202fc0418155048e3c943298f8b1e2e0b6c1708f131e22584491991c31e3e1ef441493c12c063c748f88f1882ab0384108818f1e1e001c79181211e3601d4784810701764c6cb228f1f1e260a9c16e82d702aa3c94788878f0ca6070a123c211031e3c3c03a8f09017e041c17482e31e2e3c440e5834926d1020e108818f1e1e001c791800f1e1601d478480bf020e16bc78e80910106091c79282e91e2e072c9a242478106003c78580071e4616bc78e859b0422063c78781211e3601d478480bf0ca63e2c9e58f170d160b84788408381c208440038f2300ea3c2408380bb2636591478f8f13054e0b7416b81551e4a3c443c48831010508460908f1b00ea3c242a58f21000e092a0c7c0071e46048478d80751e12063c2a5824c831f0ebc03a8f090eae0b64789964505ca3c5c0e582108107003c78581211e36166c2d788bd1e39002e00f8025008a039498d80e309ba3c7a003c02b000e3c3c9528f17000e3c3c0418f132c8a01d478481cd02423c6c2a6802b04aa0844951400780ea3c24003834904923c5a003c00b1e26048478d818f1e4a194c12380751e1207342a680bf020e101c00392aa8493002c789818f0ba201d478483451e2a0f6cb29424782423c6c03a8f09020e0b5c16d8f111e2e0d2412390f0831f002c78980751e1207340908f1b0a9a003c78580bf020e011416e874903124aac1a48f1707be04041e9818f03e106260078f0b005a00ac04780911e22) (q (ReplayFast.packedGroup 6 0x58c72b41f5abfa118477941878c42186c33d41858d6a1412005c06b001505be189821b2b8a09e472181a5065905a628795a882ab10642108539258d047e359864881830c449d740bd8d5e0a1c353408388fe4f0a022c22902760cf2006c3c302d205c40b740098992073c438400785d24e6a001c4c901d612442ce81870f424a8441b877708ea000c0514001800e000408093b51e25001e003818509923c8c0048f1b040a13dc71a827f2b8d002600084c706a9001e1028f0909ee38d400381651e2a0f748a692fa800f000404184f71c6a001c1348263023e3c340fd8f0e800f000407284f71c6a017c1028f091e2e072c00392c325b24ab44388767019e030478c80091e1e0d24911834702aa06143258073001a0a044fb8f1b0a8a1eea004c2051e123c5c0e584f71c6a017c00080e5000e21c43b380c11e32033471780451e19001e78b82051e12000406680c9000e023c04880091e223c7405e8f0d03fa54f478c811f01821d9c94e81551c5e3c3a0aac3490489047e00080cd09ee38d4131963a8183000427b8e3503120d5205ec2051e123c5c27b8e3504d2590c787834911ed011600080cf0089020e0808f12808b5884a958f1a801707ec90d4001801613dc71a80011e12073479185fd25f5000691b800b00023c6c27b8e35008a3c240e6827f1e4501160228f1700023c6c27b8e350abe047a022c00b00023c6c0e581cf048d002e0418f1f0182000478d806d001602f478782c509ee38d41319645000e01140fa8f1102aa3c6401d846103121e043b3809100124a7478e824509c248b41a0415580023c6c1f881f51e22025c0418f1f00023c6c036800b008a0554225922d01c6112478b82e32c0905560418f1f0182000478d84f71c6a002c05e8f0f04c6591427484e11e4a3c7436e809103ee11343258155073e3c5a0fbc545001602f478782c52c8a13dc71a805f0182000478d84e11e3a02443c3886f01063c7c27385db1e4507d60418f1f0182000478d800b017a3c3c16284f71c6a098cb22805f011e400c9f092c30c9621b496b81891e320fc48908e6d1e3a3c9434586dd0d85062601d84612c350556060800b017a3c3c16284f71c6a098cb228007008a0bf491140c189ee38d406092fb02aa3c8c2648f9a82ab56c479280011e361564090c66326e903060008f1b000e01140ac85692caa3c8a000c185085e002c05e8f0f058a13dc71a82632c8a0114b05818908b6131c79280c11e22025c17180e300d23c2409088c700be4b0c3c0930b25b200040a982448243072c0fa8f16818302f478784f71c6a002cb058f25085e06240908f1705d205540fa8f0927aa025478581c9018107d60e680c083c3169c0cd4155817a3c3c0fc808f098e13dc71a845b00160b14131964500be001c02292c326164b642a2824502a65872090c0bd1e1e07e404784c709ee38d422d800b058a098cb22805f000e0114a8992c326164b642a282cf048902f600584f71c6a048416082e71e4a02f478f84cb0dba078478d881302aa192c362415589ee38d4005964502420b041738f2505be3c441728f17017a3c7c0f08f1b08b6055412541e1817a3c7c09082df1e220b9c79280e109ee38d4a95866b1e3244841268f1c82ab023c02f803904d20a5c0fb807b0ece1db497087e123764c3c0aa82f9076a1af443840bd82420b7c78882e71e4a002c05e8f1b0cd64fb489083fd1e3a1aa43458e071e220bac27b8e351e1a0adc1348248817b048416f8f11011e0b9478b82e71e4a0b04005964509ee38d402f84d5042202f478e928507e6126c8f886872a2e109cb04805925e63c3499191ba817b048416f8f1105ce3c9434581f501c2002c27b8e35049e381c78681e10179093e27b8e3504d2092e7038f0c842313dc71a8f1908ae07d409082df1e22002c1758e072c6a3c320fac12105ce3c9426a82df1e22023c1728f1705820384069806b0016591427b8e350c9619a432f824f03ea3c741258f1900760f9c22b82111c2507d679284d51e22023c17584f71c6a11b434583eb0d5208445818b3308ae3c640fa8f0d056e092614b8ad283eb591427b8e3500be001c70480590c8a486c0fa8237046a0c5c78a829516220f5c1dd92868423192c26a964509ee38d402f8007008a3824134826d1e1a3c540fa8f1908ae110441181572586072c78441f580b219149d1921a824304840c2c0831e3d048600584f71c6a048478d84c7030a192c3328f2505921b7440986c4831f1dbc42284fe830b048478d800b05d613dc71a804527b63c3401c826905021db43f0962704a6063c4e7415585860842090c66b02aa19ac02284e9139d002e789800b030a3c3c16c866b024106160418f1f1e26002c036804504fa061426584c51e4a3c7416e809901c5061613e84f71c6a07d41328f151e26002c0368045030a3c9416e937101c602241ed9468830b3c4c12481851e220b2c0418f1f263613dc71a805f054e023c96192d913fe09f4005806d000e011417d8f1d0132038c16d83419e2e0bf61a4963285f73c4c12481851e220b2c0418f1f263613dc71a805f054e023c3c3880d22f90a9e27b8e3503ea099478a8f1325ce55fa13ec1851e2207e416584f71c6a020c78f931b1e26002c02f80e10986139c27084e91e463c74792962f011e4bcc991933504f9061627b8e3503ea) (ReplayFast.packedGroup 6 0x76c20342cd85a20b3487d481f93c616ca40cd08303f1204e841832c901b145c2f58a510e421d1492b81db2bf120262f8928a8fc30464a1e419f833e16e2339c6210ce51cee081873a8fbf3ad4a6a47cd86c653ba3dec5bd25791eee265936e803b18b400e47b9899a44023dac48f23311cf62e2873c84ff171c13f443b898e10ea3d2c6b521651e862e5951c8f3f16f4af14797806a563a17ec1b905f90d060d783408f1f143cacd478d879e51623c4c0651f3917be265950a89631c6c80e44af896212ba2ecc5d9128106562f7819487f70fc41fd85408f0703d4711477d81ea27ca3bcc05524e51dde09e814100ae44aa0f0c0e9286906de0ee8111036e07823b6c2e30d3e3d320fac1f52bfa117422c84551dd107d60fa876d08c6117c778476da352119477241f583ea46aa3b3d0eb23091d8e2e285970c110b9617282568bbb164c2ee475786ca0ecc3a447518c1a185c3a846c58e2a567a11cc971081620ba0d9c7c70549026e60f8bf5036630fc2f2809a836715140d98aeb0d8a295411c8c5d013617447ba8153186617142cb92670eab4ac402685428ea71c5c21c95148d8b316c0f686c48e930c54935473d8b2e14f2361c5c50b2e557c8b3853c83672cfc04dc09b0c061cf404d823918ba165461f93850d72165c6198c1f0af61b0c26a81b318aa309ca438409109a20b48e446c3847231747ea8c5b12aa255c361473d813608e462e85971866165461f93850d723f5460f8c5b12aa255c27a8c2703661b0ea7586c483671c0c26a8c550e2610e49be8c4f0c1a103436191710c5d026e62d895512ae026cac086090e7a1cec9c281b28e7b316c7ea81b28e77137c00346eb8b0e3722363d3cf000e4b6a04dc5bd0b8e316c04d947503671d2c62e409b8b8a17240a08a55186604a4363860518b6171c61385bd18921bac04d80b3002e06cc39d92610d891cee2858a5517fa060c4948fab091e3ea2375c5c50b92050452a8c33025218142de8c490a16316c2e38c271ff214a442887ab24ee2ff45fa874f181a515493081e71bc21c648738c3f13263172363cc5b03de1b163a78c0c8d87183432a41f583ea46f2360c51128664d3235ec5e327091a9eac085050c110dce31888f903f10d9e1b98c0f18be0d9c5fb43738d4e31dc1b98cc48d4f0d6c1b08d408ce71b2442d86a90d5e1eda2ecc58f0b0e16346a944b78a6e12da24dc05714350d5e24d8f291e5900ce0198b7b06ae2e1c188812306be4bc43f187ef0bb22e741d9926b176216542ec8033296517661ab803316f6048c5c3835f25e21f8c3f783110ce62ec438b815324d60d4c1d88793158a09045db85d90d9208644748bb88ce700cc339850f133e0502339c71d00660d5c2ca838f0e0619c43398675abce3182339d20b0f5e0f743c946718aea043c7f84357972a0d5c562463382a60b7a1f6c25705ca0e9a1abcbbb06ae1fa443c803316f60fb42ec821927f22ee43a78b9d0bb70f24364879287db2eec1ab87e911062e1c5db867f29962ee435585db0e061ce43199143147d0d5e0198b7b170e0d74a1b41f986260cb20c0d411065d00ce0198671173a0e044a940339776176c33983810cba1e1419c830f0df20c6c2bd8bb1172a2e1c0f681530e2e2ebc2848123147e04fc7ba85270066174442387ef0fee214c3ac855307da1d141d8835107320d5c1cb83690302193c0fc87548ce719c45ce85970cb919c63a78bba8cdf190433f465d87021972336c183076649dc7c0955c8cbb0ce437c87308ca711c44ee868c8c671c642e28baf0b7a2ecc28585c7175a04a45c386331762254c1ac838116f62b1418886890fc61fac3f7884f0a52103c2ec8bb70e2a09041a783b1279918ce2e28baf02522e1c2de8bb322763dd442385d10fee1d14a2a83b1172a17ee0c1955c89a313443a245dd8a1e427c29d8057084e00b41f88ff08bb71d3c5ce45d98cf22ed22ddc6ad23cd16be1e484d128a902fe35580be8b4f1de435183b1048d167ea2386308adb086c43a87e525aa18c22b5d5031aba102c6c645498c1a1c4c37544ed8626411226bc6652a8d135638f85e709a71b4c3a044d187c6534c3a1419f8332067c0ee85b2899f3ba42488ee6888724f48324437886e110c59e44b780ae46dc214449b81363ca4810829d207d11ee0758035212a4cf223cc37906d231b223bcc61089111d600c802b027d114617292be888b03349d64443967210dc2048b2e887f015c278443793be2ce2201c4030252049c618442f81ea02da20ec71f0e89101e25b874487d7136424143d780aa01440e043c3819a0f4a1e0c27928e10ed620794b8875f04548af439fab3e1d8ca6443558d1e4ff41cb434b8d5e4c321a3cfcd0456047a1a2c11103350d0608881d103350bf607a82fb809e02ca16fc12706be05d4a66868885b3318422642cf8432241a0aac22b0e6e055488b833c85971c249ac8700854f1a9c15e84e5185d09fe376920c848b0864122832e84fb00ac00b8234849f1abc14382bc849b43cc8d8424b8792531a124d3590679090e20e8242848f09dc1cb424591f218ca108c21911d1081635a82be83f707ec094812b14ad07ee54e8127186907de04c84e3270d05ae55d812718bd05860b08f9f20ae05ac73d416182c239840b28fde82c305840af8ed8801b51dc00681f71f2a05b473841f782ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c3a049238da21d0a48ed4550dee16f47f185b2922f1664390913f0f5a2612489c71f083a1d041d886b9072e1b9c347490f8d922642484c1d1035e07c2482c3a3033923fe009813526cd23d69c9815891e7188435786a90f6e48c2267c4cf1c81237622b911c8823184c5e443b987ce104211fc22b057d036e35885c727d1036673f833c80db04e47c286ff2b2501ae09c8f850dfe14f2034c315047e0ee41a74067934e0cf202ecfbb1caa097c7d8402382523e3a00fc4392245004e00f80130e9601aa009c01f06b2004c4c1895312de482c2cb896b0a1215ec4bf805d01b60364036806711ea01e401186791c8625e436b897b08721aec77b40238cfe25d470488f312f5004e00f801306d2248a009c01f06b2254c00983691211004e00f83592416165c2bd805d01b60364036806906d2054c46e80131226390c21c891d122e1b5c482401386b2482c2cb871901b603640118013085223fc4d585c72a7e1b5c2fe8740920b1aec83948ff80da01a403386071ce9237633c8e09120a243ca1689168183027c152406b923a0dac4bf405da11e007e02e801f1a5e1d2c4df402182a60c44a0c401f8182254c03593c700ba26cc0608021003e004c4b2815311ba07b409f48dd80ba00840348f9503da04a446e40c180d60174010838111fe26cc9e389650182252247fc5951c2501ae782805d004201ac034801f002626cc4da89b90b2e2594905838102a623fc120903d14323e424dac05d0cf226d401088ff0e36165c398896507022524adc89ba943307b409e49c5862e286a4d7c6ab0e71269e37f8a1091fb16fc857402191fa1d3c4d380210e5e286218fd4d91fb10c0e735825b1cd1035e12d9008819305b40b38f928043506c18189af134e0d6402e88fd01ae0324036806900ce008c009802115320c7c0f885c9137e0bdc7378ec90a96058c4d98e55256e06e42ff8e3d1d9a1ce4af683090d66109c763431f935e019c01089a706b2017447e89c51d9d008618189af134e007c010831f1dca057c7748ef11fb20cdc90f8e1d1cae0e32774c9af134e0d6402e89c511f93b9603580692af6413a18fc303135e269c1ac805d11fa0c7c4e2c2f7137d0c7e0b3816d134e01a40108ef11f260cdc70e8ee507190c0e77489af11fa269c1ac831f05e2032406c830301ae019c01081f1138a22640dc8ef11c760a34355914307153bc64d7806b1de2059c86a825f22093bc6035806920463bb612f90309dd326bc47e89a706b20c7c17880c901b20c0c02e806900ce004c0108235136a085c748902302ce43524e2c0d7019227140f84ee79c763aec0b38356938b27144d38359063e032406c830301b601a403380230026008497e867922861ac435580b5090a0a3436b948b1f4638ea4e2c8fd134e0d6402e864322862712772c0d701923b8672b81f09d13166c2414e7f8dfe15024e2c74d1389201635988049cdb04e46844e5990ea1f9496a8e2a937738244dd4a1991fa1d3450c4e578d66450a4d7c8fd0e9e24724d3c8fd0e9a26bc4d349c98272564c37f833a935f254c06c80c9061623f40348e5700ba23fca4b896513660bdc0a99048935726ac4e489ae9caf0d948654e438d56482c4b1c7030a6923f6a9688fd06d2258a71ac2611d21388638d87309c3717143044e138bca4ada704c06d00d6380e3108e018d9244f23a8c6150ea11f661348eb282df21cc43e87f70fb21fb40b74dff8a221e626fdc701074a55ca2d7c3c928d216ba6fac4e50e8137b6864872f21a9363611e83529a733cf40ef8fd49a1317342a14cbd825257da62ec491113d316e04a8ff698ab16f42e28520989f1cd43044c49813e000240bc8171a0e1d2c68448178e9a1d3c6c241c3892a010422983e70386205c20945ab8b56138c1ff49a9abe226a261fcd390e9e37b2619c68b0f6930c6238942a985f0bc417b8be6984f131424884f9260e029260fc2f705ea2872608c5c50a8530368ea854097fb1c045fac51f0a3a00c249eccc51a820ecc67b4443927a110c79b849520e92ede5bb8ad705ea2c92461c4cb2c45177e2de85170e3a177c4618572976b075c3044bad8c261aeca5f4a478e8a1cec3044145948e05143244b7daa121d0a59ec4b31c452ce605e84e51ee516a638180bd050e1abc82f8a530e7216a438c87990e011f7614387dc965f1394a7e4aeb8876386c1db4a9b812e3a2252ac08d26050e860ed83a12bf1294698b872694370f241d348c7918e4852505c5e3132127fe265905293fb57bc00049f78b7a17842db49f38e86534c3a249f1a5be0cfa4f7c08f05864b0a3dcc7b926ae549a4efd2f504e915f6a228f0288cf15f4923882b08cd277606780df03e1273e23b8676939b56a437d907a9327420c9364593906a4fc43e641698b2605a24b8c57b025622524abc3f1281d2556364885a92830754ad24929802a55da453c0eb114d249e20280be9233184ca6449158e421794483c74503aa101a442c183110923de72c81671f2d232e04982b6918f503c9dd48c383a6229245fc1830a1622d245ec21909d922d6a9d955c915b01643229300914f124445348ab8a1e451a453c4c524512296ac081f0912f1d043a2873b112d226e3a78cf6912b3d2c936486dabb2304241bd5c90252049c61b483587665572108c313042120be6728a6d025a2ffa413c7451043) (ReplayFast.packedGroup 6 0x27dc2d3c1ed00f9164e2078719130e178c2de875912d6334c2bd8509248a213443c90c119b2569ca0e8cda8acf004c37686f10bc61e7c0f79586876b060c2c9439b9026508a170c2932b160b843a141818c4252aa0b7c3b50d0a159c0b78cd11aae060460a8d5510ca2ebc10d83131362171c3ac8d530a1a07b453e8183024e0cb43f187ed0fee1524ae283991ab2356c1d88a988303004c4d88d550e320e042688c7d076221945d783150b8e254ca9f8d531ab6143449b416f8ace1a141da816f030235e21b9c5cf2a7d060666e88651776060461083130256086c19687e30fd60dcc3fb884f0c16183c3068e2d1b0235f46b486ad0d92169a0c0c01319ba35cc4e187190702482c2688c890af60ec445f817383da2a220b7c835076a1a142b3818102e60e6c0b78c1917660c4c095821b065a1fa443c87c722ea35bc59690a31c5651ec6b8860b04ee206635695ba82df0ed43428567106a06040b9839b02de482c2bd895303da142c40c897d135704ac1af889492fb293c60b88bf29223dd240ccb8717d6086c0958819284505be1da86850ace20d40c08173073600140f683590b8e1d64a9f897d1ea22ec453f8d67165605bc851497d949e2dec56e809b182e04a410b94f08eb3004c2ca897c873735b460d812b0b8e0e6c905857b112a0d7c641439b802626dc1ac872f1ea225f46b14173876a1a142b38835030200143ac801307021c6400284d107621c0c0b98bb319020c541cd8d710ca71ab48ed439b84f20e5c3fd88770ca64fe20b9c01307021c6400284d10762482c2bd81ed0b8e254ca9f839b062a142c0b988bf14fe2a1c49bc7170c1e09e49f948bf830657d482a955c82e7142c5dc8a3f1762183c0b995f487372e1c52e8c87030657d413c905507351d6600983810e3213441d8920b0af635b4641831503da2a0c0c183990fee211cafa418199ae33545ca850b0eb22fec49b8cdb0d5a24dc66d821b02560604905857b2846167e426885110f21fb42cf418184360d6445f832f03022c2430587e919b20bcc3e386c9053e09dc35149378436183c09588bf241615ec9989422917f0d641678b088eb333541c0920b18c615ec0f68a6b0702142cafa884d108e21e42e389532a7e334c66d87170c1e4fe43ac8893841e0c3c19c48358d0a1c0c8ee83b48acf26ec34283b51306159c43288351af2341c5dd8c2104360c4c095837106e653449d7860d1b0235a46be85e52b4d20d64d9874f173a300c10d868f862604ac19683730fd6183c306884f1a0a340c71695a70bca33f22b3c865137e142c4da868f1a0e2eec64483150766224c6c086ad252a2a240c188bf106a17443fd95a71afa18342b3489387660c54307827923a20d543fd86b911264b6c38b8d6891433604ad38d7c8d1f142c450874f173a171c3478a71030624dc68289ab07621e4c7ea93cf0d92174467e8d030e2e2fca4d5c0130306265c18a850b0e320e6445a87fb0ba2212c9c28a470af657d249bc3150c1e09e49ff839d0d721fec96d88930e2e33f2347c315252a267c3568cfd1a0a1c5c307827911261fec4458397293e1a3a450c74f18d9219635a915a8ca7085c59645678e2a224a1cac60f08e2142c2078c3124ba2284426839523691006238842c876b10042b383b51a8e333c6a68d431a92183c7048cf9164e07b453d812924d215ec905835907020b3c60943b58802159c38189ab0ca635546b98d710e9e33fc33f81ed150204a41da85070a1235849e7924b25b65004400c1191139194e4d584010ace24dc38c8c610c1e1d946ae874f19f619fc0f68a7d0306194c283850d1aa64b6c2ca85e50cc615ba329c65323b21ae4432879310020ec4aae8c7c98c326ac2008567126e356c6c094270a161d3c6828c6103da2a1c0948529109a211c43c925f0fee504c2d186e70ba2523c1cc4c61830607b454349ab8802159c49b8d6d1aae35dc6bd8d01135651fc432880118c21ae43c983b12aba320a630c01328fe2194400885f10961c6428589b70ca61b9c1cc83b1279e13446b183811c5a306a4d5c18303da2a0a49bccdb19ae334466a8765881e11c43b294a50859159e4d595cf080219ec38f8985126e35cc6c08471081e159a49bc9a708022614207867308e21b8c21686d9126d19ce3a58d828acf1d94a42842c8803100437886f70df61bfc34283ff0cfe569c36489550ce62a6450088f30d5e1f3c630856709ce12c2704c74f1a9d2f2601594bc9433286466e47358306027c0d543ff8dee0ffc2d592ba8803100439b87350cfe18844aa8577179135ee3a78d788e6b100439a87370cf61c7c31086c912aa1d0c34bc5772b6d100634b85770d0a51cc24184010cfe2f2638187190d9248c4ad687928d2f1a5c500867e8e671b3c9c246978e662f2438187930d2e1ce2697c74f1a052f26399867b15331c7ca124a198e96337a4dfcd730e9e33fa4ddcd5d13731d3c67d49b59af226ce3a78d00930733743a78cc68e670b844c187330d5e4804ab949ab9aa21d2c6a749a78e9635d24c2cd7b0e9635e24c1d30d0e721bbc35086c90cf525fe143943b0179244605c891100a202fa4bcc5c108fe020cab885b68a4b357c2928d7a8d3716f42f186fb0dea16cc34d894892eb18ec380496f8e3216fc2cb896a8c53004c314496b8026178c9f38a4712912596364950e9293)) (q (ReplayFast.packedGroup 6 0x352610a821718350a6e7989025053641023dcc59d0f71351e1ef89f28b5b07b42d640218e2e0d7c0104d098886133c0b28d0913cb2794248848f1ed127968bc84951ed9133e26789e5091e12547224d099ede462c249917a99b30dd4a674cd7a09240941348e7093a74d8c4e945f19d762ef43a58bba834345bc0d085e90e89134e39085f109a53356a3c81c0931f2cd43a58b368b5b16b40b788170b9a1c1c2cb8cd5131e35e266ac81702de165c2d685cd0e0e1d3c680898f8ace263ca594ccf930a1a3a4c7c5cd027201ac6848a1100b2263a630cd750b0e35822d6c81702de165c90585ad0705306638c8a47270916b640b816f0b9a1c1c39c81390b9a165c39e806b1a12144c02c8427095612d43b185ad0381273e37d86ff139d15ae14e8ac482df05bc2b583c90d0a3f54125871928d224742f48c1918b71e34618c1ef01c530660f6856a982711d419e4c0d83360d1413e90aa97fb1d2c6b4491d8bc62472347c5c90d1d2fd607b80b697e7054c83440138026303254dc01315352f8e0098c5a978f004ca6d4bb980262ff25d9c01317e916be00985ae948f004c523477980261de24f9c01313e51b1e00986c68e77004c39d44d1802613420aac01302a909260098248868f004c1a341f7802607da1d7c013075d232600988c8975f004ca9042cb80260b2a5cac01324352e36009953c800f004c0034a8180263f3202dc01300b528660099070941f004cac347df80261f7a098c01302612436009890c93ef004ca5b49d3802653124dfc01329d526ee00992ae9373004ca6949b580263d7a4d9c013141d0f1600983c49363004c9ac498780264c624c2c0132639260e00992c692fb004ca364961802625824b9c0132715225e009922c9113004c4e9485780263dea40ac0131d791ef60098fb48f57004c8f54765802647b2071c01301c500c600980308bbf004c8ea45a9911222022b5c56b1375167e1c5945a8ad715ac680881702de16a460187650b52300c538812d1a02265c38185df0b8e182c9068cfd173a38b410d859e8bbf16a46018d0102de33e420785df109a21e48608d03282a34144b290f917391d9638185c90ace33e4207899f19fa38b4426885110f21fb48608d0309aa1d94aa88b9d296a31b23b2c7030b92159c67c8d050eca33fc2f18bc68b5334044cb870302de1ef453881290b522e7440a840f19f2171c8ed860b0d5a33f4682913b109a21e43d593f8902b177c426887912e62c5a2d4c7030b52477467c45a99a02103c2ef884d10f216a43718d048bbf29c4094913b0a5614a467e857b0a16177c67f47bd82de340438185c9133e159c67e8c0b19f21424207925d283a213468288792aa218dc5ce87ab842e2c5a3d2c31707a2078c7ea456b8f4a205c381816f0e9e270c6bc8a890f563084096856b0b8e48343058bbb1ad2086c71683711c1915ae3d2874f151205bc40b87ab184204b46bc856b0f7a35a42ca89530bbe0d646448d732a8a142ca8247bd9512308409685090a5221443f6901519111eae54489c302521eac2e3860b0f7a35a23d5c317151235e46a788151ad216542ef8d730f561d946c0481582521ef62c0913b10a21e5459a837902ea054c644460b80261c642f28595112d16a618b85a90c16504a3d5c7030f561c6433f95a70d921884aa187010d52158cad947ab8c4e52623d2c16f102e1c0c2e48d7b0ace108c3a7856b0f5630843d29551177653ec64447a58e0617242b38d4f1b021d943d28d728f57267c6b4831710ae1604644815d10291e962f18edf28e62f1a3acc6b527d11af62f1902a8d1f004c8074567a41a16ec00e45258bc655245c685b688ff1dfc33b416f82de14942b38593137605bc2b3852508fe164e9f3875888ff159c292816f0b821c642f186bd12d61ae42ca89b50b2635a43478a89025244ec4268851111a1eac0d3817d0b6e11b423f8f491b011a3e292816f0e32178c83f87bc8b2714940b785930ace26d44be87a50e9e300c3478219162d25f638c85e30e8a0ec435e86b90e9e2e744c38c6d1a0a0c544be47bd8026178c3de497d8c1e228613c83548f7b4f9c20380df1f69169e1ee8fd48acf159c29285a702dd01f603e85b68b4f1c642f18745079a16f43de85a70b6d1ef600987190bc61d149f3947329d5159e292816f136a159c6ae856b1a9e178c3de857b0b2a35a4284925d109a21e4a0e90c11141159e0b785e3136a14940b787bd0af616544dc874f19f233f4207850924ba213443c90c11a06569ca0e8d048a4b164c0b789850a4a260c40b85e30026322c18a89c70b8207bc2b388351afe25f43068501298a561c00787470dee2ef435c9549205605f49ff8d82930f178c2e0847f0d3640ac2db80830dee467c3a2498382de178c40b874b0a4a26142c9816f0026322418a89c30b8207bc2b388351afa25f430685012b0e531400786f70e8e2eecaa4902b0d7205f49ff8d8092fb178c49bc9170c111496ae7898502de1ef42bd85251a9e36144c0893721622f8a49bcc8906d62cd2292c16f0f7a26143a58d510a4a15ec2de85e3126e264448786b91b0610b4a0e846d0a0e16ca49bc5e30b7a245a3dec5bd0bc625ac35386f70f7920d6009871f09aa561a2c9ca1919a2335c4c3816f1306164c3ac8cce90271ad498647598026170438c85e31faa07bc1e6958728e6) (q (ReplayFast.packedGroup 6 0x1b6405806c8f57202c3d54ef18a663bc2462c35f118924160ed890480d7173403548098e422022153c2a70d450e7e38a839e80b71bfc02d4f9b80be48722eec71d0bb927fe16489fe8f1b03743c646c18e0e1b0223dc49108f5000e0e4800289531abc2544131812604c27cbd4692a6d05562158154868f10ac1a344118e2610424d9c9b31e51316e3a58c5a9f2b015c7b14d87a11a29940ad49879016261a4e7c6f7139d3236206840b191a054c6c344478e461bf422389b08f431bfc19987a09e2f1bfc78b95489adb1c7c6b64f938da62f1a1b5c74b06d5319e38083f50a66319a5d7c7090a1e11cc3c78133175d078604581e09adb23246b646238c465262223c4470ced1e863d08242904f14442f188272a91090e18c8a87048626c27c8c1532b0649aa6fec71f0e123cd46fe841d28ae1d0a444c3d1079e22227c5c1531b553e162f189069f07144c5434f7d8792217278dc227182501b609c806d2b2608bc78d46eb8dd634a27bdc5e31eeb13544c886d50f793db61b6837f16091bae1b686ea9423056c846851514213da62c68ca286d74734591836b18ed3d7e1ee93ce9eb743dc3804f518b0e16346d64f4d8e3e25aa7a5c3c908393d262bf8aa49e8f04443bb44dd89ba52c279bd3cf1f064b6a634c31118d13cce09394ec8e1f184ca7045ad8c2611c42d6470d8e1a1c3a798c3a103b6051c19d4f2d86ee0db456c4f2986720cfc09a89b09e4b23fc19e4f2391fe26c419d4f218ce211ca78fc339067609f49724c138632304a78ec01b016116b618a85ac8e1f1c3c3888caa903f16f440f4e7f9cfe0ae240fc6f5103d3c6e11385de8f57173409c90c500d614f428a87aa869b0c541a64f198d6a1e7278bc5e307421d1278ac41906322a1a722c7071c893c4e38281a18d62476a0c6c1a1031a178c2034f118a361eaa787d55908493a164df93ce8c7f1c1431f8e84903f1bec2f1881f12913c363a68cca98371d2c60d4f0baa2e06fc36784829e1344e409f4f058bbe14ea781cc29013611c46254ef7a5722b52778c1151da13ba6088923e847f1acc11f4ee58c3a187c5434edf84b24c9c3514ebd819a02ca742c52d0e0139fe96482ba9cf318744634e418c2652fa6c6c5bd0e7135fe017801b046935ee28885bf033f067c08885b89adb177c3804d61959a2b92680c7070e01336e38385110e01321e37d86230a7a2a1e09d8a869907566429e44db89b611da62dc74d181d306e3a68a7697f71794523487390e64bc2543c133006125ae2de896a95071d2c3a68d3694ff1b5436980e287371424096839a94d714645d749b7822204fa4b3c50b2a0a4bc2455c59111551b362e387588d971b2c36680e288ff11fc42d457d8afa5222472c18324a5237e18a882584f20d32349c20b0521176e22283d28b5b09e434945a3862223921a6c4710a1a060c8e085a4868701642ef41a9835216920bfc58719a505be680817f02de252c1a686850bb617142cb920b0b5a25bc33f84d505a2022460c85e906b20d0c2d18825076222f665a8c30910b0d5c0b38e3a904b0c5441287f124d6305c59588851ac1209618a87e50ff22314ae6839885a30f24a3482d08b472fec6698b0906222314adc87e319b61fbc364949d24d50d0e2cb920b06b2135438c896f1296171438388df149e29fc51383110e2e054c10c82d114d622f497695b9080a1f8c543853b0fde1b246c689ce85a330642f4871918b505fe342816f0b2e482c1ac834d0cfe192c4b7894b0b8a176c1ea85ad136e2a0c60d8d631ada306418888c50e2e054c28685d10fc6497c3f78853239e168c93583530aaa55940c1817f05a20d0c41245db9a0205bc1a686850b5a17142cb894b12de19fc9058c8115ea320c52e896718fe2fac1ac82191832049c28685d1059e0cbc30787e3190e497c2ed85a30306318a680c16f069a1a144cbc38111b121ce0c1949290bb56343a146c390e6221ca6b434d869a35fca598816869b05bc2d68d7f10ba35ec40b8d07129617144cb8c190bd21b0c2f3896f24161c646808707062e390479c8b170cfe0ec439f834d173a0c1460682f3042e0eb4811954f066e273c29e4e758d5a1e721a6c7a5062e05bc68089651a0a183c9058045242631b41ac8719132e1c1c2e2894b12de306426a875919fa3ce43618cff0ba2525423b8cf90a1a235ca5f847110be41dc8358e7910ee1fcc37193f924720d32720c67f1c823f526bdcd7f102e482c1c1881702de252c2e28d7f0e9e270c60c85e90d86179c2e885ad10ba35ec6b4896f24160d64383831729761ce4071867f166a39041d88e75177630341788217075a0f6413b94c29ceb32240a9920b166a0c5c6b983590e0e483402286af1a9e51d49098d8111ae11c442f8e790fe63ff4080834d066e3a12720c3170f2637f43c5940090bb390468085ad14e235fc0b7881718da19fc66389970b8a252c70e8c1919fa33fc2e8850d0e2e060c45a885d0762183c3c986c91a0939162878bae9c8335fc72088169c871bfc8a34e4182de38744a585c50b5a1d3c4e18cdd151232246b48d7318320c541d9850d030617449324e3d8e6e0afa523ca470e81387628891031c2710d4aa44e0dab2a1dda704c71f11921c026bfc16f0b2e205a5cad55b172935c63a381d507a5355e0e9815c9aa7277436b4d4d95361d0a0c5c18b13ed) (ReplayFast.packedGroup 6 0x11ae03c846b1d4e09046c9489396ae224c565443787020d4438c87df0a1225dc33c84bf086e054ca798aff14c60934648497791d619fc2688f1b09823c4c1d8829112ee27845108a3d00f23adc13c8a5a93c323c442688830822324c1268b0092ef054c8208e7100f225dc5118b0f11e2104443f884692ef1d2413c87f1143a212447845938252164a450c71907021f7c4508a951932338c4f084d11e622d1c1a895b500f23a9c7408241030636a46d284bf09aa23be2de8524914305d41c087df1b0e0d44477897702a632742608679114125de738807916962c2c78d84c10522426456448ef87020d446c3862d0cfe12fc211843702a632344bb8af8886f108c8288e7100f210da450cc9f18ca2e2420885a90781224e30986bb1141164e20692b5131505d61c08d870e3205d40b78c891ad2270c33c8f1b02a6134459a8d7d2862431a1a8d2b113e105d61c087df0e3227ac0ba8aa513f632bc67684d107620f3479888bf0b26371a0bac3810e321f7c284817514ce23bc53681530e2e134418a83b106a21fc44248893290e2abc7898a9082eb23c409488510f2a05d40bd815300f22c124f5c3811b0e1c643ef8a9d194636b44f58ce502a613441e68f312022060c6db85938b7a178c2c9807d28e614924d9c2791795268e85c84531da523b630986bb073d22f639f95b68127024c04c84b8915742248c9482b86720cec02a920e8f430f7445e462f85ba1b5a245c40d295a40a2169c48b0c5e0b4c50b8d830b1616146df8dd908e61e841998baf0d051e8650b847311561a1432289b285a715ec1c093e505a62572317c48b01222ae43d08cc316ea360c6f98a170d0a18bc6df85c52be6190c3208935199622ac0ad92b121263762317c0790c5d1e866c18b7500f2330c55c8df3142e1a1434186190f4216442e28dd902a657cc32186b10c8224d46658da102b604ec95891c51c6e1acc04f8be48f43360c6df862f88d6036c6d0446b89ea11aa308c6430c82390c19c45478a8e1a122dcc6430cfd151e7a2853702a913067a2822b08cf3e5419f40918702024490542d387021cc438d86f70b8a451c33793e881230e044a98597012233046de8dd71b023ecc28481530a4e21443ca817700f22dca048c38112a6165c6c3809105a6119c6c58ca11ab63e2c5a684f500f2415c96e8e7088cf165c04882d30702254c38488ed08ce3c6c12a87190fbe23ac26883cd137e180c2fe84f71a8e1ce4a39864300fa27e45b18a3524d22c42233cd9b1b9a35dc6f384f50812119a169cf130cfd02461c089530b2e361c0488ca11ab63e2c5a6807909ee39c2048c679097e02446cd8d77155a2da4126c4f500f211aa048c3810cf2165c25f842312a6361ca13892b284e19e42cb842312a6181c2fe84f7049a45fc76984c901de02446ca84f51acd02460e6864b248a1534426917710f21dfc33586630c5e18dc8bc91092302184404882d3229512fe2e383810e361c2490684d50fbe00140f78bc6891734fc2458d050b0a162c693894b1a35122e6828d3d14ea122c68784f5164201e42358d1b0b2e252c5908d271a42284493392dd20f911ae204812908d620ac295448b934629d424584bf1dca106c2cb8227045e177c8a344bf8b8e268c3058a751a3604a46828b2100f2349c89d88510f2a34840bb448b9a0a34d42458d1b081a04a459080792755122e2e38d3d1346165c2458d2114221d645d383052a3e2c82245c5c712a6537c3c787a10266391433f40138a8e12fc20d85cb0d62431426080510026577405880cf01f2122c92445798a2215e41f985b89e7b0b9c3a1441f8dca14a220bc09701260af2124c22b0d6a0cf412486fd082d0926115842b067a092437e841e9e3b16246104ccba18a036421089828ca34dec32882be997b3c5c38048a39e3a12e2449c60f10ea228c44993f8981f183c9474ba9883623f20aac155085608ac02290ad218a10844d84a77875a294c1a249c98d664fa245cc6b124b1090e121833a8af3144483088d48803103c2004149829215e4375c74d0b1a57422bcc74d0292161c3a5894b1a510db602a8938863b26cc7a2414982920c720bcc219277d052663b874b0e9a1bac49687050e220db439388b90ec222bc3f788b1109229dc0bc8d1d197a04a4afa85271a5234c428386e90e423eac96d85e512d63c5c0a48391872215e20bccb2306da1c941c58d0700f23cf4694815302f126ce78a83388dd71d3437549a585e22f52375c9c9125a1c441b6872711621f94801874b0e0a0db4392838b164626945d49421181e26cc016801b0dd61d94683921300f21a0c5358723062e1a4c66582791d6d1bae392838b02b616643755003925a3ff638286b31d953fde1798ba093931d34496874b0e4a0e2c40585cd0e0a1c441b6872711621f945918c0f284242145d4480b9392202c20c89b29fbf0af48dc82be9ee3027c7b84fcd9e360c5c3c2945b288208bc4db4fb5883226c279ec4730b224ac476d414982923cf4a2e835098ef1d343a58c769f6704a455b4fb1a49e495a7d5c9dd1e6d379e6f384391aed3ea6094812b149d3e762e892929dcb41ec25f8ee50a8d011649a8347023e1bf402242438dfe090a7bdd3e71ef539e630c8e7897f71c845fd49d38792274a2b3c5cf0acd164e48e8592918703c44614987930e01b278bc6f91e2d)))) (q (q (ReplayFast.packedGroup 6 0x2446c389d508ce0ce419f8f63009e12c406d860712f63c5ca3a8976896322f44ea859907020cfc7b1801b06721bf43f083e303de23b425848bd8b320e044ea833f1ec6013c00d83390dfe1e142338c131b0e15ec0ba80910d9a52bc39b85fd0c0e10d42da848911791f864ea85990af605d43f0809093ab1c244ea85358c8614d24eac5990702275439487951e3e19fc37e83170632001411a801b142e0f8c0f784b1860e4ec407084b0942f1bf437f85990e12196c36989be93ab16641c084c10e12285c4ea91dd0845285e2cc83810e120f8c30193a893ab16643ef8599070215ec0ba809109821ca433f8d870e123cc430185fd03de181c4ea833b0dfe1bf42da86cd132e4b0424388bc93ab07bc2fe85990702130433f8229027e009441a48bd917a25de1b48d09168122f66848c949173085c74b47a1aa3210a23cad27f25020f8a0bac4f702e91346016801b027d05d60ba84d10e4a1a0c49687950f4219049f483dd0bf210723d0c68309aa166438f832524b21cdc52385e90f411e56268832502ea24b439286830c8625dc9f446939f460a6a22bd11f08ae4492268c175125a1c9434186190b321c242608fcd000a134419c833f1ec6272c37f86f90036015c92c873703de18244ea83e3132e112445e44d182ea24b411787250d0618642cc8d87097f1c24268434d8e963bdc5ad8b65146e2c4c1a68b4284db11240fa417582ea0d6413684bf25620cfa25fd2df04db09b4342862d0d06192c0ba83590e121e5419c8785067e1bfc37c831b13963d8c2cc85d90982361c00a801b00ae013c3498f4311721cdc3049533291242ec4ea8ebb097e2ef24eac9b907be1d0a4e5c3390df21bfc19f86190e123d8c26080150036015c9d288b9020a0f8c39d95b68f2b09b40ba83590f2925de0f785f910691e5638486830d0a166430c8d87045e134638f84b39e120032136c17506b20d4413640db81b619fa136c17506b212cc19c865d0f0a0cfc37c83190af61e5433f825511d6272cac584d11a720f2c2608f630dae036c78b8057009e033c26f84e5276209b471d84cf172e2f045209269177d09b6132835912ed0996136826b04ca42d24e5ca5b0cb925de684816506ae2b1a345ce9b1d421a2c7474795896619740ba87e10f29238650b8eb08fc30d6419f8f63002a13544df465bab5a135425844b382ea0d6438489770e3619e4398857b147a0f8c0f786070c0617f44f882230452298c32d8f0928b60cec798958b0dfe1f842da86cd258212cc0b78f9328ea34244e589d50b2623824f8c7091e3e1bfc37e8317066a27c2531c17506b225dc38d873114b717f49c24a3d82ea0d644bb871b0e620f7c3ca4a179d56114c75644b388461d64259959c932f03544cb49f1a5021c6c21880050036265c00384b0932f3e4c4c884e72b6d25de0ba867f0c860d6438485352415237613287c98f92118422d91188f932374891429b9d823c1c3458efa81b305d44cb80d9053625dc2bd85c50a860cdc09d91470a2a144c37d86f72256268c4f286830d0a57fc45c91c514064e94082956103361f244f88e3b13f657923e4c57b08c611743e4826921c9280e8a386fb0dee17144f289e103e927c62c28bd6934716145ae49778b8a1846308868481b305d44cb829b01b2268a192ceb5011103662e287090d061a1432586190c5a25dc4f88935008a22e406c815b2ac237e41998105064a1bdc28885130a5e37fc1f584bf1d7627ec9d295e493f749548f244bf97ae12fc5c943258e3e1c02082c105064927c62e289eb8c864fa24d1c175132e17144d189e5a5624b7c02680d893470a6c34186850c3225dc4d1866713c3171438493e90c86036419994e50feb1fd423b49a383ea18642e293e90c860364199871f29c925de2e286118c824fa214dc29b0b8a4fa434286070c210a6e2e2835127d21a0c34280db2bb61904321876706721e1419f877f0cc60c646c38291027625dc05c89e51b2e2f1464b815305351d9e3b389a322363b62121c537082a090a4c1c983215602224bbd19523161a2c89b479d8d621e72476d27f04a20ce4501833e8f2b17f47ea4437950e0cea12fd1a126ea4e120bac1750af642042ec417582ea166421b8d6b1516357c09488f110a21e544768b371142322c0a98fa102ee11d419b902f04be09a481e8251209d23b62cc8d6b1b0e372464548a183ce0572235c153197510de21b81750b321a0c32584d50e3e3d3444985990d0a18b4789848708d6228425f8aa716ba09346cb44bf82a612fa450ca69160e093464b489383be2cfc3a244bfa0ee12fc933937b009a0ad496e8f3b20d241bc0e1907c897f2d142388b6688d716646d78b51194a363c6dc807902a611c483b93bd1df510de0ba8abb1bb6370409488f110a21e546628b7702a601e40bb423995f2054c5a3417582ea0e046c387df0e3208e40b78f1b098219e412a800509a20ec421b846b1656334c63f88ed1ac911ae2358c85170e297463188f123ae0f02235c153206611ac5428241144d11ae4788129273910de63e8b291ab223b4668423987021c643ef81751b0e22841a8843708d619e425f8893154228b4547860f00f213d411c48938b262d541268d9088d723ac33f84d11e36130478983b104aa11ac57d8a61049a323a235c89300f211ac75382411545224e58683151125) (q (ReplayFast.packedGroup 6 0xb4c19d833901b649fc4a98101060e0b743428419845e111c34143438672015419a865b05a6036c19f841912a61a0a19fc9530d090ce616983390df21bfc19f80db12a64e7cb0083430d051066384841885370a6c2b9417582ea1d9a32ec22b0d09061e0c387c88c234e7c53281568a8f151c7c445f18be21844231846522c51846766845f1d8d17c645e8ece8b9f14dc974452f80b21e82259c70924ae5264788449fa5b6137c79b4419844e18648368a6b00610d367fc8fed1fd50d0e33192da864b393c12d8e5085a73d7c06d429b81be4a4210fc02d0851080e83e92791cf9070e06c842312524cec09c806b068614f20bfcecf22e6116c8b540db83da024206cc5cd0b9e108a048c09101b217144f240d981b20b4c0178019043e0e0404887090d0a089c32089830a721ce206cc0d90122087c169802b02b60c64017801907021a1434182272bfe3b9430f80bf238a192439b80db064a44ac29d86f7038631841a693a52ac204143cc829b04060eb40bf8c8b1ad62ef40a9835682ff05fc3a58c891a9e2eec54488df1ad10d3610f838101221a1430f82270c921cdc1a641c385a6087c1c086850c3e089c324873701220c9429d86f7005e3b9405f912b01b21a0caff8019238a0c640e193a52ac204143cc829b040617c214dc20d13f619da0e1c2d3005e024410f83810d0a089c77280bf064a44ac24480d90c3e1a0c06d8019238a18b44c783e10c961f64101866b09ae410c14d8269038645ca1a6c53b0dee1a0c18c89e11c362ed41ee81ef069a135ca50434d841a2a6c33b4325843e0e0434182d30d0a089c04880190649036610f82d307020364113868481b3024410f82d3005e00644c180d90a720e0430840d985a60c640178019043e0e0404886850d064964aff8ee5017e1cdc05c80d9083244ac29d84890966080c33584d703ea55840828799075a0d342c780791dd63b0414d8efb1c922f0c74f434d893e3aec569834d157d12ce10f838124b21cdc04884190a760b4c01786851dca02fc89586832bfe18e418c820d09664e9450144b38dee07d433b95610f3227ea20cc21f0702024416980190d060c96017898306321c24297944285a7087c04882d3064a0e0434284210c8a1064543898285a702442598935043e0c941c087090d0a1a0c92c8737199604ec1998d6c81b3087c1ac83d501b20b4a259c21f070212cc048454788ca116c7bf43518efe4dd4793421f8122087c1a886850d5657ca20ad54f09ae545a1a8c21f01220d4433f86ab0b8a4c321a8c5971c410946364847e843f087c19f809104a2196c19c85471e2a17149f4813b06320d4420a86b68a8f087c04883390dfe451c2fe82510cb607bc2cb88350d0509863398ea684871914a8d421f84a2024410f80590cb609841288091043e016412187092411090e2e285370676196c4d8824327d2106435b421f8122087c2a3465b9d6a00122a3d1470dee1cc4259c5c50965087e04885c50e1248ac10f44b393d61a1221bc77f25d612e2130c22708320d420bac17504c22374764916908a63b1a128c09104a21714aed84370cba1a1224fc58f1345119e3a58f6c84a30944115867e886f165c2a34351936210da128c22b0122087c710868482e305c48888167206505c60b881652079092675684551d55039eb1f878101ce3dba0c3c1871d62118c88e418788ca117c7554091830e024496f8351009a0e0405f868483873d9c8b281c322d5061e12884b301221c243428683030e1aac05f87df08ce196c1f093e9093e0cf437c82490d920602124c2490f0608fa24fc97725d2198424f86a08cb71c24855897725d21984350849f0e7109462598c1301221c241c0865d06721e1419f84670e521bfc37e8f63017e005400d867f0c0607bc0f3834b0d96094432d877f07c651943544251a46256dc12883e28ce7442c22d910e896712cc4cb822b0ce60e0434183dd1bf91f7e3bf86631e4d19ce4cb863d045e12cc384945b0fbe19cc34147df8fbe12ca4cbc4b301221c24342867f0702188438d945b00aa3c22259c091132e1a143418227045612cc1ee897b196a0a2a4bdc6c92a2d12ce4cb85990d0a190c117822b044e02440c3868312f61c246c384b30d461f3c1f144b38cc212ca4cbc38124161c2429a897b07020f8c048867f0c0607bc1a589f092f702441f0810126ba25ec342867f0e36265c398497b845625ea4cbc1010e12180c39c834b24fe1aac9d8867f0c4248c43bf86a892f74ec4a8b47d98fb2403474f826321a91f6688287d9217925de02b8f0892db3a7c87a845b21dd23b602b84288b272b3c5698a1d0b262b2218fc8ed04c60c7a476cfc702be40f2470c42303e922f6ad591728f931f2475948a1a1b2116c86e47e180aa080438087790c3a08d23e4d11f08c244b225fc4bf1d62116475644bf88ba1194891445788ae3aca258ceb3224a116c896409189ee02420bac7c911c102460ba895d07aa02441ac82d30f6622c43a58849156e375c4788dbc81230244258865d0d0a1a0c30c81750e12119c19c833f0982272c37f86f91ec6006c06d81f508920384067899712d912c6048817512ba0f5438484b10d0a1a0c117863d114212fc1ac833105a61c7c3d9870111621d2c28388491b7a3ecc29346738e3e3c22258c0912101036e3398d80812305d42bd85990702) (ReplayFast.packedGroup 6 0x27149b2838b072208ac22180da8723024414289c507163ad40aa8709075e0c740978721062e4d943f087650d090a161c8831d01223ad40aa83af050a0c5c38488ff29321874221c6230cf90e460aa8721012227441c843af81222744a2d4391862e3ad4384878528b601540fe83af12721c043f0861b1dd107663cc81d90ae50c76221815501223ad4003894b062e1c241c5882b063a1e14a2d822304520ebc4db813f0722417c4c144438a4a055404880071296179439083170e1216f44b585170e02110c30c89168a4b024400383170a4a29dc2cf45258122055418b8eb5000e252c96d87091dea495c1c58765088511fe38f868287af28e45a2809f15ad05560038154867f1d6c756825b1d91055604883171d6a055419f93650326170c92083d71766224219fc0911d6a11fc292822902aa088c5d9833f062e1c242f1865b1c1219f223fc33f01220c5c221833f01220554a8391ff0d81110e1c58f1e87eb188423f433f8a4a24fc0aa4289985e3504617833e82ab1a14048831702aa4d9438486431d95094630d86ab0e3e09420aac091062e110c14486830e3e1a1438486b3045618640aa913907e90db636193f885131a0c0488317088629dc144836d0a4b541c048428981220a24a8344438b3e0242144c0910e3e0c5c3848619044e1c0431381b7a882110c3cc4191862e0eb45298c0c831b0ea40db87448123001c0488289071606440c6833a89830f5ca4044518da21b3c07142e18e3e1aac36485a88513001c144406d930e202c3d5806d066218fa144c09105c2052434182890e3e465c1c587091d961b3448a8893047654c426042898a4a024422882e102922454144452581220b840a486830e3e465c1c585c9122a224caed8305047613064f0889b0c22237c6a044518716202c34242e1922a114404887091d961aac33e420b84160b82048c00701210f2e1e58cb488d711c42604091922a024219fc2f317550af636492da850309dc054c46d037d024619f86830d9a1a5c04880070a490246341833f0d2e1b344f58997012202a400382810bf502a6341871f033a0cfc34b84d50d9a121c4f580a9132e37ac5588ddd1b3a060c238889308d6405a054c71f0d6608ac4e495ff28fa0b8415e865d01522cf2048c09111350a063a7828118f127ae19f81550d090a0618a828114f234ac69f8d330e2e183c0c1850d24b5189e3648627082a453a34bc6cd0e3e1c2431086af0d92243c4aa8d8d294216ac34b4997867e1a0c4f5871f104f188435786c90d46553c23f433f800e0cfa3efc28b26b6304a313c7df0d090cfe313868308a2052419f44518e3e188436484510d0a1f7c33b4627800e1a144f889970d061c7c11d8827033a27ec182838b232e189c44d874f11bf2eac69f82f304f244ba313c8df0c4e048c00949fb860a2b5c5ba8b1514722edc5b38279030642424f8c9eb132f265c34149eb800e05224cbc71f0d921a1435585a99e4e1dfc0c044c1926216a4a65442b932e37c218ec38b098105562158155045602441c5831c80272ea400949e597ae027c6cb4929925225aa4f0cb770e9e2c924eac3cd03312746003838a927f1c243218d8c917f060c80540238482054c01143918e3e4b6c2f283908c2346fc3a7861117ce42646f945fb998a376c6f98dc10bf60c5428487170c1e3e1a19fc71f067e20862cc8f4c867f224c11d819d067e22fc410889a917f24fc45f48218e9e29e463c8d2b1a6634fc0c189d085071b24ae1890f29420a0c95f452589aa1c7c2924395a67e1d5a144cc3f072a1d3c67b8cc51bb60a246f98dc106720c5438b9500872b31e46888d2b199a34cc69f81371a3e1c5c1ca45258bc616f42928821083924f628b925687eb0fd4324489b913633322fdcabb19ee24f466285fb1bc9272e92f91ce867f0a2419f49b3a7be1d1a45fcb931736292c5e58bab17b60ecc45f419fa0fe1b5a0a3c19f090a522406f81470b690ce619c8da293633c2c1f981be9307146c7d841918bc606bc4c18906831b178c0c886ff0df20632129c25328623cf24d1c5fd120d11ae2358dd0932f1d3c69d48df9be6368c6628ddb17ce2aec6f288df19ed260e37b954892f33fcc3f84923a78a25e211dd1e504761d0a3e7c3d310b91a960ea8744831b0634aa4466d85161f3c4914627957633dc6a08cc50cda3792241c6a30d4a189c2414979913a1d120cec19d03b6592a452cbe70e9e2eaa140c74f1a2100c601883af021e15ca01cc039050113ce4fe8fae87eb0fd427946a78d4e037c45246cb826604ec384803107ea1b2a32bc60d0cad25de3a58f0c92531bdc70944518d921c7c48784510e851af62f5890e8d37178c34d86bd12f24e3246ec4eb0c11133ea208345088703741468a52869b0d34267815f088522f67a882888f4314dc3d0483581c2094a404c35702be38ea3e4c5050f29151e2a38e488f4313444764795976a07c2365c13b1e0919ce2108fb48c6345c431846619b7e26cc673465dabbe0ae232dc5bd24dd184666281531bb5111e8d38ee308b6467220cc6650d450d0e39086cf2a190cfe6e08abb1bca49a467b4339881e3702169c2b7057e1abcb2740db9e52088c1148f22800f0b4c06d89530672197419c82d301b6254c32d844707c607bc0f3861106860cec37f86f92c021e54404800708320cfa223c65b0686))) (q (ReplayFast.packedGroup 6 0x4dec92681f507221f64605874f1aba16046b441b7807e001c1c588ff0e32224c169833105a608bc11387090c7a1c6438085df0c861ce45dc92df041a274412f91db26660a140db83ff23fa07d4011428585a608bc11385df25be08344e8825f0e32001c14289b5080e17dc0fa834c850b19b414242d3800e02fc855844501710836856822b0dfa047a01fc00707161c64384863b0c8a00fc199805718ce44e4772940c807f001c1c588ff0c8a19bc38c88930e1242ac8a1803f215a1b3437f84450f06480c169419d867e433a01fc66f22861c6432290ab12d6001c01f844501723c4ca3e828b136102e638c89b50f9d00fe32290ab0cde27ac8a1871912d6067431d804d13a2097c31687090ce6108420d873d041a1d8c05c823b0b06001c8558305007e035c2238c6d198e33fc79c8a711a06090445f44478e9e0ed65448d7d191233741da8d7281af1f6403c84bf01ae0882162c2f71349088672a8163209500fe0038305072200fc2c28b1b0e9e2d6a01fc323096205fc4b68547088e0b1414e803f044227c656183b3158127ae38c89e18bfe181452349d185ca551c3c948ff800e45320cfc4df033d0d3638c870911fe4ccca3a8023869a31ec5938a7b1a86352c0118d44938b09040a98f8e936f307c51b49b581be17a40cf4997889e11340678ef887f70fec22649879d02428422d909c93073dac71f845b1edd256e2e487032aa2383a455c8ab1db92536275937e928b25141788bdc928b2b3c17a8b6a927f10e404f8f7e91bb23745bb419f833e4e1248bc6b3017e3f7a48ac6fb045a177a481c5c1102523fe40f8f17177123ce1738792883318843db8418897b26d425e41ada4a206b246fcdbb025a2ad246ec37518bd17868148ae286e30dc41ba837918110dc658e837115c909ae6b08acd042e2e02133c00113fa0a747e542658b262b1212ec25d04ca38d4746425d84ce09741358ea487f751141fd453f83064bba23ec5e108fa01f21bfd141084e14fa1bbc37f06ee2bb2465c0e105d240723cfc5c729521e7c07141f7812e232a078c1f71be903b607880ed1db117b62f686d3132122f637787788317062c3ee46ef805e46ca1e2c6b50b8e240c39c86f30dde0f120fdc7b3186a312c458850b109207ec29343c5850e3d9459c91c707892246316892c90b70c4c63448038b8a200a2bcc5791fbd14a6207852890571c1c288881f197920662cd857685072594141480b87922a62401c57b12b62fec50244a98952055a07fc0ff0a091f862c78fe08fb714f464195670a751846316861082f30d740bc47ab8c422062022c22b00891e963d280908f1f52ec04847658e2e3e42168c24b05a115f6271857c8c4b1894643472391e6216a388c5bf1c1a440a1dec7db10060ef2370c7250d8702441c446c1a5f21d02350c5e9186119a6143876b1c8d18fe0c18bfe8c4f0c441898af08b47086c2d1461f83be24b230ec7070c39062e143897f07565374272818a8c3b1abc8a44611881605ba2d5c2190b45167eaf38a068b1f1d2c0fd458981d6309a2bcc04f0c21065e2df81970af1160e39f85ab0d4114ae3ad833f1d31051689c8144882b1c1439c41df83be14ac39286830c3610542c1861d1c01160e3928683082a18fa128c6ab04a114ae0f6814884a31c1476541df83be167c796837f03bd087609686e121b61c9a0efc1df0b3e1d2c10e8ca317ee299c09689811ed21c9c45887e510921d9210ec1df0e96167c10e8c350bf607ec360421d8e22077c3a5859f043a30a43618c210e4e1024458884903f614aa10ec2510e96160c38895450fda22ec10e45838b3e2adc52b8a370b1229242c685828b13167c52b83110e221c143598d8d1552142c2c48ab30482184c71293d70d7222bc96d8f490f65162630c811f151210142c48944864304b4a82954484a31c9434180bf03be490ca3e84150d56186c313859f0e0a09444878955064255ba07ec0fd057d06ce0d987e88b071c444a6942083bf1714aed846703bd0ebe1bf8f2c83bf1d2c2cf87050e4a077c5fa81250b5218644c0858307120ebc3f688bb0e4e19743c784730e4655d21d7c61f075e0854a10832f024e299a1d7ca571852308404f83ae8b072bb451b8127166a2c14576894b0d82160c5ad41df83be10bc2cf874b0b521c941c484f70b1e27e43d586690cd619742878f208b1f2cd45a18a3715aa163c7b841df8b3e1d2c2d489810b8a189c38287250af616443938389116213dc3f2861f0e720f8c32081df0c0e17f43f0880b13f2508410a866b191232bc81390e090172c144628a368fc32bb45fb8c4102a6335a3d5d0df1db609a48ab47998d660afa3b2c689065242fc65146c186220d8436083288d873c7461a46c1a4ea1eca190c7210bd624f4a2a83208d7b137c46e46978e9619762c785871ad10a9e14382a68953146c32e424f8952014c127465d8e423d6a31fc6bd04a1189e0a485a9082a0af4128461f970629248098b908c3b198c2bb8f268c23197417d80cd052517ee2c7858d1ab9170e37e861d0c3e3c922d4c7250d05167e39280908a4b16f42da444395b6435a1d7c0791c7d0a261448bb6840f2f241034391962e1d3c59a420d841a1c0218ecf130cf9083610685de850b0ffc0df426dabc211420aac26d02dd04de09b874f117902460aa8091063a0c5c75a8709050a) (q (ReplayFast.packedGroup 6 0x10841d88cd3068e1aec1cf8b2a85730f0c67e83ff08420f341d8838b1ac61acc6698311068e0cfc6b28b2b0d8a1fc43f287f9064e4cbc10782772a2e0ae4180826c88430e2c6b18fd50bf2576a1ffc3c319fa0e2c6b183c907fe2ec4aed8bfd1ad617e47ea4419878e19a21ffc33f1aca0d1c6b483f596560f5e17982412b82508219bc2f1066d0f0e3a78d68871718b419f867e86d70bcc19b434d843251ec3ea87e710ee513c3738e2a868f2cac1ae8c7e867f35a40b786790e9635aa19bc2150fad0b664a282d8866725b4876846508b23a6218cc4590ac2397216ccd37163e0bcc5d242d38b0a2682162ce91219e117486a4285aade47c430442658bc614448818e1d0cb63ffc3bb425d8d862cdc5838aef07ae0d7c4c142018e02080408e8b8c84b703d4964423586d6465a117c25b1d8908a612e89f884431064701421f80b2014c7ef420d8ac648420c5c3c9031619a20e1c2792892421ca6b40bda0be1bf405e41c18c1e476494b885e833b532cade868882ab055438587b083230f540bfc72913450556262848f118104ee5e48200825f4b0426040a7814e04bc09d825b067e152c735413b9d32152c734412f8eb609a4131901e81b307540eb8fd481a705b425d81671f1d029e0ce854b20463bb4737406ba46a0b6c982400b800e0e2c0698679026a001c1c5813901a6029c2e695e90e361c24397873900d6548c3128e6d20ce0cc4289851500b204bc213800b127212ac25a81c119aa3cd43b181eb119625345f140a7800e0e2c069871b0e1203641989321000e0e2c39780d301b20cc409a81392bd24b7c38d870902de029c11740d9826a04e419e831b2156001c1c580d30e121cbc09d80d903861ce425a8f4d19a904ee069813b0cc619ac3bf800707161cbc09a8139067a0c6c0ad84f7215657a438d85c902de25ac26a879319aa11249a380f5003627844b0895b030e17c40aa828504061a4c5ac8153160505563ec825b04c61a2c4ae413b800e0e2c39780d3026a04e427b95e90e3608bc0b74139800e0e2c397805a81af17f4a998524814f1c6c33194e708ed016e003838b01a619e402d833125be04d438d870901ae440c39e8c111422144c2e286fb00b21ce40aa8427096a12ac250848d1e321d8c3ca8bb5270208d449c878b129a05bc22280e503e6064423b83d3031a04ec2a3817f058e082c14c8139225201e47798e8b014e39f2105cfcf1d82057c823413b8b0a04ec11081e383c62b2c58d82f516b5078e1628ff71a5104ee0b6846502ce3e7a06bc0070716034c02d83310e361c2426a847712d619e40b792df01ae09f46bf941f0a4207d4a0085ff1321035e38d870902de4b7c00382290d9a13c44ee80d7273204ea06bc9dd0c0a11dc0fa40678d920fd202dc4f703c61bfc003838b01a61c6c384805b088a285202dc1e3026a019c18d815b0dfe001c1c580d30cf242ac38d8709043e016c06b956b041627848558007041a171c5da85da841b05bc033870908461adc0fa87390cc617e44c8420b94021dfc70140d7800e0c1426a816f00ce42ac3848cb529422a6420e87df0cc617a410586b7130a205410680d71d760992105c16f23b647ec470405b89aa001c1c5871b12d619e40b783190dfe1c243668283084651d4105805b05a61cdc35385e907a603343e442d39fbe4f4c15c405b89aa32d4a50841d0cc617a40fa805b01f2038a0f1c135067904e64f88abe826b001c1c5872f000e0e2c0698135066608fc33c81390e361c2421f92b1000e172409d82d30a02140caf681e305b2222479a42d983ca17fc20341e38e1217249ca80970476291c0f1878f199d0b4e384871b256204e421f85c9027613549cc413b8fea07d209ac007043e001c1c5872f000e0e2c0698333066e19e409a871b02de1c2449a813b11921c0428985332562001c4ee8449045f27840fa4155800e08ba09ac0070716034c19981350cf21c6c384843f09a24ac43c787a509aa038c0818154850b162c2c28b46847f19e40b7422f888a480a111c0e1268104d633c871b0e1210fc958816f026a171c3ac89e1086e07d209ac709087e1344958800712d6135490c81552802558428283c32941034e09a80070716034475a80d307a61cac33f95e110b9087e06380d103e108362c280d7110a2b2a0c6c18d1fcd06de34e862a831b23dc0b681631ce504d6019867e825f0cc43848223025e1cb4af68b94825f1c24af681c281fb553c71382b680db005c10f4045a6f603f4042403f83ea1cac16c4033800e0e2c38c889311fe00fc0368337017e0114a03812f026a0d1c38c89e10e32001c18292b104be1a3c0fa878f00660bf411d8ee681730b6c3c94045800e0e2c47f871913c201b47898007071600fc19b80bf0e32274447f896b25620ccc12f835903ea02e42e280450ec61b2c8a380330ba2517c283844504ee0e4442e83b1031a341c6828cff1a062eb467c418d85e20f6440787d305421d3cab18a888173001c1c588ff04be01b4958803f03ea3c4c19b80bf0e3225ac19988930e12134423a92190e0218e439c80b9060a133c11d95af1dce00ca05cc4751e260cdc05f8333000e15e40c68f6113ba215c11f406d807e001c1c588ff036e01b4321914280db1c64036820d017e170c3248737067a0c6c8558007060a274412f87190e1225ac05c8cd501c2) (ReplayFast.packedGroup 6 0x151471843c58206443c88984c901ca033c06680c701f64e0c75390ff00be0f1452a87ad21150fd603a911487b305b47de43c58766040c88780e5107a13e44618495222a0f0e03a910887473a9c01a805f21fe022c081910f09920ecc07280cd0922162427c8ebf052a0a6441e822921f62954004935b21160e8c88343b38206443c1d9911108ca0f1a1d9c3c30206033c1e2866301f60eca1e2c3c3019e0f141ec910923ea199c3a043d98206443c23083c781f63a9a1e2c103221e0f0c0678e830ab2442422484610036484c75343c38206443c130910b08a60efe0269108877701d488543b58eda43ea1d9cea7221e098423091f522110e7e515812715c10e2e3a78dda85e3225c6a64281a00e317a13fcc750fc6497c3fb8eff05023d5a0d4c42b07660e2c1788cf30352171c13f839f1e263c6490687e91bd20f14379888d1bde0e9c3078b7c876707b41c582f119e606a46cf839d1bde0e7c3f1925f123a37846ef8dd508e21434a35439f83da2ad40488c59118a32fa1cec97f0ed63f8a1c5c2f1079233ca178c38b1bde024462c81ed156a06a434086b30e0a3c4c6c691491b3e377c6dd847103060bc477f926325dd0e2e0488c5903521a04359870503da2ad47898d8d0c3a367c6ef8dbb11be060c17892ef0ff61ffc42587a910c6529c0d584931dfd0bc60488c59197e0ec49e7838a83670bcca108215036506a60d4867a835b213c20f41a997c206a40f68ab50e0a024462c8cbf0e723c4c2e28d9f11be027c5b881ad284106a61788ddf073a37542868cbf012231641888be103da2ad435586b11bde367c238809f104a33cc92a817d03510e7638281a103da2ad465f809118b20bc46ef8be11b3e027c92981831bc233ca178c09118b207b455a8be1197e0bc41cf94c121c60e721cfc2f1012231640f68be1197e375455a88c50fd6213c4788dbb0a221a6caa4839d9b3e05f4a2542f1812231640f68ab517c232fc6f7891d19e609e4178839d1baa0e7c0098d7b06be231423687e90fc622343f786910e921ae41d894e8873f24746798def17c209e41cf839d997e024462c831103da2ad4a60817d073a1fec3f388c485e31c14178439f9b7632fc0488c59071753fc6ea42f197c207b455a8d9f013e32fc0488c590622178c78b881f127a37541af9253275e05f446a8dba815309dc05485a480b73f5490583dd296618242e487192416016c17883638ade15c428d92cc869f0d3c527812918290d3e7d4812714f90d1e322842285ef29a40968ca4814f029c3ec42f182421ebc38e802d0a324b342b942bb8d36178c35a85c70de21bb42da89490e8a076c174879f015a3f5c82c42b98a6e3b42153c1530e5e080c6ab82a68407265c7fd844d2b1200b40ad8202854f1cbc83742678a5a10a2127c80904ce13ca115c01927a10316abe822b171e03145c2422b96da2e3c5ef421d8e960042034c069000e0874a678adc843b0dd41af8af482e71d3c601406980d2047e3a7801080d311e458b40118022205c0b9801100d202446104069843a01a40088d851296047c3f688bb0cba1eca08fc01100d2361408f861f041e049c197421d80d2004410e8d84823f01a40088d85023e08766ae85fb0439047e08f879d1af1089e13c814fa28a4bc208fc62d02dd020e359861b078e0a1c05f82a70106093a034c35f191100460b78679002230840038d07166a01a466e83170e3205bc38189c31afa047c3c2945b2416083c11582270c7a048c2bd8bbb0e020bc42838f831912472c6ae852710921f0208fcd7d0022308459a800b19122744120814f0b2a1c643a2874100d233740088c21062e05bc15c822b215a4c4c73c857100ea047a15cc0071a0e2cd43c787a502de270c5dd830505e22fec78985c91a9e2a2404f8f5313ba20520a7c01118421794005414b8e321c0c038c6b323f25152008c71900d2337415c8d0707921d0c35c85af166a0d641258c89062205bc38189c1137a19e46be801117761acc20c82f706c618bc17188c505760fdc544401184821c541889421042a56fc3f487e30c2a185c3e187ef27ee09c41a9834f05da01c40a7814b077e4e5c00842b9966a0ae45dd8323068d0ae60348cdd02de0ae46ae8c8906b60c4438c86791afa2cd41b195451cae2a221b1c715048205bc3f487e311061fbc1a783b10e86106435c89191b010ae61ea82b885ef106442e42b98646165ca594069991205bc33c8d7d166a0bdc61087190e2a09041ae831302de27044de82b90fd21f8c441925f0fde1b141a9806907620eec0a987430e8a01ac35c85d10bd617cc32c94c9123235cc3728d810b4209b4a9384cd01ca1d7215cc35f29c60ae46ae4347991230840b79421042a0bc43f486790f86472c6be42f7871e001c59a8d0705ee32241b183b3068e2eec17883d9101e20443fc87f31c3e1f343ab8d811afa0af40354347800e341c59a816f139216f433c83b485ef270c17b833f8b92182a17bc0071a0e2cd438c816f00d6395c644800b112611e45dd830502a60bc482442b9a74e4bc45dd8127100a2a22035c2b9182e002c0b782b9182e02440038cfd16560cfc6b28d6905ee31fc4e88363048243fc18286b304563d143c2865119a601ac1d98442857331fc6b482b917620d1c19f83f51ac90ae615c8bfd1ad50ae66b4833f1aca0ae46b3861307fe))))) (q (q (q (ReplayFast.packedGroup 6 0xec00481a31f4e1dc418382c107d221c2004d347220e02b4753805f092a03ac045803b118220fc41e8831060e0b0416b82dd10e2002487d91150396071c8898c332066422ca92910c812b441c04a8097013251a484590fb09720e4c4c440c7814a3a9c7aa90ff0196206c0528ea721fe3d540658495080a13bc0638099097226b2065c4950eea20cc420889f100e1eec14a8299216e445487d81fd0eda0b8c146910d0d0e4662063d0ff1d4e017c24a80410116208c96b8797045209a40638fbd00aa032c072910b273e017c70c903302e2039c4ff91150f5e04841f2851907fa3cbc2ae8413066a18b445e40e7839a0544889855900d503967de83e7098e11041dc843b08261c4c29185450c1a04fc846916d035e40cc440908b038a27fc32b40cb9f7a017c0168107021e0444819908b038a27fc88a87af22160f9c26384410876104c38987510c62195a063ce1902da057c8889033018e442c1da855f02b600b408d92270899031e0e99353087502b626584c9222a26e488940a580760212040c08b0516020414a911501420b54962403b8286444c01d80cf0196033440a81011eaa43fc0638fbd015a1e6c0528295053207a487d908b0392082414581a502160fba052c0ad0eea032c06680cf102a3d5407d8ea7006a0474081910f01ca0edc62e80a5221244342468a96815b031c7de80cb019a033c40a8f5501f63a9c0a1911300760ecc411815f02da40cc888811902b60ed42a2910b2a4e02b2063c0cb019a033c40a8f5501f63a9c01a811d0286444c01d86f90dfe0ecc081910f018e38640898341211607240e780e703fe0cd43bc83e5046e08c43168645052a442424a83b7103a104a073c0cb019a033c40a8f55011603ec7538035020243fc081910f0286444c26483b301ca08a485b879701ce0a743b482c905861dcc88a90fb18ba02940c4910c839f040487f80cb019a033c40a8f5501f63a9c1d98103221e015402b8229216e44243cb829d26220eda08ec14300761bfc081910f0b360c5c08e908b0b6a1cdc2e080f51eaa06947de80fb020243fc0e7805500ae08a485b82bf22120a7424a8ac6839f00ec2cd8317023a422c07a8f55034a3ef40a188d503461bf437c8e191e1104761ff836d00760c5c0d1811d019606641d290fb011e0e8488382cd0286444c0e782eb05320f1c081910f0286444c264803b0dfa1be437f83b301ca3864037805f006a58fc45392290452443424a820122110ed608c855f02b50e8e0e481cd211646948194317820203ec07a8f550286444c18b80c3078a0e8c88580ad815a443218bc0e50206443c1d981432226132407a8f5501f63a9c08090ff07760c5c884803b0bae15141da90330232056a1ddc03510d2219c43592d70ee6210c3cb80a105e613fa1dac1432226033c2a2854d1c62442a18bc4952a223e9a0a1c0cb01f63a9c0a1803b0dfa1be470c88f50bfa05c20f4c03b0dfa1be437f80cd1c320a5414c81e8828703ec0a191090206443c753831722160ed42ad911106120ffa1dacea7062e00ec37c86ff26d90c5e2ac856902e1050e081910f0286132c26383bb222907a66fd90fa82870ed41fa91110ab640cc026803b01960334753815f1f7a044c02b8537027e050c0f4831707a50fd62bd80fb1d4e0f0e0b8816d273e3ef21dac0cf019a031c88380f51eaa03ec4b990ff058e0ed488883c307d3071c0e5908b0f5a40ca1e1cea7006a022c01d83b301ca1e0411481ff00b219140b68237066a3ef21dad107018e033c066897321fe0b1c07a8f5501f63a9c01a805f0116151401d83b301ca15642ad910b2066072c3c3878102be20a41148fbd2a4e07fc0898b8d221900ee07d8ea7007644440b8816d1f7a032c948403b8bfa00ea176d0ff216e00e4988880681e7191433f403b8206443c88984c9076600ec88580f51eaa03ec0808ea721fe00d4056910d09220e8c2c482ed1d7d02b607d8ea7006a040487f80f30206443c26483b301ca02b427c8ebf107e08a43b9889f052a0a641da40ad820243fc04580650206443c26480e5019e032c24684950312442487d83f30586121434383c325964c8c98a8a09039202b21e1c3f32376193485b4189891a125459783f3221103ce88a80f306d9045e2cd8a9681e7022c0328103221e13241d980e501960b24461883d10e229540e680ada11640cc08b815680733a9c1148039216d00ee081910f2226132420c803b221a0fe41e18f5501e603dc75390ff05920b0c1fb911521f6210459792d7015a128c3b69109045206221e1d113083200ec8868103221e13241e1877b108a0fdc1b643c3a22610641e3803b221a040c88784c906da0fe41d982c905860fdc88a90fb10822cbc96b848d0f2e0bb444f403b8206443c26483f5108220fc96b881b10621dcc01d836d820243fa01dc103221e0b1c16482c3220e445487d803b1eaa0f0c3d88fa70b3616740d18905211500ee0798ea7222a0ecc081910f00ea442401d848f03120fa43da841304d20db21fac3b30206443c07284f90922123c7aa910901ee43fc16483f488330f141ffc0f51ea90fde1d98103221e039427c848d0aee0ecc081910f1c32230c88a866313c624f4aa643c58206443c88984c907660394067808b078a40cc03081cd10e21e1c41e886f09f2123424a8491221244342bb859b0bae) (ReplayFast.packedGroup 6 0x26604087051d96501c32181de812b020404a809b0d561c14765837718b6022c61a80990afe37846204099811a022c0fd409598b61a1c04680810e0a0684781808b186a0234625850b1bc251ac620885f0afe0262046cc5b123a02042de95db1706028c04d8bff04f2023452b8bff0b7a028c04d80950102077c1078c290e0a022c61a8b83013e0a8c3ea87d10c7a26042f1880d0fee221c4898bf71882315c18a850927e9028e04086ab0e0a363204ac5c101021ac420a408b9006022c04a8c4b17ee26044a5881f0bc6310461083770e4e22dc45788830fde214c05183b124d61d94187843919b61c7c62b40a38e8e107435c8c570ea62bb204acc5b0116023452b894b188214342e287071122314404a885f013322cc1bb87b2812b30a42cd89af01363c0c8ec946b0c7d02360f68c5a81171e74040c89118a1013e0278111036a04f203dc241000501d6355897b0302568c3db95730ac6273a01ad5a100690196579918706d20de45f44061a12e2bb2022d2df0089012e1b48002808f011c5418047179a011c62d804706f615b4458804b0f65017e2e3861e8097011c33e8149057a18d2023c305051208cc062837b226500f63de803b8bc6252417487448073189c1944037828204fc02a8784806b15dc2b7402589d6038a001c0a51d4e031c0018607221d00260a0813d022a14ea001c00300124dec753400980120094001803b0c06171c88882fb07b1002601280092216131c00184ef0076386402381f1006e00d47538261017600f401d8025008e07c401a80bb01860f5470c8003006e002488582950e724b0415990ff04524cb401c404780064dec004910b03a640cc0eb91130a9a009400184ef1d4e09840b8815f1f7a0bf497586cd028216440354035804a002488584c7000613bc70c81e7006e3a9c13080ef006a00f6975842f1dde3ef4246801700a6057c27c9109206621041f3804a806b38640018025006e3a9c07783d50012442c263806525821ce485b82ad056600d201bc047241a4a9a01ad0ff0452554c87d4025800606e47de80251d4e05b488880ef0362422c0de80092216131c032803b1c3217f48898739039200d48848053267212d418680b5007243fc15692d713de43ea01ac0030362422c0dc8fbd004a3a9c0b691110bfa444c0e4815f2066074c01b800909de0984085808d221600d401e910d0b3a055201ec003037a386439c80251d4e03bc0dc8fbd0362422c08581a30012442c2638065094e3ae409790fb04523edc9a39106806b0f9c07784c700f61e0475f8f9b0ede0b0424790c3108a205488684ff09ca1afc88a4025a6f6000a004c00326f6000c2778e191d4e00240128fbd05fa4bac35a8035094a1ce201ad2eb05fa171c9414025804a3a9a004c0031c3200247de802582be05b4819911103a649c2004c9d905f9000e70c800922120094819800301a2037c02f8ea702e2057c7de80570a6e00d41f88e3111da48bc22585570c320b2c89c82b8806b0024884802500be40cc00181d12116075488381d7222600d406880ad01be3d5407584ef221609842a6803d221a0fcc03593b70d0e1e2487d869f1df9017e00483be807b12443dc4003804a0024884803b000605c40438ea6800700248848035004a40cc0308f5501d600ec70c804d1d4e057c7de8057268e441c01e81f11212068c0dd85fd21161ce4889810d0992000c7db910d21f60fcc34c82d7055225f4147403d9c3200248848035004a40cc0268ea702be3ef429b80570c0607b439c813f1ec6191c158827c804b074c0ae81d30076055c94880171f7a00942af911102da481475340259eaa074c9488fbd007a1eb484581a5006a055c01280ad002e151407584ef0076442c032805f221a572c902826080bf074c9488fbd007a1eb484581a502ae041c0168017005600ec02f9107038e3edc87d82d712fa020202fc1d302ae009416d88570e4203c201ac009221200ec0438ea7018e00ec0049109010e13bc02f903303a600d49388260806b028c0d18f550076002488480871d4e00d487f8075216e08a49c493112c3501d604580a30012442403a910d01320fcc02c86450862109c06d8fd3015d01d605181a31eaa00ec0049109010e3a9c01a90ff01d61244262927d012a1dd436e8823222a191403a867f2216192c99e408b80be4e7c819405f8146068c01d80092212021c753815f1f7a06bc84581c50a6e3d540658ea700be43fc0458075115a445485b82292aad032e7538f5509de442c13080cb093619fc1f9864b08f64432065d0ff1eaa191432090b704520afc2b540a38076002488480871d4e43fc7aa84ef01461b7488a80752216098406580e52066057c7de85cf0f42123432282ec81cb00ec0e981f1000e03947de834f0b220572072c10f0571032e01d80871d4e031e1e19110814700ec0049109010e3a9c051911102e205b40e98fbd03e2043c02b80070279028e01d80092212021c75380a300f20042051c03b0bfa444c26480092212021c753805f21fe3d54075808b09de028c1308075222a0b241d185ef03c213f414a90b7091a090a051c03501d6063cb0d409581d613ec05140098076002423080851d4d00267aa8495080a13bc05280c700124d1c04a4009815a3a9c24a8009052a0edc3bd8845118100269a39107015a3a9c02f80eb0116)) (q (ReplayFast.packedGroup 6 0x2dcc38984390c264d7c32a830f11022124a11926d15da048c19d412f80fa0e0c490807d01de0cfc005411d80fa2c8c08ac74d16ed04462e48bfa80fb07b4088803b00fa04540918a370646050458285970b8a2d9408e82d1162504761af94ec80fb01f45a7894b023901f651b809115da049c5bb8f6d0e9a1634591811d1bc201f4589889516c9047651b809116b62ddc58281530b0e0b7c5764115960a28dc062811116b60d7c18888c5024e1f8c3f587ef0f52213c93588f107622d3c39e91270dfe2d940d3817d03060ea45894111800e2bb201bc115023a01ac0888add131e2bd48a1812f164e05bc01b86790d562cb459895390e1e2cca097d40702dd047608a898f12020cfa08aca27131e00dc5968069022a236459481290722263c905857b0e32001c2d78add112a2c2208ac16f144e263c1c8800715ba2bd433c88c516621f8c4c78037165a214c3f7871506220d647af806b0a1a054c93593d706a60ec43278fd50ba21552088c0070721043630d867e8217389c17283e281f7228474940758d921c7c714807481e31d2c02f40e784464caa06bc2f3042a277ca2740c7843218dc47c832a8097090402540b7881608647198178807b449c2cb8f46807700ec505803d1e2e031c05b807d0bc600ec4878148816f00f401b8091016e20dc03e80370076282c11a803d1e2e035c04883871c16500205bc0b70b7a039c378920c816f03c401e80d7006e024401d8a0b0daa135403e93e70b7a03ec0ca80e3020208d405b40fb8a2e00f401b809100fa039c2f1803b083a0ec47a6857b14161ae44878f1301f620dc4cd88a51136042c10d8c3e82170c4c0fc87e30fee518c6df839b1bb103ee5378a791576296455c8ab114960bd410d81c281e300dc048807d0719039e073843d007600f438f882b006e2082073c03b09aa178c48788ef083a1c7c01e807d03b6101c0a4919f1056207c78b80d7006e02442d88235106e3ddc70540d7806e024401d8a0b007a3c5c0a080c78e0e1444a00403d9ef600ea01bc03b1e9a16f403e85e31416243c4b793e709aa1b5406c80e302021c7c01e841d0e76205407d8f170c161c0c23b80371f0a34e406387030af61b5433c945b0cca50040b7851d01ae099c211941f003248341148593051a093a06bc76702ea461a063c00b0705028e4f28aa6809f1c64380403ba7ce178c2de80a3009e07ac0d795490b6e1bdc01d80f10079013e2de85e30146565403e804f120e24a437b80d6809f16f42f1804f0dee16ccaa480c70c1226ec1e787471bee391a063c5bd0bc6013c37b85b30e42553437a80a3006e0244aca92b100fa15ec3038235070e050415c80c70ece19ec073806b1916308c3198a8a809f028c01b80910b7a178caca807d12d600ec4a489dd02820ae4415804f0dad00de2de85e32b2a01f49f3871912de182c06c8407028204d401b41078e9a2662077c0910709028e051867e81d7024402340a380fa178c2de80a30202576c9d989b2814701f42f185bd014616dc2d981d10dee1d14203803b1292467c0c981bf1aa5028e2f180a300fa1d1c4a486f72a92467ca8b80ef01d603ec7898ef9090903ae03e85e30146252437b9549270a02441c392db234603ac303800c81d7178c051874700fa252437b9549233e545c07780eb28a623f2077c0e113ba064c6b840eb8bc6028c9c285bd126d028e38285bd09ca028c34a40b7906e0a247e840a38b7a576c27293e7019a1b1c01d86f72a92468c2f1907f0da20b9c1748df71e2612140168e4700fa052404887052a663d6411a83870c860214144822911a62c1a03ed3e70bc616f448e80a303da079c4df808d03de1b1c03e80e31faa1d143a386d10dee552421a9533005a121405b860903da1664009867a816f028c2f181ed0b7a24740f3807d27ce26fc3a381ef01c61b443a286f72a9254cc01684850dda1272051c5ed01be033c07080eb0bc624742de81ed08fa01f405b84d909ca1384a3980f10c121d1c04886f701ae0f741ef802b002e50c49098eaf0c3e028a075c5e3123a16f4aed80eb03da03bc08585b3020e037c24084e528e606643a380910056005c3be83df287e385415b41078b7a178c0f693e70216041c89a86ed137e1d12085c91d0b7a0aec90641078b7a178c48e80eb01de16cc242802d2a6503be37b851f13aa1d12075c5e30b7a55242db86c10de214748ef84e5226a1212073d07b03bd0396273928a81b7169c90540d193ce0022065c38313a2000a063c5110b6a23f4a199216809f253c28888fd009e3a1a062cf5f12a5030e9c2819f00b502ee38c85ff120d02d605a889d023600b43d7856e816b15c4aa086631c0902be732854d1c9502b62028496814b060c13f40a38452097204ccb7915b22afc10d8afe812b0244045408d83de079c1e584d501c5022e1d78bf9075e2bbc1af8b06810304a40938bec80f7336457a405f98b6020404a809900be16a403ac7050d920f2c487871f00e9017e04080990c361aac04a8bff011a312c38287252bb63b2c02f8a5717ee08948e9818306ee022c1d88a9918ae3b7c03d408b812a2ffc18a8099011630d40468c4b0a1622d41cc85d10ff6243c3f986c518ad01ee5fb838900f502661bb809b012a2ffc0468c4b0102022c61a809914ae060c051885f28fe3c4c61440a3811630d4459858d0f65) (q (ReplayFast.packedGroup 6 0x1ac00481ed24160e0403c805500e6090427b812300d6482c38183dd0176096479f82551c0e095c7138191074e00ac01781f3019a0374070819902b6063473b872b2a5e315498681811de639f40c4820b1d3e3a2c2198109011e0a5c02192f704f50606091806b02c6394c7cc83191cce39a414b8e7b072606145cc40bb9d66058c6ab8e6a80e72fbc0938a6080ab02ec004920b070201545f7824100d601e4039920b00d601e4004838117de09040f683590e0605042e2818116fe385c61d8c4105e609cc3df887f299626bc04d4181a4160e040a085c52bb619fa02ac06b00f200240f6920b07020d6402a8a6104820c449e48219042a2a8452286b3008a05ec2e9814082f7398c2c585d31529015602a80bb83de021202ac06b00f200240f6920b070201540a08e630b163264120807393a2394202ac06b00f20024905835900aa01cc0d08b8a80e717149058359069632b405d832f0fd221e49fc80728177171410c8073abb632a202ad20b0b8a01ac03c800906b2090418888c527921fa410c888300aa0d2caed8dcd2996373a02ac31100d601e412093c9042a171405d8bd5261a06743558bd2801301ac0f6920b07020d64655807902f617143aa806b24160e0461e81ed154632ac02a8d93016e372c1ac807902f6049c38183fb001214f42a18e6329460c6432091fd1cc100269058381187a07b46558d93016e372c188807906b2002402b813d2bb6364c61e8aa32b5e2f447578215013e38e2004c07913ea30f4004853b003224540d18dd280ab482c1ac838103da32ac035807902f630f455188c50fd221e42e58181035a002402a8072835b172c1c08c3d1546049c1ac84050836372c7c6881317a106062e5920b070230f4ac284050836204c6e590f917a105ee61e8aa3118a1fac3b0812700d636a42c5817a818f060437480c6834f0c4406b41a381ae2f4205dc2190175068610a832f0fd21f0c138827504820bcc657416d82da38ea0cfcfc500023f045758fbe811351a4044410f821e231c89c419582a610e42c2820320de42347fa400384820d74001419388ae0924231845d22310646226844f005e20d20c7c2f30181060620794ad0a51042e120835d0216000a0bfc219059e1b9c9e4416990ae27ca094d46f0135046e3d988b10fca0cbc3a58142817708545e740918bd21a92005c11b012205a41c0800b017619fc75a81808237046c0b4817f06620244397800b025217942b840c9a5c6032418f418182d205fc198863d0966002a08dc16902fe0cc4048871907021c24449892302364f3c96d802b005a1c04a0084af0c7a06da0bfc16902fe252c005417f81221c640b481810dfe0c6c491924b0015034e3ec805d01a605fc0b183028313413c0af8ece80bb0174192826904c63eb20c0c09102d21cbc0c0899f0bca4b6c19e939f09a21ebc2b84181801605a20bfc0d31f3105a604888d9241600ec38c870902d2060402a833502fe06247848a770c7a180c49c82ab27d106260bf8eb50f1e060404891430c8619fc26a87bc82ff0244003817f24150606048800724161c643c289a282d3024400387192416516c4d140b985ba02e20a6c03700220bcca4d41398f2205da099c50f0ce104a638486230122134c331820d270904562f2894121fa15c462784a88027106c00989cd00aa0452068c1690b96561400580d0817716542f292db0176016a08ac0090a8504160968219065e09140d687ea81db0e7c094812b143d02d6471840b081a2a340938c2481431f64295845d1d5208bc74a4073939a19fa027c7230cee1adc7f492a31c5e290a01fd561176900ce2cb803f009e00cc8a3404f8dee143c0058730806700ec2e28597007e28bc4688a290e0e1cf46418133006611c451a862900e619cc0274073807e165c2e285dd0016482a019c03b0b8a165c142803f1442001c5128365006e00cc2ee800b145a16148c640338e7a04cc2cb85c5190628840038a2506ca2344383867313922a043808305136e1c6c38e803322a900fe50f803b145e23344678a29006e165c2e2806109ea00fc2ee87db146228b437b85130a2a161439884f70cfe0d64039933b287202843b18f01200255b40af907c81431bec37b85970b8a1f2c9cc80e10d7a50a2039c5850816165c2e2854323623bac09182fd211a22a41f5807700e63e347bc906921d246bc050814d042611bc99b403f80c200ec5178a29006e165c2e28707016a14ec2a1944d0dee1bec37f92b100120bf45168731003208b44f380550b0a19e450e86ab007e133c14881051d7502d646885970b8a101438c894b148e28b42e886790b0a143451992d11e82153a030c07d1646045403e8b0501da2bb40308311016a0e0c5ad88d9275e2d3a076c181160a01f45918365016a2d6c0a987191126047401d8b65123e246c24685c70eb22b5418281390e6241242fe860709ee03b4177905b20ae13242ea84fc83032d0c582807d16460d9405a8b5b02a61c64449811d0272004439888d903222d3c3c28409068e414205ac7190e064f3c96d85950bca02d402d417d86ba0f5a0bac36f066d03f670380fc82e325dc44d414380be317a09fc58b049904d648e82d0825f04b4285818310e6500c83c411d80762d94097892103ca07ac01b811d067e23649058b5b169e15ec2fe850d270a3dd435c845116de) (ReplayFast.packedGroup 6 0x54c0ca8ad11e7500ce905838103da511401c87030b7e1ddc288912b226a065c0a340218002482c0f68a2102a61514028908d00720e042e28021145e1c4401e8511225642ec0199579205e12b4409861d0af900ce20d8032804300e42e280510246482c0f68381143e234451080010a1a00842e88c1880a3482c0f68381143e288418880010e2e00e41ac9103145e14342e2873d18221bfc28a840507ba079c986819b0c820ea45188a23181e13b451a86af095901165088fa08073482c1c081ed01da05040008545008a00e456c81531aae3e8201cc00124160e042a281ed008a014471688510fda03b41ac93af00720c3c38c923d28aa286c12581dd03de0bc202bc0010a8a355a028ca2b04722be416f8ae0808b0004021c585006d01063898717160100c61198fa11f72054c04c40018002031402180310082501c5aa4041a41600040628041168e010c018804506e62d641c08ae315f60c4438185670c1e2c344d58b5312062b2c10d88e6806300040628041168e00c4022c58b00d500c602185c724160314000803116aa0e04020814115c62d1c095881304662b2c10d8fb8806300c4021c00124160e040628ae300822d1c57d835916760c44035812b0812162ca02404183da482c02080432b52106c35886fb01a1010e0628001241601041c08ae315f628b42e28b3b2bb62b2c1328135013e2d4c4728b0c808319fc00080c512160232018c5c70d624c32017c01105e62dea000c0c500d601e401780410062000433c81ed24160e041ac80430466086427b8e4f024e01cc55281a71489010e021881303da00bc0208703008644d4035920b07020d64022860f2b7201cc1674045995a02dc6ca40438b8a482c000871b0e6e01140208031005e01ac0f6835900862a54095817a808701ac0938e63059e05fc2c5860f047a019c6d54041806200bc000806b0cf207b49058359154232a46e78079024e231418887e901ae20e45e780410e6e17140228da70b16398a020c6791b9e01ac38184f7226a398c6e6858b1026369c6c89103182213d40568dc2806300bc000806b0cf207b4905838106b251140a080310a7250e403c80411952373c18880d710262f3a020d20b06b2000438d8679005e048c0188405070201ac0f681410a725114a1c8057027a01e40898ef12af24ac48468703043246247c68e690f82204c89c922707ba0f841388b8b0cbe0d240504031a41607b400086792af24ac41c0944500d6010403c80308083482c1c081ed028244ac0008123005e19e41ac82191542370c2e294ed026a33a2018ce9f1d2e115422f8e99274a3a72017d20b00020e044a8808c805b0f84069401780ba096412a825701fa47bc00c8ebc8013096479f83ec800307b490583810e06002438e8001024600bc00b92df01e64294201834f005609040c3819327da19d493d80710ddd00ae0408a5f0256293200bc71d241600ac020801707b603dc17f82b30cfe00b405f885c805b2cf49864017805a00ac02080f5259a005c01880b3055a456a016c02b26f600bc016404180564dec01781230082034c7778017259900ae90583e100561e6433f402b805e048c01584f701a500b609180d280574b34381920b07021c74017806300861eb404b802b002e00b408c9441021a2862021c12300a24b340158017005a146c021828b0522484c51d834f01c21f6422587010a56186c22e845511c6384445c4063805e1c74905838100c61eb40478051259a048c38e801724261f64021816d1475010e28d802d002e010c85240518dfe0464af380511fe1023e1d688010755018e091871d24160e040318a3b1d76058c1ab40638a1e42942ba89570ae500be091920b0702096479f82551c0e095c7138019005600bc06680dd01c2484c018815701fa23ec1278a3a800327440004031816247bc0594001801207b4000920b07c200c2020c3e1241500c690583810e3a04cc27b805d0b721c7438191f906c50006004871d03da482c1c0803101760002018d4450282112ca07850f053500060f6800900621c7400085650082482c04780630e064b34015802d02321c0433f863d122e01741ed8f96811f4b341c0802d1d5e112c9a5805c80c7005c00d8051a566055a020d20b07020f8496680f500ba005c70a8eaf0166003e2e395da800300240f68031011e018c90583810e060f741f0818d00ba032416382631cc6392c1a481cb00020144777825b0b8e4b02000d1211cbe396c00080e90082124c007927b27da12e4730845f18f5003e14a9229114e130c7308103001d00c638e920b07021c0c8fa83f101aa037c27380310212055c2b9850f115a0f8402e41098a3615cc08c89751c2100c611580570061023e004871d03da482c1c08703011e04941f88109021e565a084d20b009a0422092d20b009a1c741c08133021339447e381671f1e0f84966805d0c8a3842047c0090e3a07b49058381011e0424092813382660502092c71d24160e043818e511f8e059c7c783e106c64b3402e91f90c863852084c12526f64ac496f92dd1f7600040cf829d1f59023e04780bb810a484c06793e2811f448404793ed0896503c06f80bb02824a44aa540bb9f7e39447e38fc51f863f240b38f8f02aa1eb42ce8fa4811f00b4a228e511f8e059c9668f8e80ab11347fd8ea28087340431d837e8013)))) (q (q (ReplayFast.packedGroup 6 0x1034019862d001600ac0008719018a224c43284231256054c5a9404f80e600cc31687190016013c6168c09005610340008bf1018a224c4328c3908462562027c62d00e6002c0278219011e00ac0398219000215ec4c6408f95e6505a045c597000100ce46c80330e5e0002044c21900c101ce039801081030d8465b4045879201141ce407b80ce01de3a78d3280e7019c4d340718096311a033c74f19fe00043978c81006e05bc33c8d6f13a2012a032c74f1a59018e5348a39149605f455d405d973631ac0be8b14804b216c01240579b8a329c5a980031871015638c847e80a72d9c65c835d18990146616804f809e1d2c6dc404f993635543818db106ba0c4410c88e9016e36d43298d88808b0f240c582871c8e537405583ab03ba1142021d2ed13b6502a020cc2b14b2027c5c2403f807651d201ec00b005500e67e8904902be3b0a015c03906be0254015835912a62b8c90581530e2e15ec2cb803715c2142401e8ae90cf22b9c01f88550aa21744020884d10f2262cad3809a808300e41af802b012a0d64905859715c200dc01e8ae90cf22b9c4a985e0807f00e41af802b06b2025401e8ae90cf22b9c905859715c200dc2bd895315c621d442490b1131623c456f809b06e6287a01ec35900720d7c04a895300562b8c905859715c2142401b857b0e2e054c21c855310aa2164424888311e2521c50f8adf06e6026c2088060807300ac01c807b01160d64905859715f2254c3948b0115f619e42848aff29e6122c5818827013100e60458043007e00f4045864b007200ac1ac807b12a6482c2bd8af10c4e2be457d839b008210e44788509041e2134423882d10a653e42a986130c1a05945818aff124e11a2021c35911b100fe01c8af306b2022c90587290b5d00f6015806503da288201ccad9005713dc03281ed06d201ec01c836906ea022c1ac920b00f216542cb85fd1aae2fbc01580af1cba04849c2403981160d6490585970281008600a8020806b0a1c3578721068619a424183d10e7e076401a80bc8067002c1c1402f8002002ca59402d8d8616ba013d31f057d008601395e100410096193814280431cdc11b84168037238c51d821701d9005e0eb80248003482c1c080170b8a07b4000803d01b6006c3c583450a7900060f6920b002e17140008545005e00841c08703005a182446a95810e720f741f080330fb61bdc37d86ff0a26136c1d483eb0cfe141407084df009d00ce2e287550a8a284433c95890a0a038412b8032805b482c00b85c50eaa00042a28a1100420f84986802d0cf246844e880338b72029a016d20b07ba0224011c08d0cfd006e00b85c5005e00fa00bc1ed000215146ab802f0002482c1c080170cf2108c00d834f005602d42c28bf28037482c1c080170cf205040b780210066000200bd20b070200bc01080010a8a005c15a877f089e06447fd844d2b12033c00d80b302821514011802d212600aa00bd20b070205040108001002e100c018803389ee00b2018cc1d1ab253fc642402d80f216147314017802e1c0c8fe85b924160e040a0801725ba07bc0178021005a0abc12b4017a4160e040a0802f00420004018937b006607d41a783e104b6005c2174033a6f651f4711825501ee0d1c0534031a4160e040a0802f006251f412a920b009a00bc0108347005900c690583810282008401984f7006100ce90583810282008400092df1c0e07d401c89c507c231f42c08032807300ac201824102a640f481b90351e560c2481d403193a200b2017c4f71e26482c1c08031000215146ab83e10042219401c8043005e0b4c5f5402f82a6424c017902280872de48498d4916f500c638185c7241a07b47898039241600042a28d5700420e04021804501c2033c280808507c2029caa792a3003208ac0588ee700a200c45bc405193ae0ccc0938a3e808b036c2ff80430072482c00085450b8e355c0108bb507ba0f840f784f7014e23cc486404383da171c00085450efe010c30484e700fe07bc71888a28087482c0008545056a07b401c8d5700420e049d29445233600b201cd20b07023c4c1194033869e0c7c7314031a12605ba010c001008600e40f6920b000215141c083590e060084018804502464234a228f190066014429891350912014c3198afd29da04d4578405395b204a4a334051a41600e40188f1903da0e042e295db0fb5011602b8039006200840f68001008a054c7d08f1900a2069479d8783182101460a9901b03a237fc39e4045a416000401c802107022b64093804515fe00c478c8af71f4205448818afd052a0d641ea803708163fbc0268e6307ba0f8403b94ed031a3f6416383bd05f101162a280528063008401c920b000215141c080511aae011456c81270062014e33c8b01006e015480c4045a41600042a281ed007200840288d570702054c0228fa1024e0f84827805d1e7610bc77780532b09017604f829d15be40bc3ce8232808b054c2a28abd024e0112028c021241600041c0805102a6017416f8abc80bb482c1c080010a8a42340f6822b113201440a9902f07c24bac79d829d209d0146905838115b2048c0f68359000200e40108545211a08aca22889900a2026419787e910f22afc57f92eb1e9e027c57b93f91cea2c0a028c1230a8a19e44e68037089a04c40288af7157e24fc58040518a8a) (q (ReplayFast.packedGroup 6 0x3e03980690096003c6ee8cb9001631340298bdb012a0c442d1905d29a206a43f487e31bc61c7c43c87f70d9243e43a1840b07620f246cc8cf1048e1eaa029c0690096003c6ee80531972002c6268f191b3202dc5b3405380d2012c0078ddd1556002c6268db900a62d9c082840d00e5003e025800b00d2313465c831100ce003c5ed805316ce004403c80d6801f019c0258069001e36640398aab16ce01ac09f8db880d71acc2e940698e96019e02580191bc900de23080108063163c41b4011801600dc03380111a5e00dc03380ad000203140184067847e02b201bc0ad016a00042ca806b0b2e002c03480110c9601ec38187190076224c765807100ce0d3c0a08037138a2fac63e8a5d025e318c98685f528a902d601b80ad00221d3c00580690c9631b412080ca8167192c08540af81b23b8203dc011001601ec057817280f702b408f80af02de1aac68286b119f21cdcaed8b9d00221c9401f803b00f611c401b8305029a085432190d0816300f472c40318b2e00c403540af809e02b610e88170022001c61181ed151602b45de816f1e26322c6a8809f036600da056c1ed138e02b466f803b008a02ae04c8055015502b60f68a8b000e308c034816f0076576c6ba85c529da04b46af40a78e5e0484499405b9122016c05482510159016e00580190e4a0df4053801900761bac49d874b0e9a31dc60d805b1a6102b600c8a82815300640a44081870a000a038c20704a5005e1e49469007607b40f7805528aa1d0c3c68016809f000438c804f010201c4000867f015219044b140a9a70a01c447587191faa0f7400084f70152283c274907f04ae002c015860726a21d9c01b82290b72258a054d38520fe01c401280cf0dad01c606c83cb01024e147ea86d326a207bc03840818bfa0002038c00b01c657ac4e94025804a1b24726808c804b19fc0f381ef04da1aac38287390bf24e1434140198e4a24b401295db0bf20064487868280bf002c7874019804a24b47fe800f0d6607bc02f8de125b64f3c9a8801880bf24b401295db00161c941c48ffd0b8a05041d786030d2e1f82012c92d1e26017c4a58697125a01c40ef820f08ce009202fc92d007601c40ef820f015a1c1404080e503da137402f8535022902060388005137e020202fc00b1302017a040c92d00e2077c10780ad0e0a00ec00593cf0152186404040a98e1a07b402f408180163abc09d80a923d101c605686e10b5d017e34b874b00be216c05880af01020d840388ca28163017c34b87250236294441740af80be0d8453340ad8e3e16a2055c78d1ef9026626a83cb07923d2ca3486a0804b002c39287b311621d2c3f28024804f27dc18085e9141d0096012805e803339fcac580190166009a01ac0351a4a1d3c6e9405b825a502201ac05b006a06a202dc06b00b6372c000857b001630f42cb8da9013208645ab405b96ae00f4000857b001630f4035803b0b2e37146d48dd3025601e465588950622035c675814b17a100d63a58dd2803f02bc68c80ad1a3a33ec0588d0b09ea24ec68f80af1a3231bc0058c0516322744120817d00062e7c3978e57003e039cab080351a26097c21c805b0bce03fc29583470325016e38c93850186101c055826c806b00ec9e785e5093e00d49a1401f9276347c00f85e500b64b6a00fc93b1a3e02bc68c8cfb1a26097c00f40b18d6224ec8ad8d1e815f574c68e8cfb0cf2345c01e8c6f001630141888b19015e2e7ca68834d016e346c13b87ab1a1502be33c8b190016345c1418d1b180a56e463740ad9a2e00f4637800b180a16ac58c40ab81f21f72054d27b1d5e1482053c00b01e102864ca800b186e32946e080a1057a06a40be8b508143002c61b8ca506224b6c35c93cf07623784673829513da36fc33083550c2606a42698e84812f1c140a2408f8bce0bc2044c40f043200f4063407d8fee497c0c180a91ead01c609689930659019610a818e80af1cbc3b34051ac9e2f24149403380ae012c019806500a1015e025800b06e252cc1c185970cf2002c4e8805700e6097c2bd8719112601c403e809680e32b940388bf0809700cc039800b000203142bd8089188a30e433c8ae5188e10e45f889d1054e012a044c0010b2e0314019808f1b6204ac0198dc3001600ac000857b00e62d7c03c8cb10622054c044408f801600ac00080730cf2097c047809799362bf46598ca7025601e421c872f1fb64ac476a408f80e6097c005802b0af61c6444989d100fa1cbc02b407d86221c5c0a9807d025614247ae879110aa05dc2a9807908722d8203ecb491b66090421c903680a301cc0058c4b005632dc1888051000201f4062857b0b2e01e46e38db702a604ac044cf5d0271014665b800b189652cc2ca85971b8e53fc6db404f8e5e16ba019c04f00a2002c625808f00e600cc6db858b01122632047c35b196d01463a7804f806618b4005804f011e02840538051001602841358073081a18dc43e87c5012e2e04179802b29ed029e027800b006602840398d1518122e8c509887d0fda05e463940a1963a2d240058ae5012f00042bd80730016025c04cc02b1319025e005826a811f013c01980730016312c6db8bd9081a43e443e87ed196e5084030404f806601cc005804f189636dc6988001196e15ec030821906ba2632027c04f163a00cc5a48afd00e6) (ReplayFast.packedGroup 6 0x17140f3800d182201cc3038023013601a427b816080473c4c091800d1822181c0498022801b079c0f7808b000e048c03d81ed019e11cc043815d001a181c296816100d2026c8548684813702ac093809080f7022c3614079828603c40618053015600ec041804d030601e42e2807b0172009404d40d589aa255405ec0bd1d1102e60a180c908e251fc430888d1262023406d40798076020c0c180ab00f2576c04d802901aa252c05c850d0c22070206ac0ab00f6035428581c08023116c00840fb8b16004207cc59b090d003e2de800e81ef00f410840f5807a0daa079c03d04dd01fe1f8807e813300f4a27403b80a603d401480ab01e600e40a1803b001e11c404c80db0d76184421640f581ea036c04cc143013203c207ac6b300aa050c079864b007602a43c68f7d01e103ce0648143008a03c63a7886c81db1c5c1ca40e981da00444d4894b001600ec15e80e7001e036c20690c110f6213c49794a70af6044407480dc81db004401c894b0076039ca7a800e81d31d3c06640e7803e1d3c00a40e58076003c285800b02860d9c047832100b500ce04e874f014d00a6019802880bb00cc02e40a180660282020c0330081038e019838a80c700cc03140e180662372051c0330145037e01982f681bb00cc14040db806606a206cc0332359035e019900681ab00ccaea40d380660ce2068c0330511033e019816a819b00ccafd40cb806654d2064c03312bd031e0198dae818b00cc6ed40bb806633ba05cc033188502ce0198ccc816300cc6a040af8066325a056c033178902ae0198c2a814f00cc688409d8066368a048c0331525023e0198aba810b00cc52540838066300203dc033186d01c60198c7880df00cc492406d80662f9a035c0331755019e0198ce080bf00cc67b405b8066331202cc03314f1015e0198b4480a300cc5eb404f80662e12026c03314b1012e0198b24809300cc553403f80662a7a00ec033003a501c01440398066002c04d8039157200ec0078095024e00fca768cf4807f00cc01d93091a7e02ac01cc03303da27a2019c03300b500d62048010805f1724aed80010d0900a661f800b18a632ec5068b6d071202cc04681a880371adc054401580b63702000c02f0bfa00bc2ca8d39270a1c643a280150022165c000800b005600d402680290a5e12dc21193dd007e0e0c4838121014e03ec00d803900d60b6201fc015006a00bc2cb8029084625a40114029809e00ec01785970e32165433c8071006a3fec026800b00564e1400a801100020e0c18286450c8218ec11480291266450c0764035801600bc0159385002a00442ca872f024213dc3b34029802246dc056902d1da2012402b402784360cba00ac607005d0006017800125be181c2ca801504be19e40008595002a097c26a800b0dde112200ac001002a01ec2e380110b2e0004005802b068e015a00ac0010076165438c8597017600440058015004e00ac02b40278846016403685c70d6a12f200ac00b00020044015864500ad000601a8101006a02e400a80010615005601a87190016165c00880150e6e171c2fa8601270a009c39984e9010a00ac11180570496017ca3e821e804f1cdc20b80b90e32283c99480e2802b00542f3803e802b00442ca85970016009c00a8029013a112405884250056141402b402781721c640718027265100fe38c93470e8900d601d871903ee00d415b8e3d0c1600fc0258a4720fe165c03384d50e660144a2a80af0cfd019e01a8719056e00fc02589610e89012e2f4808e807f00bc01a820509ee0044005802b03ee00d471e860b056e00ec00787190c0e17f40f58745270a241401f872f024222ac4c3859d23163b5c22d9182807f1a7c01f403583ee00bc01a87190122013c9c840359ffa19fc2fe8f74802700f469480131a46002c60380351a1a020c58d821900961f0402981e304660c1413a806f219200446f6872f08ca118c16290d30f96433201ac0c90026348c00884f5081600ec00780351a4e1b8c41d8496806b348c008840b006a2e8487c887d0fda417463840358106554435780c514e5004e01a801f1636004c686800b180e020c0638d27007e00ec033800f14e600442388e5708122e8418281e3042a458432290d0806b004c686800b180e031c69380831a52267433c80350d76165c2e2803b1832003c2e889431c82222c28386e90fce464439e40138016301c04180c7019629cc033801f0b96165c00940cb8d62450c04140c7818e03260058c06818f1aac04180c7228629ca063c6ab018b019c2e9801e810734a43a58d2a80cf04b4291805b00aa00ec695800f025e332458d8083065e1fa43f587c3109e49b4a5380671a4619e4008803508c6418c6384083841e00ec0078219042a348c5d086790106014c69480351a4e34342358c70818700ec0074071abae01c202fd5d700bd02f6aeb859e80a3575c02840bbabae04ea05bd5d7207102d6aeb85ba8163575c90640adabae44e2054d5d71d9501eeaeb92c080f3575c89a4077abae1ce2039d16702b214542a04033abae24b405485c5135d0066aeb95ec801f0064007899f006501aeaeb8566803301ac3a692a9003201ae6f2807703da003a034c4f50021019e2068010801f003c03389470e9a003c944406780ce002c00794b280cf16540194053abae4772025c2190161))) (q (ReplayFast.packedGroup 6 0x9601a89668047036c0058367023a0c1406880f30c9e0e348a9400f80120314010806d01861434001800b02860c4c04e8029012a036401380430fda00e42a480db001e011a010c009002e006c05b80391ffa00a430780b101861434001800b02860c4c076805a8037002400583670186000c0a1808f019e53b200bc0090186002c0a18003000e00bc07094ed011d00260058017003601a400486b30ba6008402a802f000e030c0018023007e00f4a7640238186000c011803d025d008e017804929fe5552010c6b30ba600bc00380c30006002c9e783b100564bc483c87eb0306213c0488089007d0026001800b002e006c0348009007200a407b867d00de023200dc0170012000c01c801b0052002c3a7886d01ee012a00dcffd0186002c001837b00f21d3c7998058802f002400b808b0072000c00d80f50041006e00580f0802f00f40048003001600e40618007002e09e400d80ab03da013402087350f4e1f1c44682a10db6478200dc00304f2001c061838f00164bc40a787e9076222341e080db29421ae48f08056802f001c06180030016013ca7681ed0109002604a8009016e002c03c8009002e006a010c74f0095006e3578074802f0024001800b00d2003c3414009804a0022007c00701860e3c005871f0d92135454c86210762053c13b80bd0d51002600580f100060c4c00580c301d6186c35580330e9e008c035830501a2012c04c82150fd21f1c3af82a5053e1b7c13b84950d4606fc367838d022e4542001c00f0042000c00b80328007017401e800b007601b40a18061042a000c04780c10faa1f9c067832e8007005c061800b060a00ec02e803d003600e4238800309aa03e402f400381b601840058143070a016c00480028077002c3a7803b002e21b201dc74f0076005c035403b8e9e017401d82150089017600b80d080771d3c01d8045802e012a01dc03b01b6011400b80c3007a002c182805d0d9200e403d847100bf0e148aa405d807a002c1c29158808b135438f803d00ce002c35c94a11c520c1402383850c32432493d9281203900ee061874f02fa00ec35c807100aa38a201dc17d0e9e00f401d87e9065e001c038403b90f21f1c44693fb00ca250c014803904a2018a010c00f0016017c041802100ba036a010c8db011a05c2007c021001e05c4010800f11b60234341400f802e00e400780451296002c01d80330026030c2e9850d08e21acc014860f00ee1d3c03883110e2e53849f580ad0d721744039407780b602c438b93ee808b002c04380450e9e033a022c00b0076021c0938058801f030c01c800f0d6600a40198471008a1ae420080e6808b020442f8877282a039a007c08700aa002c01d803900ee011423880e7001e024c3f5888f012e1ae496d87410ba204dc7f2409788e2002c01d868d0dce00f41944093801600ec0438077001e0114073884f011300d4a53400f8016037400780de8103015496d87410196520a022c09d001e02ba010c00b0d5e011401d802100eb18740448076808b030c357800b00aa035434140218d5e002c022802100ed019e6f080a500ce016c3a7807080cf252c0338093046a0284095808080cf01d4033894b01ae016c6f0832306ce252c00a8081818603eca04407580ce3784191894b0e9e039c4d480cd00e2030c0078bfb046a15eca04400f8b8e003a033c00b1bc2026a028c05101864b6c00380c500b6143438b806701b616b401c8251011e060c04f807d0f4606aa033c0070016528403a83b1007203841134051891a0c4c00380c300160e3c014867d04361c7ca5084d5065a0ec43f487e3111a1fdca058397007209dc05e8a008047030c35c92db0046001c03380db1322528403a85d1076200e4238803d0626053c19482790fc6272c02840238186123435c838f010200e423886bb01b61c7c4c8823b00460c14068874f226209e40354081891a030c35c838f1e4e1aac40c822101b6019e35c86bb0072545c13b8f2708da4b6c061825100c612340c186d91eae1ff43ff883910c612642d2850d0145007e064810710da023433e401b84a2006a007c00b0136003c00580550b921cdc18880810052019c0548039014e033400f84710a1602b406d861909aa025c07c837b070a3f72056c613200a24c2040c033001e039c285800b0b92103c3a78081019a52e401c40a98e9e002c2e4809d011e00541b38143001e142c02d8035064102260408067005217243a7801501a60392040c00b00ce00a42e480a70b8a033400f80890095019e2e28067014a02a439b800b0c36172402a809700b2033405380b301022444624806a8103186c0058f7312ca135c03880db0102012a054c0a500ce186c00580a902e21d3c7b9896500b6135c06d808100c102a605287370016186c2e485c500aa025c488874f013a023c06b8c4900d90296005809a80cf002c033809b820e21b2033c00b06f6003c2e285c900ce026c3a780588137003c2e280a501cd019e04780a50029015e056809d00ae02ac07a80668037002c054809b010e006c023880b0cf9004e07180128137021c356801c8127021c03681ed01171d3c035402d80aa00b2043cffd0d0901ee27280f880e7264406d4069805e01e2006c02b028216642ec8fe0800f003400381ed000200c2011c4e301f100360458007024601ec0f680cf08e6) (q (ReplayFast.packedGroup 4 0x7bc0028a7f0639001e004800d005a030c003809500aa02ec063812f009100360038003002603a478980288013000c00c800903da030c0038095002605c407389a912e20442004c0b50039001e003854500aa166400481ed001a000c2e389a9148d00362a28007001207b400180190b32025402a85e70bfe25a40b4800d01a2455a006c1ed01dd00262cc80030b8e015400580310282003400485ff2002003c27b8e62801f004401b8ff500fe3fba004c7452b02075494f40078a8a1762001c0030016002404e81430186003c4a58015000e0d9c0958024800f002400793cf07620274061800b0286000c003801703da01b4047853f1f021cd2007c009013a030c001800b02860c4c062850d004201b4007808f0036027c0c1882500a2001c0d580390d921e8c03e867c801f0024062802100da030c00581430006003c00380b106ce008c01c802704ee016c3ab87f10fca41749bc8029041e02fca8b81bf0d9e045a013c0090162000c02d89790ead008e00380b102ea0182007c1ed00120314010806d0186000c0058143062602741b392f10fd21f8c446925f0fee003c01c847104f2235ca318f9d0d21003e0078009018a0084001838f05c20d4400580090286000c1b392f10fc6030c28680db0e2653e401087e90f8601b408e82150045) (ReplayFast.packedGroup 1 0x434280050f3a000a002c00b000a000c789801e800b000c0068053005a001c9e792db079a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39291 : (runProg 6 (evenMask 217) (s39291,get4 s39291 0) p39291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h91 h94 h100 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s39291 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7163,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4628,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5338,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2491 112),Z6006,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3786,Z7308,(R (R Z190 u84 84) u100 100)⟩,⟨Z1049,(R Z4994 u100 100),Z1049,Z1049⟩,⟨Z1911,(R (R Z5446 u91 91) u100 100),Z1911,Z1911⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6769,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4144 u84 84) u100 100),Z7581,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,(R (R Z5097 u84 84) u91 91),Z1222,Z1222⟩,⟨(R u112 Z2058 112),(R Z5592 u100 100),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6874,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z605,(R (R Z4360 u91 91) u120 120),Z7747,Z605⟩,⟨Z1433,Z5200,Z1433,Z1433⟩,⟨(R u12 Z2246 12),(R (R Z5702 u100 100) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7203,(R u65 Z26 65)⟩,⟨Z888,(R (R Z4906 u84 84) u91 91),Z888,Z888⟩,⟨Z1758,(R (R Z5360 u100 100) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6510,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3833,Z7357,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),Z5023,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,(R Z5469 u91 91),Z1956,Z1956⟩,⟨(R Z2766 u125 125),Z6805,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z436,(R (R Z4180 u84 84) u120 120),Z7612,Z436⟩,⟨(R Z1282 u91 91),(R Z5123 u84 84),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2131,Z5617,Z2131,Z2131⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6897,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z651,Z4454,Z7783,Z651⟩,⟨Z1485,Z5238,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z5748,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7228,(R u1 Z42 1)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1788,(R Z5387 u120 120),Z1788,Z1788⟩,⟨(R u116 Z2598 116),Z6723,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3875,Z7503,(R u7 Z312 7)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨Z1976,(R (R Z5503 u91 91) u120 120),Z1976,Z1976⟩,⟨Z2848,Z6825,Z2848,Z2848⟩⟩,⟨⟨(R Z489 u76 76),Z4248,Z7667,(R Z489 u76 76)⟩,⟨Z1346,(R Z5144 u84 84),Z1346,Z1346⟩,⟨Z2187,(R Z5650 u120 120),Z2187,Z2187⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6920,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4503 u100 100) u120 120),Z7826,(R Z703 u94 94)⟩,⟨(R Z1578 u63 63),Z5260,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),(R Z5786 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7100,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7261,(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,(R Z4957 u91 91),Z975,Z975⟩,⟨Z1831,(R Z5418 u91 91),Z1831,Z1831⟩,⟨(R u116 Z2644 116),Z6743,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4080,Z7528,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5078 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5540,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6850,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4316 u91 91),Z7706,(R u12 Z549 12)⟩,⟨Z1398,(R Z5167 u84 84),Z1398,Z1398⟩,⟨Z2225,(R Z5672 u100 100),Z2225,Z2225⟩,⟨Z3337,Z6983,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),Z4556,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1649 80),Z5305,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u112 Z2429 112),(R Z5832 u120 120),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3550,Z7133,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,Z7174,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5344,Z1723,Z1723⟩,⟨(R (R u112 Z2501 112) u128 128),Z6030,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨Z194,Z3803,Z7320,Z194⟩,⟨Z1060,(R (R Z4999 u100 100) u120 120),Z1060,Z1060⟩,⟨Z1922,(R (R (R Z5451 u91 91) u100 100) u120 120),Z1922,Z1922⟩,⟨Z2731,Z6774,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),(R Z4154 u84 84),Z7589,(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R (R Z5103 u84 84) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2086 57),(R Z5596 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,Z4380,Z7751,Z625⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5212 u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2256,Z5709,Z2256,Z2256⟩,⟨Z3424,Z7027,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7208,(R u65 Z30 65)⟩,⟨Z907,(R Z4910 u84 84),Z907,Z907⟩,⟨(R Z1762 u100 100),(R Z5370 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z6614,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,Z3840,Z7377,Z285⟩,⟨Z1106,(R Z5033 u120 120),Z1106,Z1106⟩,⟨Z1961,(R Z5475 u91 91),Z1961,Z1961⟩,⟨(R Z2771 u125 125),Z6809,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4196 u91 91),Z7619,(R u12 Z453 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5128 u84 84) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5622 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z6903,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4464,Z7798,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5244 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2330,Z5756,Z2330,Z2330⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7238,(R u65 Z63 65)⟩,⟨Z941,(R Z4934 u120 120),Z941,Z941⟩,⟨(R Z1813 u100 100),Z5393,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2611,Z6727,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),(R Z3915 u91 91),Z7512,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5063 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z5512,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2862 127),Z6832,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z493,(R Z4266 u100 100),Z7674,Z493⟩,⟨Z1358,(R Z5149 u84 84),Z1358,Z1358⟩,⟨Z2196,(R Z5657 u100 100),Z2196,Z2196⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6926,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4514,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1583 127),(R Z5274 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5794,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3519,Z7104,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,Z7268,(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z4964 u91 91),Z982,Z982⟩,⟨(R Z1842 u52 52),(R (R Z5428 u91 91) u120 120),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2648 116),Z6750,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4092,Z7542,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5083 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5553,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6858,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4328 u91 91),Z7713,(R u12 Z556 12)⟩,⟨(R u12 Z1402 12),(R Z5179 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2233,(R (R Z5677 u100 100) u120 120),Z2233,Z2233⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z798 80),(R Z4578 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R Z5314 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z5855,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3568,Z7145,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7178,(R u1 Z18 1)⟩,⟨Z871,Z4704,Z871,Z871⟩,⟨Z1734,Z5350,Z1734,Z1734⟩,⟨(R u57 Z2516 57),Z6206,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7332,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R Z5009 u120 120),Z1074,Z1074⟩,⟨Z1928,(R Z5458 u91 91),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6795,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),Z7593,(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5111 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z5606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R Z4412 u120 120),Z7759,Z632⟩,⟨Z1458,(R (R Z5219 u91 91) u120 120),Z1458,Z1458⟩,⟨(R u112 Z2269 112),Z5719,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3433,Z7041,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7216,(R u65 Z34 65)⟩,⟨(R Z911 u84 84),(R Z4915 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1766,Z5377,Z1766,Z1766⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6654,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3859,Z7387,Z294⟩,⟨Z1115,Z5045,Z1115,Z1115⟩,⟨Z1966,(R Z5482 u91 91),Z1966,Z1966⟩,⟨(R u126 Z2815 126),Z6813,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,Z4216,Z7637,Z473⟩,⟨Z1316,(R (R Z5133 u84 84) u100 100),Z1316,Z1316⟩,⟨Z2169,(R Z5629 u120 120),Z2169,Z2169⟩,⟨(R Z3120 u128 128),Z6907,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4476 u100 100),Z7808,(R u80 Z680 80)⟩,⟨Z1553,(R Z5249 u100 100),Z1553,Z1553⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3491,Z7084,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7249,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4946,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1817,(R Z5405 u120 120),Z1817,Z1817⟩,⟨Z2631,Z6735,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z324 71),(R Z4052 u84 84),Z7516,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5068 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z5522 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2866 127),Z6839,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u12 Z500 12),Z4280,Z7689,(R u12 Z500 12)⟩,⟨Z1364,(R Z5155 u84 84),Z1364,Z1364⟩,⟨Z2212,(R Z5661 u100 100),Z2212,Z2212⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4524,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u127 Z1595 127),Z5280,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2401,Z5805,Z2401,Z2401⟩,⟨Z3527,Z7118,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3763,Z7275,(R u12 Z155 12)⟩,⟨(R Z994 u52 52),(R Z4979 u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1879,(R Z5434 u91 91),Z1879,Z1879⟩,⟨Z2656,Z6754,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z4116,Z7552,(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5088 u84 84) u91 91),Z1193,Z1193⟩,⟨Z2033,Z5564,Z2033,Z2033⟩,⟨(R u121 Z2952 121),Z6864,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4336 u91 91),Z7720,(R u12 Z566 12)⟩,⟨(R u12 Z1406 12),(R Z5185 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2237,(R Z5683 u100 100),Z2237,Z2237⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4592,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5319 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2444 127),(R Z5866 u120 120),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3574,Z7152,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7183,(R u65 Z22 65)⟩,⟨Z879,(R Z4722 u120 120),Z879,Z879⟩,⟨Z1746,(R Z5355 u100 100),Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6410,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,Z7342,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5464 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2755,Z6799,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z427 65),(R Z4176 u84 84),Z7605,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5117 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5612,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6893,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z646,Z4430,Z7770,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),Z5226,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5730,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3443,Z7045,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7221,(R u1 Z38 1)⟩,⟨Z915,(R Z4919 u84 84),Z915,Z915⟩,⟨Z1773,Z5382,Z1773,Z1773⟩,⟨(R u116 Z2587 116),Z6717,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z298,Z3863,Z7494,Z298⟩,⟨(R Z1124 u94 94),Z5052,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,(R Z5486 u91 91),Z1972,Z1972⟩,⟨Z2825,Z6821,Z2825,Z2825⟩⟩,⟨⟨Z485,Z4230,Z7648,Z485⟩,⟨(R Z1336 u94 94),(R Z5138 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2180,Z5641,Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6912,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4494 u100 100),Z7819,(R u80 Z689 80)⟩,⟨Z1564,(R Z5254 u100 100),Z1564,Z1564⟩,⟨(R Z2346 u125 125),Z5766,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,Z7091,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,Z7253,(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z4950,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1823,Z5410,Z1823,Z1823⟩,⟨(R Z2638 u52 52),Z6739,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4064 u91 91),Z7524,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5073 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R Z5527 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2886 64),Z6843,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4302 u120 120),Z7696,(R Z541 u76 76)⟩,⟨Z1394,(R Z5161 u84 84),Z1394,Z1394⟩,⟨Z2220,(R Z5667 u100 100),Z2220,Z2220⟩,⟨Z3325,Z6971,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),(R Z4542 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5289 u120 120),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R (R Z2425 u48 48) u63 63),Z5812,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3534,Z7124,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3780,Z7280,(R u12 Z161 12)⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨Z1895,(R Z5441 u91 91),Z1895,Z1895⟩,⟨(R u116 Z2694 116),Z6758,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4132 u84 84) u91 91),Z7567,(R u71 Z364 71)⟩,⟨Z1203,(R (R Z5092 u84 84) u91 91),Z1203,Z1203⟩,⟨(R Z2052 u48 48),(R Z5587 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2957 121),Z6869,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u16 16),(R Z4350 u91 91),Z7742,(R (R u12 Z571 12) u16 16)⟩,⟨(R u12 Z1411 12),(R Z5193 u91 91),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2241,(R (R Z5695 u100 100) u120 120),Z2241,Z2241⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R Z4610 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5325 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5978,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3606,Z7164,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4636,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5340 u100 100),Z1706,Z1706⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6010,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3789,Z7309,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1053,(R Z4996 u100 100),Z1053,Z1053⟩,⟨Z1919,(R (R Z5448 u91 91) u100 100),Z1919,Z1919⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z6771,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4148 u84 84),Z7582,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1229 u84 84),(R (R Z5098 u84 84) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 Z2071 112),(R Z5593 u100 100),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6875,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R Z4362 u91 91),Z7748,Z609⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5205 u120 120),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2250,(R Z5703 u100 100),Z2250,Z2250⟩,⟨Z3386,Z7023,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7204,(R u65 Z27 65)⟩,⟨Z895,(R Z4907 u84 84),Z895,Z895⟩,⟨(R Z1759 u100 100),(R Z5361 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2547 121),Z6546,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3835,Z7359,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z5024,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R (R Z5470 u91 91) u120 120),Z1957,Z1957⟩,⟨(R Z2767 u125 125),Z6806,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z440,(R Z4182 u84 84),Z7613,Z440⟩,⟨Z1288,(R (R Z5124 u84 84) u120 120),Z1288,Z1288⟩,⟨Z2136,Z5619,Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6898,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,Z4456,Z7784,Z652⟩,⟨Z1487,Z5239,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5750 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,Z7052,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,Z7231,(R u1 Z43 1)⟩,⟨Z932,Z4927,Z932,Z932⟩,⟨Z1790,Z5388,Z1790,Z1790⟩,⟨(R u116 Z2599 116),Z6724,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3881,Z7506,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5504 u91 91),Z1977,Z1977⟩,⟨(R Z2849 u63 63),Z6829,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4256 u91 91),Z7668,(R Z490 u76 76)⟩,⟨Z1347,(R (R Z5145 u84 84) u120 120),Z1347,Z1347⟩,⟨Z2188,(R Z5653 u100 100),Z2188,Z2188⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6921,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z705,(R (R Z4504 u100 100) u120 120),Z7827,Z705⟩,⟨(R Z1579 u63 63),Z5264,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2384 126),Z5790,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7101,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,Z7265,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z4960 u91 91),Z976,Z976⟩,⟨Z1833,(R (R Z5419 u91 91) u100 100),Z1833,Z1833⟩,⟨(R u116 Z2645 116),Z6744,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4082,Z7533,(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5079 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5542,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6852,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4318 u91 91),Z7707,(R u12 Z550 12)⟩,⟨Z1399,(R Z5168 u84 84),Z1399,Z1399⟩,⟨Z2226,(R Z5674 u100 100),Z2226,Z2226⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),Z4560,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5307 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z5833,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3563,Z7138,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,Z7175,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4684 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5347,Z1724,Z1724⟩,⟨Z2507,Z6130,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,Z7322,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5000 u100 100),Z1070,Z1070⟩,⟨Z1923,(R (R Z5452 u91 91) u100 100),Z1923,Z1923⟩,⟨Z2735,Z6775,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R Z4156 u84 84),Z7590,(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5105 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z5598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4384,Z7754,Z628⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5213 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2257 12),Z5713,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7037,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,Z7209,(R u65 Z31 65)⟩,⟨Z908,(R Z4911 u84 84),Z908,Z908⟩,⟨Z1763,Z5371,Z1763,Z1763⟩,⟨Z2556,Z6634,Z2556,Z2556⟩⟩,⟨⟨Z287,Z3841,Z7383,Z287⟩,⟨Z1109,Z5034,Z1109,Z1109⟩,⟨Z1962,(R Z5476 u91 91),Z1962,Z1962⟩,⟨(R u126 Z2803 126),Z6810,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4202,Z7620,(R u12 Z456 12)⟩,⟨(R Z1312 u58 58),(R (R Z5129 u84 84) u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5623,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6904,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4470 u100 100),Z7799,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5245,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2332,Z5757,Z2332,Z2332⟩,⟨Z3458,Z7063,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7241,(R u65 Z64 65)⟩,⟨Z942,Z4935,Z942,Z942⟩,⟨(R Z1814 u100 100),(R Z5394 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3939,Z7513,(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5064 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z5518 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6833,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z496 12),(R Z4268 u100 100),Z7675,(R u12 Z496 12)⟩,⟨Z1359,(R Z5151 u84 84),Z1359,Z1359⟩,⟨Z2198,(R Z5658 u100 100),Z2198,Z2198⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6950,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4516,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z5275,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2391 126),Z5802,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7107,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7272,(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,(R Z4967 u100 100),Z984,Z984⟩,⟨(R Z1844 u52 52),(R Z5429 u91 91),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),Z6751,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4100,Z7546,(R u7 Z338 7)⟩,⟨Z1182,(R Z5084 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5554,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6859,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4330 u91 91),Z7714,(R u12 Z560 12)⟩,⟨Z1403,(R (R Z5180 u84 84) u120 120),Z1403,Z1403⟩,⟨Z2234,(R Z5678 u100 100),Z2234,Z2234⟩,⟨Z3353,Z6994,Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4580 u120 120),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u1 Z1672 1),(R (R Z5315 u91 91) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2439 127),Z5858,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7180,(R u65 Z19 65)⟩,⟨Z873,(R Z4710 u120 120),Z873,Z873⟩,⟨Z1735,(R Z5352 u100 100),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6210,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,Z7333,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z5010,Z1075,Z1075⟩,⟨Z1931,(R Z5459 u91 91),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6796,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),Z7594,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5112 u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5608,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,Z4416,Z7760,Z635⟩,⟨Z1461,(R Z5220 u91 91),Z1461,Z1461⟩,⟨Z2271,Z5720,Z2271,Z2271⟩,⟨Z3437,Z7042,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7217,Z35⟩,⟨(R Z912 u84 84),(R Z4916 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1768,Z5378,Z1768,Z1768⟩,⟨(R (R Z2584 u52 52) u58 58),Z6674,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z295,Z3860,Z7489,Z295⟩,⟨Z1118,(R Z5048 u120 120),Z1118,Z1118⟩,⟨Z1968,(R Z5483 u91 91),Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6814,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z476,Z4218,Z7639,Z476⟩,⟨Z1317,(R (R Z5134 u84 84) u100 100),Z1317,Z1317⟩,⟨Z2171,Z5630,Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z6909,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4478 u100 100),Z7809,(R u80 Z682 80)⟩,⟨Z1554,(R Z5250 u100 100),Z1554,Z1554⟩,⟨(R Z2342 u125 125),Z5763,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,Z7088,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7250,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4947,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5406,Z1819,Z1819⟩,⟨Z2632,Z6736,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z4056,Z7517,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5069 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z5523 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),Z6840,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4284,Z7690,(R u12 Z503 12)⟩,⟨Z1365,(R Z5157 u84 84),Z1365,Z1365⟩,⟨Z2213,(R Z5663 u100 100),Z2213,Z2213⟩,⟨Z3318,Z6960,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4530,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1600 u91 91),Z5281,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2412,(R Z5808 u120 120),Z2412,Z2412⟩,⟨Z3528,Z7121,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3775,Z7277,(R u12 Z156 12)⟩,⟨(R Z995 u52 52),Z4982,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1888,(R Z5435 u91 91),Z1888,Z1888⟩,⟨Z2658,Z6755,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),(R Z4128 u84 84),Z7553,(R u71 Z361 71)⟩,⟨Z1195,(R (R Z5089 u84 84) u91 91),Z1195,Z1195⟩,⟨Z2036,Z5579,Z2036,Z2036⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R Z4340 u91 91),Z7723,(R (R u12 Z567 12) u16 16)⟩,⟨Z1407,(R (R Z5187 u84 84) u120 120),Z1407,Z1407⟩,⟨Z2238,(R (R Z5684 u100 100) u120 120),Z2238,Z2238⟩,⟨Z3373,Z7003,Z3373,Z3373⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5321 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2446 127),(R Z5869 u120 120),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3575,Z7153,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7184,(R u65 Z23 65)⟩,⟨Z882,(R Z4724 u120 120),Z882,Z882⟩,⟨Z1755,(R Z5357 u100 100),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6426,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3825,Z7347,Z247⟩,⟨Z1082,Z5017,Z1082,Z1082⟩,⟨Z1951,(R Z5465 u91 91),Z1951,Z1951⟩,⟨Z2757,Z6800,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4177 u84 84) u120 120),Z7606,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5118 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5613,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,Z4434,Z7776,Z647⟩,⟨(R (R Z1471 u30 30) u61 61),Z5233,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z5739,Z2295,Z2295⟩,⟨Z3445,Z7046,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7222,(R u1 Z39 1)⟩,⟨(R Z916 u84 84),Z4921,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1776,Z5384,Z1776,Z1776⟩,⟨(R u116 Z2589 116),Z6719,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3864,Z7495,(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R Z5054 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,(R Z5497 u91 91),Z1973,Z1973⟩,⟨Z2826,Z6822,Z2826,Z2826⟩⟩,⟨⟨Z486,(R Z4242 u120 120),Z7654,Z486⟩,⟨(R Z1337 u94 94),(R Z5139 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2183,Z5645,Z2183,Z2183⟩,⟨(R u127 Z3254 127),Z6913,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4498 u100 100),Z7820,(R u80 Z691 80)⟩,⟨Z1565,(R (R Z5255 u100 100) u120 120),Z1565,Z1565⟩,⟨(R Z2347 u125 125),Z5781,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z7254,Z87⟩,⟨Z971,(R Z4952 u91 91),Z971,Z971⟩,⟨Z1825,(R Z5412 u120 120),Z1825,Z1825⟩,⟨(R u116 Z2640 116),Z6740,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4068,Z7525,(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5075 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),(R Z5528 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2887 64),Z6844,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4304 u120 120),Z7698,(R (R Z543 u76 76) u91 91)⟩,⟨Z1395,(R (R Z5162 u84 84) u120 120),Z1395,Z1395⟩,⟨Z2222,(R Z5668 u100 100),Z2222,Z2222⟩,⟨Z3326,Z6972,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),(R Z4544 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5290,Z1637,Z1637⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5814 u120 120),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3545,Z7130,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3782,Z7282,Z164⟩,⟨Z1044,(R Z4991 u100 100),Z1044,Z1044⟩,⟨Z1897,(R (R Z5443 u91 91) u100 100),Z1897,Z1897⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6759,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4136 u84 84),Z7568,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1205,(R (R Z5093 u84 84) u91 91),Z1205,Z1205⟩,⟨Z2053,(R Z5588 u100 100),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6870,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z4354 u91 91),Z7743,(R (R u12 Z572 12) u16 16)⟩,⟨Z1412,(R Z5196 u100 100),Z1412,Z1412⟩,⟨Z2242,(R Z5696 u100 100),Z2242,Z2242⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z4612 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5328 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2485 112),Z5990,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3593,Z7159,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3608,Z7167,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z4638 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5342,Z1712,Z1712⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6014,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3792,Z7311,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1054,(R Z4997 u100 100),Z1054,Z1054⟩,⟨Z1920,(R (R Z5449 u91 91) u100 100),Z1920,Z1920⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z6772,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4150 u84 84),Z7584,(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5099 u84 84) u91 91) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5594 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6878,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,(R Z4364 u91 91),Z7749,Z620⟩,⟨(R (R Z1442 u84 84) u91 91),Z5206,(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨(R u12 Z2251 12),(R (R Z5705 u100 100) u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7205,(R u65 Z28 65)⟩,⟨Z897,(R Z4908 u84 84),Z897,Z897⟩,⟨(R Z1760 u100 100),Z5363,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2548 121),Z6578,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3837,Z7364,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5026 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,(R Z5471 u91 91),Z1959,Z1959⟩,⟨(R Z2769 u125 125),Z6807,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u12 Z441 12),(R Z4184 u84 84),Z7614,(R u12 Z441 12)⟩,⟨Z1302,(R Z5125 u84 84),Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),Z5620,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨Z657,(R Z4460 u120 120),Z7786,Z657⟩,⟨Z1490,Z5241,Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z5753,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7232,(R u1 Z45 1)⟩,⟨Z938,Z4928,Z938,Z938⟩,⟨Z1791,Z5391,Z1791,Z1791⟩,⟨(R u116 Z2602 116),Z6725,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3902 u84 84),Z7508,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R (R Z5506 u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u63 63),Z6830,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z491,Z4260,Z7669,Z491⟩,⟨Z1349,(R Z5146 u84 84),Z1349,Z1349⟩,⟨Z2189,(R Z5654 u100 100),Z2189,Z2189⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6922,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4506 u100 100),Z7833,(R u7 Z716 7)⟩,⟨Z1581,Z5266,Z1581,Z1581⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5791,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3515,Z7102,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7266,(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,(R Z4962 u91 91),Z978,Z978⟩,⟨Z1836,(R Z5421 u91 91),Z1836,Z1836⟩,⟨(R u116 Z2646 116),Z6745,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z334,Z4084,Z7539,Z334⟩,⟨(R u71 Z1172 71),(R Z5080 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5548 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6856,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4322 u91 91) u100 100),Z7708,(R u12 Z554 12)⟩,⟨(R u12 Z1400 12),(R (R Z5169 u84 84) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2230,(R Z5675 u100 100),Z2230,Z2230⟩,⟨Z3341,Z6987,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),Z4566,(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z5835 u120 120),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3564,Z7139,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7176,(R u1 Z15 1)⟩,⟨Z859,Z4688,Z859,Z859⟩,⟨Z1726,Z5348,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,Z7326,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z5002,Z1072,Z1072⟩,⟨Z1924,(R Z5454 u91 91),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),Z6793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4160 u84 84),Z7591,(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5106 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5599,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4388,Z7755,Z629⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5214 u91 91),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u12 Z2258 12),(R Z5714 u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7210,(R u65 Z32 65)⟩,⟨Z909,(R Z4912 u84 84),Z909,Z909⟩,⟨(R Z1764 u100 100),Z5374,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z6638,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3854,Z7384,Z289⟩,⟨Z1112,Z5043,Z1112,Z1112⟩,⟨Z1963,(R Z5477 u91 91),Z1963,Z1963⟩,⟨(R u126 Z2806 126),Z6811,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z459,(R Z4206 u100 100),Z7623,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5130 u84 84) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z5626,Z2164,Z2164⟩,⟨Z3107,Z6905,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4472 u100 100),Z7800,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5247 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2334,(R Z5758 u120 120),Z2334,Z2334⟩,⟨Z3488,Z7082,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z7242,(R u65 Z65 65)⟩,⟨Z943,(R Z4937 u91 91),Z943,Z943⟩,⟨(R Z1815 u100 100),Z5395,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2626,Z6732,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),(R Z4049 u84 84),Z7514,(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5065 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z5519,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z6834,Z2864,Z2864⟩⟩,⟨⟨(R u12 Z497 12),Z4274,Z7677,(R u12 Z497 12)⟩,⟨Z1362,(R Z5153 u84 84),Z1362,Z1362⟩,⟨Z2207,(R Z5659 u100 100),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6953,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4518,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),Z5277,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2393 126),Z5803,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7112,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,Z7273,(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,(R Z4976 u120 120),Z987,Z987⟩,⟨Z1871,(R (R Z5431 u91 91) u100 100),Z1871,Z1871⟩,⟨Z2651,Z6752,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z4108,Z7547,(R u7 Z340 7)⟩,⟨Z1183,(R (R Z5085 u84 84) u120 120),Z1183,Z1183⟩,⟨Z2024,(R Z5556 u120 120),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6860,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4332 u91 91),Z7718,(R u12 Z561 12)⟩,⟨(R u12 Z1404 12),(R Z5181 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2235,(R Z5681 u100 100),Z2235,Z2235⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z4584,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R u1 Z1675 1),(R Z5317 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2441 127),(R Z5860 u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3623,Z7181,(R u65 Z20 65)⟩,⟨Z875,(R Z4712 u120 120),Z875,Z875⟩,⟨Z1743,(R Z5353 u100 100),Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z6218,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3822,Z7334,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨Z1937,(R Z5460 u91 91),Z1937,Z1937⟩,⟨Z2748,Z6797,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z422 65),(R Z4172 u84 84),Z7596,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5113 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5609,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6891,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,(R Z4422 u100 100),Z7762,Z641⟩,⟨Z1464,(R Z5223 u100 100),Z1464,Z1464⟩,⟨(R u112 Z2274 112),Z5721,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3439,Z7043,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,Z7219,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z4917 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1770,(R Z5379 u120 120),Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z6713,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3861,Z7490,Z296⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨Z1969,(R Z5484 u91 91),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6818,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,Z4220,Z7646,Z483⟩,⟨Z1322,(R (R (R Z5135 u84 84) u100 100) u120 120),Z1322,Z1322⟩,⟨Z2175,Z5639,Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z6910,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z7812,Z683⟩,⟨Z1556,(R Z5252 u100 100),Z1556,Z1556⟩,⟨(R Z2344 u125 125),Z5764,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7251,(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4948,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1820,Z5408,Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z6737,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4058,Z7518,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5070 u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z5524 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),Z6841,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z519,Z4298,Z7691,Z519⟩,⟨Z1366,(R Z5159 u84 84),Z1366,Z1366⟩,⟨Z2215,(R Z5664 u100 100),Z2215,Z2215⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4532,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1606,(R Z5282 u120 120),Z1606,Z1606⟩,⟨Z2414,Z5809,Z2414,Z2414⟩,⟨Z3530,Z7122,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3776,Z7278,(R u12 Z158 12)⟩,⟨(R Z996 u52 52),Z4987,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1893,(R Z5439 u91 91),Z1893,Z1893⟩,⟨Z2659,Z6756,Z2659,Z2659⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4130 u84 84) u91 91),Z7557,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1197,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1197,Z1197⟩,⟨Z2042,Z5582,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6866,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z4346 u91 91),Z7735,(R (R u12 Z569 12) u16 16)⟩,⟨(R u12 Z1408 12),(R Z5188 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2239,(R Z5685 u100 100),Z2239,Z2239⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4604,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5323 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2481 112),Z5958,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,Z7154,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7185,(R u65 Z24 65)⟩,⟨Z883,(R Z4904 u84 84),Z883,Z883⟩,⟨Z1756,(R Z5358 u100 100),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6470,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z261,Z3829,Z7355,Z261⟩,⟨Z1088,(R Z5018 u120 120),Z1088,Z1088⟩,⟨Z1953,(R Z5467 u91 91),Z1953,Z1953⟩,⟨Z2758,Z6801,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4178 u84 84) u120 120),Z7607,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5119 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5614 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z649,Z4436,Z7778,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5235 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨Z3446,Z7047,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7223,(R u1 Z40 1)⟩,⟨Z917,(R Z4922 u91 91),Z917,Z917⟩,⟨Z1777,Z5385,Z1777,Z1777⟩,⟨(R u116 Z2590 116),Z6720,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,Z7497,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z5057 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,(R (R Z5500 u91 91) u120 120),Z1974,Z1974⟩,⟨Z2828,Z6823,Z2828,Z2828⟩⟩,⟨⟨(R Z487 u76 76),(R Z4244 u120 120),Z7660,(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5142 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,(R Z5647 u120 120),Z2185,Z2185⟩,⟨(R u127 Z3255 127),Z6918,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4501 u100 100) u120 120),Z7823,(R u80 Z693 80)⟩,⟨Z1574,(R Z5256 u100 100),Z1574,Z1574⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5783 u120 120),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3506,Z7097,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7258,Z88⟩,⟨Z972,(R (R Z4954 u91 91) u100 100),Z972,Z972⟩,⟨Z1827,Z5413,Z1827,Z1827⟩,⟨(R u116 Z2642 116),Z6741,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4074 u100 100),Z7526,(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R Z5076 u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),(R (R Z5529 u100 100) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z6845,Z2888,Z2888⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4306,Z7699,(R (R Z544 u76 76) u91 91)⟩,⟨Z1396,(R Z5163 u84 84),Z1396,Z1396⟩,⟨Z2223,(R (R Z5669 u100 100) u120 120),Z2223,Z2223⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z746 71),Z4548,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1638 80),(R Z5300 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2427 u63 63),Z5826,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3546,Z7131,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3783,Z7283,(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z4992 u100 100),Z1046,Z1046⟩,⟨Z1899,(R (R Z5444 u91 91) u100 100),Z1899,Z1899⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6760,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4138 u84 84),Z7572,(R u71 Z366 71)⟩,⟨Z1207,(R (R Z5094 u84 84) u91 91),Z1207,Z1207⟩,⟨(R Z2054 u48 48),(R Z5589 u100 100),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2962 121),Z6871,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4356 u91 91),Z7744,Z599⟩,⟨(R u12 Z1413 12),Z5198,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2244,(R (R Z5699 u100 100) u120 120),Z2244,Z2244⟩,⟨Z3382,Z7017,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5336,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z5998,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3594,Z7160,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3609,Z7169,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4640 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1713,Z5343,Z1713,Z1713⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6018,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3801,Z7314,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1058,(R Z4998 u100 100),Z1058,Z1058⟩,⟨Z1921,(R (R Z5450 u91 91) u100 100),Z1921,Z1921⟩,⟨Z2719,Z6773,Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4152 u84 84),Z7588,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5100 u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,(R (R Z5595 u100 100) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6880,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,(R Z4376 u100 100),Z7750,Z621⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5210 u91 91) u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u12 Z2252 12),Z5708,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7207,(R u65 Z29 65)⟩,⟨Z899,(R (R Z4909 u84 84) u100 100),Z899,Z899⟩,⟨(R Z1761 u100 100),Z5369,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z271,Z3839,Z7372,Z271⟩,⟨Z1103,Z5027,Z1103,Z1103⟩,⟨Z1960,(R Z5473 u91 91),Z1960,Z1960⟩,⟨(R Z2770 u125 125),Z6808,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4194 u91 91),Z7618,(R u12 Z452 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5127 u84 84) u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5621,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6901,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4462,Z7787,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5243,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2325,Z5755,Z2325,Z2325⟩,⟨Z3455,Z7061,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7234,(R u65 Z62 65)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨Z1805,Z5392,Z1805,Z1805⟩,⟨Z2605,Z6726,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),(R Z3903 u84 84),Z7511,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5062 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z5509 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),Z6831,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z492 u76 76),Z4262,Z7673,(R Z492 u76 76)⟩,⟨Z1352,(R Z5148 u84 84),Z1352,Z1352⟩,⟨Z2194,(R Z5655 u100 100),Z2194,Z2194⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6924,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4508 u100 100),Z7834,(R u7 Z719 7)⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5793 u120 120),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3517,Z7103,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,(R (R Z4963 u91 91) u120 120),Z981,Z981⟩,⟨(R Z1839 u52 52),(R Z5427 u91 91),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2647 116),Z6748,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4088,Z7541,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5082 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5549,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6857,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4324 u91 91) u100 100),Z7712,(R u12 Z555 12)⟩,⟨Z1401,(R Z5170 u84 84),Z1401,Z1401⟩,⟨Z2232,(R Z5676 u100 100),Z2232,Z2232⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z4576,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R u1 Z1663 1),(R Z5310 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z5853,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3566,Z7141,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7177,(R u1 Z17 1)⟩,⟨Z864,(R Z4700 u120 120),Z864,Z864⟩,⟨Z1729,(R Z5349 u120 120),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6146,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,Z7329,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z5003,Z1073,Z1073⟩,⟨Z1925,(R Z5455 u91 91),Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z6794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u84 84),Z7592,(R u65 Z415 65)⟩,⟨Z1235,(R Z5110 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z5604,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,Z4392,Z7756,Z631⟩,⟨Z1447,(R Z5216 u91 91),Z1447,Z1447⟩,⟨(R u12 Z2262 12),Z5715,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3428,Z7040,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7211,(R u65 Z33 65)⟩,⟨Z910,(R Z4913 u84 84),Z910,Z910⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6642,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3858,Z7385,Z293⟩,⟨Z1114,(R Z5044 u120 120),Z1114,Z1114⟩,⟨Z1965,(R (R Z5478 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u126 Z2807 126),Z6812,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z472,Z4214,Z7633,Z472⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5132 u84 84) u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2166,Z5628,Z2166,Z2166⟩,⟨(R u116 Z3117 116),Z6906,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4474 u100 100),Z7804,(R u80 Z679 80)⟩,⟨(R Z1499 u125 125),(R Z5248 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z5759,Z2336,Z2336⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7244,(R u65 Z66 65)⟩,⟨Z956,(R Z4940 u100 100),Z956,Z956⟩,⟨(R Z1816 u100 100),Z5404,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2629,Z6734,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),(R Z4051 u84 84),Z7515,(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5067 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z5521 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),Z6835,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u12 Z499 12),Z4276,Z7688,(R u12 Z499 12)⟩,⟨Z1363,(R (R Z5154 u84 84) u120 120),Z1363,Z1363⟩,⟨Z2210,(R (R Z5660 u100 100) u120 120),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6955,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4520,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),Z5279,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2394 126),(R Z5804 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z7114,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7274,Z141⟩,⟨(R Z992 u52 52),Z4977,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1876,(R Z5433 u91 91),Z1876,Z1876⟩,⟨Z2655,Z6753,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),(R Z4112 u120 120),Z7548,(R u7 Z341 7)⟩,⟨Z1184,(R Z5086 u84 84),Z1184,Z1184⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z6863,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4334 u91 91),Z7719,(R u12 Z562 12)⟩,⟨Z1405,(R (R Z5184 u84 84) u120 120),Z1405,Z1405⟩,⟨Z2236,(R Z5682 u100 100),Z2236,Z2236⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),Z4590,(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1680,(R Z5318 u91 91),Z1680,Z1680⟩,⟨(R u127 Z2443 127),Z5864,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3572,Z7148,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7182,(R u65 Z21 65)⟩,⟨Z877,Z4716,Z877,Z877⟩,⟨Z1744,(R Z5354 u100 100),Z1744,Z1744⟩,⟨(R u57 Z2522 57),Z6270,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,Z7337,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5462 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z424 65),(R Z4174 u84 84),Z7599,(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5115 u84 84) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5611,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),Z6892,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z644,(R Z4424 u100 100),Z7765,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5224,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2280 112),Z5723,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3441,Z7044,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7220,(R u1 Z37 1)⟩,⟨(R Z914 u84 84),(R (R Z4918 u84 84) u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1771,Z5380,Z1771,Z1771⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6714,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3862,Z7491,Z297⟩,⟨(R Z1123 u94 94),(R Z5051 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,(R (R Z5485 u91 91) u120 120),Z1971,Z1971⟩,⟨(R Z2821 u120 120),Z6819,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z484,Z4224,Z7647,Z484⟩,⟨Z1328,(R (R Z5136 u84 84) u100 100),Z1328,Z1328⟩,⟨Z2177,(R Z5640 u120 120),Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z685,(R Z4492 u100 100),Z7818,Z685⟩,⟨Z1559,(R Z5253 u100 100),Z1559,Z1559⟩,⟨(R Z2345 u125 125),(R Z5765 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,Z7090,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7252,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4949 u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1822,(R Z5409 u120 120),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z6738,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4060,Z7522,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5071 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R Z5526 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),Z6842,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4300,Z7693,(R (R Z540 u76 76) u91 91)⟩,⟨Z1367,(R Z5160 u84 84),Z1367,Z1367⟩,⟨Z2217,(R Z5666 u100 100),Z2217,Z2217⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4540,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1611,Z5283,Z1611,Z1611⟩,⟨(R Z2423 u48 48),(R Z5811 u120 120),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3531,Z7123,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3778,Z7279,(R u12 Z159 12)⟩,⟨Z1023,(R Z4988 u120 120),Z1023,Z1023⟩,⟨Z1894,(R (R Z5440 u91 91) u120 120),Z1894,Z1894⟩,⟨Z2665,Z6757,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4131 u84 84) u91 91),Z7563,(R u71 Z363 71)⟩,⟨Z1200,(R (R Z5091 u84 84) u91 91),Z1200,Z1200⟩,⟨Z2049,(R Z5584 u120 120),Z2049,Z2049⟩,⟨(R u121 Z2956 121),Z6868,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4348 u91 91),Z7741,(R u12 Z570 12)⟩,⟨(R u12 Z1410 12),(R (R Z5190 u84 84) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2240,(R Z5694 u100 100),Z2240,Z2240⟩,⟨Z3376,Z7010,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4608,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5324 u91 91) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2482 112),Z5962,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,Z7155,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7202,(R u65 Z25 65)⟩,⟨Z885,(R Z4905 u84 84),Z885,Z885⟩,⟨Z1757,(R Z5359 u100 100),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6506,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3830,Z7356,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),Z5019,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1955,(R Z5468 u91 91),Z1955,Z1955⟩,⟨Z2761,Z6802,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4179 u84 84) u120 120),Z7608,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5121 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5615,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6896,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z650,Z4438,Z7782,Z650⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨Z2313,Z5745,Z2313,Z2313⟩,⟨Z3447,Z7048,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7227,(R u1 Z41 1)⟩,⟨Z922,(R Z4925 u100 100),Z922,Z922⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨Z2596,Z6721,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z3868,Z7501,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R (R Z5058 u84 84) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,(R Z5501 u91 91),Z1975,Z1975⟩,⟨Z2832,Z6824,Z2832,Z2832⟩⟩,⟨⟨(R Z488 u76 76),Z4246,Z7661,(R Z488 u76 76)⟩,⟨(R Z1340 u94 94),(R Z5143 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2186,Z5648,Z2186,Z2186⟩,⟨(R u127 Z3257 127),Z6919,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R (R Z4502 u100 100) u120 120),Z7824,Z696⟩,⟨(R Z1577 u63 63),Z5258,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2380 126),Z5784,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3508,Z7099,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7259,(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z4956 u91 91),Z973,Z973⟩,⟨Z1829,(R Z5415 u120 120),Z1829,Z1829⟩,⟨(R u116 Z2643 116),Z6742,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4076 u100 100),Z7527,(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5077 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5530 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6849,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u12 Z548 12),Z4308,Z7705,(R u12 Z548 12)⟩,⟨(R u12 Z1397 12),(R Z5166 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2224,(R Z5670 u100 100),Z2224,Z2224⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4554,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1640 80),Z5301,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u112 Z2428 112),Z5830,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3547,Z7132,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3784,Z7289,(R (R Z189 u76 76) u100 100)⟩,⟨Z1047,(R Z4993 u100 100),Z1047,Z1047⟩,⟨Z1905,(R (R Z5445 u91 91) u100 100),Z1905,Z1905⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z6767,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4142 u84 84) u100 100),Z7578,(R u71 Z367 71)⟩,⟨Z1210,(R (R Z5096 u84 84) u91 91),Z1210,Z1210⟩,⟨(R Z2055 u48 48),(R Z5590 u100 100),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2963 121),Z6873,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z603,(R (R Z4358 u91 91) u120 120),Z7745,Z603⟩,⟨(R u12 Z1414 12),Z5199,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2245,(R Z5700 u100 100),Z2245,Z2245⟩,⟨Z3384,Z7018,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5337 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6002,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3595,Z7162,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39291 ok39291)
