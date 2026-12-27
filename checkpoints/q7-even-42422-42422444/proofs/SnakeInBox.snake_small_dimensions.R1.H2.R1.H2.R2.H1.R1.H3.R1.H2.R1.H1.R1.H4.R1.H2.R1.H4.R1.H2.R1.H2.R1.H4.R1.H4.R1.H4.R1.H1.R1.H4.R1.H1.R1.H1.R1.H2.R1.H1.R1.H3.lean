import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s12599 : Store4 := (node (node (node (node (node (lf 155653) (lf 12027736542807803314182) (lf 819740904289386524) (lf 16844931094)) (node (lf 7822230218758660702340) (lf 52232909840411) (lf 1008905279020466228) (lf 138000521216048)) (node (lf 11879637129) (lf 8855504637150434525356) (lf 109959619084352) (lf 84669375234074)) (node (lf 31339772698647) (lf 3178761) (lf 1035953267077333092) (lf 31339772698647))) (node (node (lf 1409392645) (lf 58829979623499) (lf 117657945423936) (lf 137999044952090)) (node (lf 981886983818403986) (lf 12913288357932669026334) (lf 963870381587300406) (lf 138001863524420)) (node (lf 128654404575394) (lf 2056419) (lf 1053965465221333056) (lf 104459913445438)) (node (lf 16711622839) (lf 3293463) (lf 1103472077786349576) (lf 16711622839))) (node (node (lf 9740205138888510980100) (lf 14430150867) (lf 131951596912752) (lf 137999715909668)) (node (lf 6375596055) (lf 1099008066820260036) (lf 1008906380545622070) (lf 7010429355525432049672)) (node (lf 8707709974640019669132) (lf 66527500640313) (lf 131949851967552) (lf 7382745158)) (node (lf 12685107357) (lf 3440955) (lf 137998104707084) (lf 12685107357))) (node (node (lf 2214731789) (lf 52232641372183) (lf 918828890439909420) (lf 1130500274902138922)) (node (lf 1351717) (lf 66527500755017) (lf 102263037624378) (lf 76972794036236)) (node (lf 3959857203) (lf 8523735103) (lf 1035945570495938646) (lf 3959857203)) (node (lf 35737953509409) (lf 3424613) (lf 1130494775867523092) (lf 35737953509409)))) (node (node (node (lf 77978150488493595035746308) (lf 57729259987013) (lf 85772108546076) (lf 1130491477735243802)) (node (lf 101715631349909) (lf 137453719216282) (lf 98964502741044) (lf 138001057923128)) (node (lf 12416491657) (lf 69826438324327) (lf 1008922871206674496) (lf 87967910264864)) (node (lf 9076653869361651925158) (lf 3178765) (lf 9150666050922397696102) (lf 9076653869361651925158))) (node (node (lf 10000343173) (lf 13758931085) (lf 126454038577216) (lf 1130500274231050272)) (node (lf 88521223397525) (lf 15101296800) (lf 1035927976698970166) (lf 16442523718)) (node (lf 1417261) (lf 1728691) (lf 1053967664244621376) (lf 104460584566846)) (node (lf 136901614280857) (lf 3227943) (lf 1130496974085505032) (lf 136901614280857))) (node (node (lf 221195) (lf 1744981) (lf 8633886968994110799916) (lf 1130500274633703462)) (node (lf 123705863938201) (lf 61029942616103) (lf 9150620988537844842550) (lf 855758700689211400)) (node (lf 4228259887) (lf 16712106168) (lf 8486529204579442917448) (lf 7382827102)) (node (lf 69823350956091) (lf 3195211) (lf 1130496974353940492) (lf 69823350956091))) (node (node (lf 3288604689) (lf 16510542034) (lf 1008900882987483180) (lf 138000118366250)) (node (lf 125906229436549) (lf 66528037642313) (lf 8634058113476532584506) (lf 81370840547348)) (node (lf 12550824099) (lf 1040497) (lf 8855473103149164445786) (lf 12550824099)) (node (lf 46734412161093) (lf 3482023) (lf 1130507970007253012) (lf 46734412161093)))) (node (node (node (lf 1335443) (lf 57729259986953) (lf 98966248079412) (lf 1130500273828397082)) (node (lf 1269787) (lf 15101305045) (lf 837769590544482358) (lf 138001460543550)) (node (lf 1400875) (lf 1666396739890462770) (lf 1035945568885194816) (lf 855775196047982630)) (node (lf 1515577) (lf 3244303) (lf 1117021358905032810) (lf 1515577))) (node (node (lf 11074183301) (lf 15101173961) (lf 109961364357192) (lf 137999447605280)) (node (lf 103914654638229) (lf 15504023779) (lf 8265042165009354391606) (lf 16845094986)) (node (lf 26941055082509) (lf 2007221) (lf 1053968763756265536) (lf 104460987465790)) (node (lf 1414164371814629402) (lf 3195179) (lf 1130507969201946632) (lf 1414164371814629402))) (node (node (lf 81000834017446539126980612) (lf 1098999269653364932) (lf 819749698637578284) (lf 137999849930790)) (node (lf 1335331) (lf 135255434215590) (lf 1053942376819408950) (lf 882780298453483528)) (node (lf 7449468967) (lf 2056429) (lf 9150620998433449492552) (lf 7449468967)) (node (lf 12819316918) (lf 3342681) (lf 134699570216972) (lf 12819316918))) (node (node (lf 1812127763) (lf 66526963769431) (lf 819754092523339828) (lf 134701583761450)) (node (lf 10847144912193109417990) (lf 16175177963) (lf 1026922978078392378) (lf 104459913379862)) (node (lf 1387137825643986964) (lf 991329) (lf 1080983765792981082) (lf 1387137825643986964)) (node (lf 125907571876035) (lf 3252619) (lf 137999446966294) (lf 125907571876035)))) (node (node (node (lf 872488965) (lf 57730333745161) (lf 102264782454842) (lf 137999044624410)) (node (lf 102814874558611) (lf 14832738461) (lf 8412553067204515938358) (lf 138001460871230)) (node (lf 90068884478223274941366282) (lf 2056439) (lf 1117012562409111616) (lf 91266847850534)) (node (lf 66524816023605) (lf 3195157) (lf 1130484879457419272) (lf 66524816023605))) (node (node (lf 188423) (lf 1728595) (lf 119856969007194) (lf 1130504672546062372)) (node (lf 4228128799) (lf 57731139018789) (lf 9150548930943806783542) (lf 16845176926)) (node (lf 6936768500368374268044) (lf 16712130791) (lf 1080992560946430016) (lf 6979928134)) (node (lf 9224218816401005428890) (lf 3473717) (lf 137997836861448) (lf 9224218816401005428890))) (node (node (lf 112161729912964) (lf 1098999269653250196) (lf 837764097147093036) (lf 134701315325990)) (node (lf 11208532131) (lf 66527500755045) (lf 1008908577555349562) (lf 74773770584072)) (node (lf 11216124835161333678096) (lf 1941725) (lf 963886876946251860) (lf 11216124835161333678096)) (node (lf 35738356228145) (lf 3277151) (lf 134699570495500) (lf 35738356228145))) (node (node (lf 117108525670547) (lf 12691792317210438565960) (lf 837768491032854580) (lf 1130507971886301232)) (node (lf 11879637157) (lf 16175177933) (lf 8855491099955487916090) (lf 6980042774)) (node (lf 9002857884217955877012) (lf 794689) (lf 1080987064327864416) (lf 9002857884217955877012)) (node (lf 117111747289221) (lf 3383707) (lf 138000520839190) (lf 117111747289221))))) (node (node (node (node (lf 286725) (lf 12027736550504384708614) (lf 963856092365504540) (lf 16845045782)) (node (lf 10256632915856606773254) (lf 1558297154224275530) (lf 1035926877187342388) (lf 138000521297968)) (node (lf 12416508041) (lf 62129856929895) (lf 1008918473160097856) (lf 84669375381530)) (node (lf 65424767508503) (lf 3211529) (lf 9150666049822886068324) (lf 65424767508503))) (node (node (lf 2483134469) (lf 58829979607107) (lf 119856968712256) (lf 1130493677161185312)) (node (lf 119859250946194) (lf 12913288357382577635358) (lf 981884780365217846) (lf 16844931142)) (node (lf 128655344107691) (lf 2056403) (lf 1080987063388209216) (lf 104460584534078)) (node (lf 136901614297241) (lf 3195163) (lf 1130493675550572552) (lf 136901614297241))) (node (node (lf 9740205138888510980100) (lf 14698586323) (lf 136349643423864) (lf 134701181108260)) (node (lf 6375858207) (lf 1099008066820260004) (lf 8634103147273783115830) (lf 855758700152012808)) (node (lf 8707709976289488437388) (lf 16712122612) (lf 136347898544192) (lf 6308954186)) (node (lf 12684992669) (lf 3350935) (lf 1130488178260787212) (lf 12684992669))) (node (node (lf 3288473613) (lf 1761490) (lf 963864886713696300) (lf 1130504672948715562)) (node (lf 55528894341157) (lf 66528037642341) (lf 963872583295090746) (lf 81370839957524)) (node (lf 3959873587) (lf 8523604031) (lf 1080981566769725526) (lf 3959873587)) (node (lf 5033746499) (lf 3457381) (lf 1130496974890811412) (lf 5033746499)))) (node (node (node (lf 1204357) (lf 40136939708425) (lf 94568201060396) (lf 1130493676758532122)) (node (lf 101715094446217) (lf 1126020867820241050) (lf 1008905281033994292) (lf 138001058086968)) (node (lf 12416589961) (lf 62129856913457) (lf 1080980466318344256) (lf 87967910314016)) (node (lf 1107989974287311026) (lf 3293453) (lf 1080990362862747750) (lf 1107989974287311026))) (node (node (lf 13221568645) (lf 1062970472097415308) (lf 131951596798016) (lf 1130504672277626912)) (node (lf 88521223397517) (lf 6913040483) (lf 1053942375476887606) (lf 16845176902)) (node (lf 26941055131685) (lf 2040053) (lf 1080989262411497536) (lf 104459913592894)) (node (lf 16711622809) (lf 3260711) (lf 1130500272620437512) (lf 16711622809))) (node (node (lf 352267) (lf 1531272257522516036) (lf 6863008545114027376684) (lf 1130504672680280102)) (node (lf 10805805208) (lf 57731273252903) (lf 1035927978309894198) (lf 855758701897170952)) (node (lf 4228243499) (lf 2056427) (lf 8855464086054305038408) (lf 4228243499)) (node (lf 69823350956087) (lf 3457357) (lf 1130500272888872972) (lf 69823350956087))) (node (node (lf 1204243) (lf 53332287348821) (lf 8486529189186280128556) (lf 138000118399018)) (node (lf 8412526040113556504708) (lf 61030076604459) (lf 9150566947541339553850) (lf 91264163037206)) (node (lf 12550824083) (lf 1040481) (lf 1035947769519194202) (lf 12550824083)) (node (lf 55531042054213) (lf 3359091) (lf 137998642003988) (lf 55531042054213)))) (node (node (node (lf 1597587) (lf 57730333745221) (lf 837769596450062390) (lf 1130504671874973722)) (node (lf 50029725442067) (lf 15101304989) (lf 7527109351664846848054) (lf 138001460576318)) (node (lf 32438747504683) (lf 2023669) (lf 1117010363385823296) (lf 91265371258918)) (node (lf 35737953558581) (lf 3260687) (lf 1117024657439916144) (lf 35737953558581))) (node (node (lf 13221666949) (lf 16174915785) (lf 112160387612748) (lf 1130494776941264932)) (node (lf 8117414157133615939732) (lf 15369789635) (lf 918834387998048310) (lf 16845176906)) (node (lf 97318390292645) (lf 7986798679) (lf 1080990361923141696) (lf 107758045675588)) (node (lf 1414164371814563866) (lf 3178801) (lf 1103489669972656136) (lf 1414164371814563866))) (node (node (lf 112711552966797) (lf 1098999269653364884) (lf 837764092986343468) (lf 137999849963558)) (node (lf 2617548835) (lf 135255434215590) (lf 1080963974583681078) (lf 882780299661443080)) (node (lf 7449600047) (lf 2056413) (lf 9150666034429723279432) (lf 7449600047)) (node (lf 1564858) (lf 3359067) (lf 137998105133068) (lf 1564858))) (node (node (lf 10403094675) (lf 66526426882121) (lf 8486322028001467220020) (lf 138000118644778)) (node (lf 88859811120685952352403462) (lf 15906726093) (lf 8634112156672061128762) (lf 104460584468502)) (node (lf 1387139475112755220) (lf 991297) (lf 1117012562812010586) (lf 1387139475112755220)) (node (lf 117111747322053) (lf 3449251) (lf 137999715434518) (lf 117111747322053)))) (node (node (node (lf 1409359877) (lf 13490495625) (lf 102264782962746) (lf 137999044657178)) (node (lf 120409073885339) (lf 53332690034775) (lf 8486340043499488362550) (lf 134703328313412)) (node (lf 90068884532267569981440010) (lf 2023651) (lf 119855223881792) (lf 882809985267433534)) (node (lf 1405158271937331252) (lf 3162391) (lf 137997836271624) (lf 1405158271937331252))) (node (node (lf 319495) (lf 5839167571) (lf 123155503890528) (lf 1130507971080994852)) (node (lf 4228112411) (lf 1603338648727339076) (lf 963870384271835190) (lf 16845226078)) (node (lf 8707709976289488486564) (lf 16712130775) (lf 1117021358502264896) (lf 6980042822)) (node (lf 9224227823600260169882) (lf 3424567) (lf 134699302060040) (lf 9224227823600260169882))) (node (node (lf 112161730035853) (lf 52232775721031) (lf 981879282807078956) (lf 137999850209318)) (node (lf 11476967587) (lf 57731273498697) (lf 1026922976333267002) (lf 74773770616840)) (node (lf 16174686381) (lf 1941693) (lf 1008922873220038740) (lf 16174686381)) (node (lf 35738356228129) (lf 3318163) (lf 137998105427980) (lf 35738356228129))) (node (node (lf 99516339658901) (lf 12691900407449987498068) (lf 8043618184630142189620) (lf 138000521019440)) (node (lf 12416508069) (lf 16175177901) (lf 1053944575842664506) (lf 7382695958)) (node (lf 1499191) (lf 3195139) (lf 1117015861346893920) (lf 1499191)) (node (lf 125907840311429) (lf 94562295316487) (lf 138001057775638) (lf 125907840311429))))) (node (node (node (node (lf 286739) (lf 1646665) (lf 1026906487148806172) (lf 16845094934)) (node (lf 10256777031044682629126) (lf 1558295504352788506) (lf 1053941275965259828) (lf 138000521347120)) (node (lf 12416589989) (lf 69826572574827) (lf 112158642372672) (lf 855771897110446112)) (node (lf 34638307581975) (lf 3293449) (lf 1080989263351119972) (lf 34638307581975))) (node (node (lf 2483200005) (lf 12175328519691862294538) (lf 123155503644736) (lf 1130494776672829472)) (node (lf 1286173) (lf 1843297) (lf 1008906378532094006) (lf 16442392646)) (node (lf 1053944578930204834) (lf 2056371) (lf 1117015860944044096) (lf 104460987187262)) (node (lf 12416622745) (lf 3178785) (lf 1103473177297993736) (lf 12416622745))) (node (node (lf 109961364447364) (lf 14295916739) (lf 6715425585324827770924) (lf 137999716040740)) (node (lf 53330676293661) (lf 1099008066820014244) (lf 1026920779055136822) (lf 693629116385280008)) (node (lf 3288719403) (lf 136905708437688) (lf 8486484168583169130568) (lf 6980042826)) (node (lf 1564735) (lf 3211591) (lf 1130493675819008012) (lf 1564735))) (node (node (lf 2214731785) (lf 16510542034) (lf 9150566939844758159404) (lf 1130507971483648042)) (node (lf 125906229436579) (lf 62129454227529) (lf 8412697184591615311930) (lf 855765297758978068)) (node (lf 3959840787) (lf 69826438225983) (lf 1008926171754922074) (lf 3959840787)) (node (lf 124258908405955) (lf 3457387) (lf 1130500273425743892) (lf 124258908405955)))) (node (node (node (lf 1335429) (lf 57730333745223) (lf 94568201568300) (lf 1130494776270176282)) (node (lf 101715631349897) (lf 14832853205) (lf 9150620987438333214772) (lf 134702523285560)) (node (lf 96768164659336) (lf 7584210993) (lf 116556688949312) (lf 855775193363628070)) (node (lf 1107986675685277862) (lf 3162383) (lf 1117019159881777254) (lf 1107986675685277862))) (node (node (lf 10000375941) (lf 1974473) (lf 136349643374656) (lf 1130507970812559392)) (node (lf 86322065875085) (lf 7181475939) (lf 100064014368822) (lf 16442572870)) (node (lf 26941055131661) (lf 2007269) (lf 1117018059967332416) (lf 104460584681534)) (node (lf 1116994424628740248) (lf 3309863) (lf 1103483072902791176) (lf 1116994424628740248))) (node (node (lf 614411) (lf 117112149942421) (lf 819749694476828716) (lf 1130507971215212582)) (node (lf 123156108116120) (lf 61029808136231) (lf 8855491097756464660534) (lf 855758702299824136)) (node (lf 7449468971) (lf 2056411) (lf 9150611991234194735176) (lf 7449468971)) (node (lf 69823216705591) (lf 3490133) (lf 1130504670935449612) (lf 69823216705591))) (node (node (lf 1543675923) (lf 48934106603593) (lf 8855491092258906521644) (lf 138000118513706)) (node (lf 10846928735012479320070) (lf 1630363545429098570) (lf 981886981804605498) (lf 104458302767126)) (node (lf 31339638464533) (lf 1040449) (lf 8855491117547673960538) (lf 31339638464533)) (node (lf 55531042086981) (lf 3424627) (lf 137998642298900) (lf 55531042086981)))) (node (node (node (lf 1597603) (lf 48933166948361) (lf 100065759199286) (lf 1130507970409906202)) (node (lf 85232590957989897477251082) (lf 14832804045) (lf 7896044233139708969014) (lf 138001460740158)) (node (lf 58827831877675) (lf 2056437) (lf 117656200593472) (lf 91265773912102)) (node (lf 66524279136309) (lf 3293455) (lf 1103458883646619656) (lf 66524279136309))) (node (node (lf 13221798021) (lf 16175079625) (lf 116558434123860) (lf 1130496975964553252)) (node (lf 8117414157133615890572) (lf 15369789603) (lf 8043744286519220420662) (lf 16845226058)) (node (lf 97318390292621) (lf 7986798647) (lf 1117019159478976576) (lf 107759119417412)) (node (lf 9224227824150620029098) (lf 3375413) (lf 134699301781512) (lf 9224227824150620029098))) (node (node (lf 94568470126724) (lf 1098995421161226388) (lf 8043618180232095678508) (lf 137999850078246)) (node (lf 2885984291) (lf 135255434215590) (lf 963872580610555962) (lf 882780300735184904)) (node (lf 11215908654132681342992) (lf 2056381) (lf 1117002667207360584) (lf 11215908654132681342992)) (node (lf 1564854) (lf 3440987) (lf 137998105247756) (lf 1564854))) (node (node (lf 1220629) (lf 66526963769417) (lf 8633895980591412068404) (lf 138000118693930)) (node (lf 15503646887) (lf 15906726061) (lf 8855473085556978401338) (lf 6979895318)) (node (lf 9002857885867424759972) (lf 925793) (lf 1026943868799320160) (lf 9002857885867424759972)) (node (lf 125908377215173) (lf 3187075) (lf 137999849668630) (lf 125908377215173)))) (node (node (node (lf 2483101701) (lf 13490487432) (lf 109961363914816) (lf 137999044821018)) (node (lf 119857237680274) (lf 69825498701915) (lf 8633913996089433210934) (lf 134703328460868)) (node (lf 102815948431523) (lf 2023635) (lf 1026943867054456896) (lf 882809986475393086)) (node (lf 12416639157) (lf 3227927) (lf 1130488177992351752) (lf 12416639157))) (node (node (lf 581639) (lf 6107603027) (lf 125354527146084) (lf 134701180829732)) (node (lf 6375596059) (lf 1603336999258325028) (lf 8486484158687564480566) (lf 16442572904)) (node (lf 8707655931444491223180) (lf 16712130743) (lf 128651317035072) (lf 7382696006)) (node (lf 12685107381) (lf 3178809) (lf 134699302109192) (lf 12685107381))) (node (node (lf 9961448981879765155846) (lf 52232775720983) (lf 1053936877918748716) (lf 134701315375142)) (node (lf 11476983971) (lf 66528037642343) (lf 1035930175722225722) (lf 74773770731528)) (node (lf 16107577516) (lf 1126034063100707004) (lf 1080980467258097748) (lf 16107577516)) (node (lf 35738356162593) (lf 3514795) (lf 137998641578004) (lf 35738356162593))) (node (node (lf 99516339626117) (lf 12691900403601495457864) (lf 8633913994989921583156) (lf 138000521052208)) (node (lf 11208532105) (lf 15906676941) (lf 1080966173606936634) (lf 855768597501820954)) (node (lf 34638441930791) (lf 3293443) (lf 8855473108646722584676) (lf 34638441930791)) (node (lf 7822338331541218279556) (lf 100059853537291) (lf 138001460477974) (lf 7822338331541218279556))))) (node (node (node (node (lf 548883) (lf 48933166964805) (lf 1035913686403563548) (lf 16845226006)) (node (lf 88520954912905) (lf 137453719216338) (lf 1116991671687970868) (lf 1130507972423172152)) (node (lf 11879620745) (lf 69826572574823) (lf 963886874261880896) (lf 87967910117408)) (node (lf 93696104730989123407855654) (lf 3326217) (lf 1117018060370149476) (lf 93696104730989123407855654))) (node (node (lf 9463472261) (lf 182524098199620) (lf 125354526933056) (lf 1130496975696117792)) (node (lf 18143888187405) (lf 53332690018337) (lf 1026920777310011446) (lf 16845094982)) (node (lf 128655344099490) (lf 1859763) (lf 123153758814272) (lf 104459510825022)) (node (lf 16711622837) (lf 3162407) (lf 1103475376321282056) (lf 16711622837))) (node (node (lf 106507) (lf 14295916691) (lf 8043591158634331406380) (lf 1130496976098770982)) (node (lf 10625612834976808796176) (lf 61029942616135) (lf 8634112154473037873206) (lf 7231979435594699227144)) (node (lf 3288719399) (lf 136905708437688) (lf 1008916276150272072) (lf 6980091992)) (node (lf 35738356244535) (lf 3227975) (lf 1130494775330652172) (lf 35738356244535))) (node (node (lf 3288473609) (lf 2015447) (lf 981879285223211052) (lf 134701583482922)) (node (lf 15369347237) (lf 66527500738633) (lf 8486484160886587736122) (lf 81370840350740)) (node (lf 12550840499) (lf 1040505) (lf 8634112174264247173210) (lf 12550840499)) (node (lf 1613893) (lf 3285391) (lf 1130504671472320532) (lf 1613893)))) (node (node (node (lf 1597573) (lf 48933166964745) (lf 98966247571508) (lf 1130496975293464602)) (node (lf 101165808427156) (lf 14832853149) (lf 9150639001836842729524) (lf 138001058218040)) (node (lf 101166211170440) (lf 16175169712) (lf 1008923970718318656) (lf 855775195645329446)) (node (lf 1107989974220161190) (lf 3211535) (lf 1080992561886003306) (lf 1107989974220161190))) (node (node (lf 13221601413) (lf 1974497) (lf 10201579584) (lf 137999447310368)) (node (lf 88521223348365) (lf 7181492323) (lf 7896107283534492270646) (lf 16845226054)) (node (lf 24741897609229) (lf 2007253) (lf 125352782102592) (lf 104460584730686)) (node (lf 34638576050203) (lf 3162411) (lf 1130504670667014152) (lf 34638576050203))) (node (node (lf 80999653353768227677749252) (lf 121510330671253) (lf 8633895976193365557292) (lf 134701315047462)) (node (lf 15033704600) (lf 16510673122) (lf 9150639002936354357302) (lf 855758702970912776)) (node (lf 4228243495) (lf 2056379) (lf 8855473093253559795784) (lf 4228243495)) (node (lf 69823216705567) (lf 3178841) (lf 1130507969470382092) (lf 69823216705567))) (node (node (lf 1812111379) (lf 53332287348809) (lf 1053936879261270060) (lf 138000118562858)) (node (lf 10847144907794593103878) (lf 137454793089250) (lf 8634103149472806371386) (lf 104459510726678)) (node (lf 1387139475112869924) (lf 991345) (lf 1053962168028708954) (lf 1387139475112869924)) (node (lf 117111478853827) (lf 3506547) (lf 137999044263958) (lf 117111478853827)))) (node (node (node (lf 106663500726404) (lf 57729259970569) (lf 100065759707190) (lf 1130511268944838682)) (node (lf 85232590957989897410068490) (lf 14832803997) (lf 8043618185729653817398) (lf 138001460822078)) (node (lf 90067113590792198824411146) (lf 2007267) (lf 1008926169741606976) (lf 91266445197350)) (node (lf 66524816023607) (lf 3178773) (lf 1130480481410842632) (lf 66524816023607))) (node (node (lf 73735) (lf 131956429390024) (lf 117657945751638) (lf 1130500274499485732)) (node (lf 2214846487) (lf 1876069) (lf 8265105215404137693238) (lf 16442523736)) (node (lf 95119232770189) (lf 7986667575) (lf 126452293746752) (lf 107759119564868)) (node (lf 9224227824150620029082) (lf 3424565) (lf 137997836697608) (lf 9224227824150620029082))) (node (node (lf 112160656171140) (lf 9003002017000365523092) (lf 8633913990591875072044) (lf 137999850127398)) (node (lf 2886000675) (lf 62129454243941) (lf 981886979388473402) (lf 74772696842248)) (node (lf 11216124826914795126800) (lf 2007277) (lf 1008918475173527628) (lf 11216124826914795126800)) (node (lf 12819316918) (lf 3473755) (lf 137998105296908) (lf 12819316918))) (node (node (lf 10182836931262867980292) (lf 103972048137830297584173128) (lf 819754096684089396) (lf 1130504673351368752)) (node (lf 126456052375714) (lf 16175177957) (lf 1035930177333149754) (lf 7382548502)) (node (lf 9002857885867424759956) (lf 925761) (lf 1053965466563592288) (lf 9002857885867424759956)) (node (lf 125907571875973) (lf 3219847) (lf 138000118136854) (lf 125907571875973)))) (node (node (node (lf 4630585349) (lf 50032947060803) (lf 116558433779776) (lf 137999044902938)) (node (lf 119859250954395) (lf 69825364451415) (lf 918834384642506806) (lf 134703328591940)) (node (lf 129205167022243) (lf 2023603) (lf 1035951066443415616) (lf 104459510792254)) (node (lf 136901614297269) (lf 3277079) (lf 1130491476527284232) (lf 136901614297269))) (node (node (lf 1188959098322862084) (lf 6107619411) (lf 126454038773862) (lf 137999715745828)) (node (lf 4228112407) (lf 1603338648727093284) (lf 981884782781349942) (lf 16845226088)) (node (lf 8707709976289488486540) (lf 2039929) (lf 1117024657037197376) (lf 6980091974)) (node (lf 12685107373) (lf 3359035) (lf 137997836992520) (lf 12685107373))) (node (node (lf 1140957193) (lf 48934106488855) (lf 94566456229932) (lf 137999850258470)) (node (lf 8338730055520019054755) (lf 62129454243913) (lf 1053944574500143162) (lf 74773770780680)) (node (lf 3691421747) (lf 8523735135) (lf 1008923972731666518) (lf 3691421747)) (node (lf 4362592305) (lf 3375461) (lf 1130491477332590612) (lf 4362592305))) (node (node (lf 6641530511650192507012) (lf 1794139) (lf 837768495193604148) (lf 138000521166896)) (node (lf 12416589991) (lf 15906480301) (lf 1117002666804314176) (lf 855768598575562778)) (node (lf 34638441930775) (lf 3318163) (lf 9150621013826612281444) (lf 34638441930775)) (node (lf 8412670170696942895236) (lf 131948912050183) (lf 16844898326) (lf 8412670170696942895236))))))
set_option maxRecDepth 524288 in
private def p12599 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd2c332813f028a046422e80d701aa193431d80fb03161a1c0bb844f0326112207ac16102260d54192831906a2063c0c5876d01f604ec07a416186aa0c9418c835101ea03640c7818b0eda058206cc34b069e058c06c826682270d2c1a7819c81eb0d2c1a7811281cf1d940558077030618541a5834f0eda059407a80e70227044c22b40e78c2218541aa831506320d441a5813b01f6039c30983450c3e076429483ab0a610596308861506aa0d441a5834f02ca04ec07d861303b206760b184de82cb0d2c1a7816508ad060e3b2860d0c2a0c9418c834b069e17bc0c7818502c612720b0c0fb027502ae03b87650155044e23781c908b902ae05583250632044c07f818f02c605820b2c46f039a113a0b1c34b07360d2c26881c909550586089869702c20d2c1b6846f02b60ddc2c7416186960c8418a810506a20b0c07f831908ba14a40ad853905ae0b442984113864a0c640c580ab069605840ad846f089e11740e481130bf905861928319031602ac18a832106a20d2c0b084ab0a7214f40e685fd0d0e060432680f9068a0b0c34b853b05c614a20b0c3250632062c055834b02c207240e384d082c30c9418c818b062a0d2c2fe8113089e058407383450d2e130c26782e3099905861a5868706aa0c54192831902ea11d40cc8347099d044e3438355062a0c9418c834b0302064c0cb864d01f205d424740ab86aa0c54192831906960d3c133845702b6137c3b280ab031612740e585fd0d0e06040c9864d08fa03e40ba40ab869e0d2c27c8267062a0c94190831906a203fc082818f0586127427781cb0d2e0b5c16884f280ef01dc05540d983961272055c26706960d3c1b684de80ef1d9403b81b3036202ac33c80d9020a18ec1b6819c81b301dc0d8836d072d02ae03b81b30c2a17f409481870cca044c0b283bf07f20ed4095812d0b9e02b42f4806d015605840b78191072e07841d2862c80ef06cc0b283c107e60eec1df83f9076a04a40bd81630f121d9c2fe81870cca044c03b864d07061a1c0c180d8870703ec07f863b025619e203bc17b0ece04a40c38665009617f40c0868700ee04ac09786790b9e042c2d885fd074a18b405b876e830f0d2c1a7859080ef1a1c094834b069e18ec0b78109020a16c433c80770b9e04b433280db024901de033879d0bfa02b42f4806d0f26183c03b40d982f61d9c2fe803902520c5418c834b069e19340c38191090a18ec07e80d901f216c409283450cf21e743328067025a00fc2e78383015a0fdc2f4839900da01dc0c981950a7512163a9832506aa0c540c880e102ea05ec3b38319069601cc2f4816d090a065c247c345091d1e260bd81b3069e075c30a4591824a00443a94165836605921d5c2d90a75067618a832106a20d2c16184ab033a1214071852883670d2c0d9839b839a071c29e41b3838a06c40e481b2872f0c9418c834b072d06ce1928319069606cc1cbc18b095506ce0d8834b09560d2c0d083670a7506c61928319069613440c581a10a7a0dcc2c84165836206cc0b2816302c2044c055c79f0eca04a430a85b10f42173c2fe8789015618b405b80ad0bd200e4041839b073e0fd41f38397075601dc3ae80250c9a03f431d47a1825e04b431d81070cf11e7e3b286150f4218b41d285cf00be1e7a3d0c0650f3f1e7401b803f07020e0c1fa83f7074e0e643ae864d00ee173c097812d0c7603e433c4077869a0d3c05685e900ee029404f40ad869a0d3c056479d869a0d3c00c801b0b9e17a4056c073015a0282307c39907ee0e0a233c60f05d6186a231c4b70b3911861a6834b08de119c231846104c20884351479b80e61d4a3cac62f016e18022e2c7950b8a17223ccc0830bed1e5e03380630b2d1e56098812d0c691e4e01d878e8f2301a4033859e8b8b04ac2e240878052021a3c7c01b007d1e3632982cd0d451d663ac81568d570b3416486aa8ebf0c443af83de86bf0d7c2b747738ee60ea23c5c38d07ea0e223c4c02700a919b61a7834b09ee0c1427943418ce619b41a086628f0f0344093478581ae03ba101c1e304c2080a3c1c7530f030044093477f874a18a2341c2c90d051df6190831905a11dee01f800101051de61a585410a720c24299477780d207843ad4775873a1dce1f883908eab0124025860e877b02bc3aa419b807205b40cd8083077a1dc61fa839a8edf00e400e80650eaf00fc02e875707011db61a7834b0ed7037409345b98b7205521d2c0ab0ed1050e0a180db024d031e063805d0eae0e923b4c34f069a027a3b3c34f03a11d961a781d28ec703b41cf83e707551d86041803f07360fd41c0475f87f20faa1bfc3a101ae03b41bf83ac872b0eb402e837f07291d7606b80ec8eb705543acc05d07661d5e1fa838c8eab00b402a4753869e0d3405141f3865e07cc14a825083530cbc1a3407b838201ec1958167035205da1f6c3ed06211d46195834487a70fe41e9474f86560d0a1dbc3f3076d1d3619682c106b209423a5c1b901b604822dcc3a707ea0eca0dcc34f0371021e0438044837b06f40b3817486930cac1a4426786960d3c27d426384ce0c7413144b78b6e0a042dc44b184360112072c0e901ca005a257c29906b90a161108284848b0914123801684eb037407b4273853608fc141427184e212bc13a84b684e309c413984b084df144c292826f09fd) (ReplayFast.packedGroup 6 0xf241d883a3003206bc04b8095000e001403780a5022e04a4096812b069e0d3400c81af09da0124100826706ca01542f680310c89007e00e876d0032007c1b1415982c60e1200fc01d0eda199433a80bd009200dc1cd80f3075601741c983e707b20e3c1fb83c9071a0fd41d9801904020d94150837906ea056200ec01d003e0064151401f803a1a44079801906a2007c32f847d0cad007e00e80bd009200dc1cc805d071a0fd41d9839b01e600641a68351069605ec00f86af060e15bc181830f0ae10c1e1a6834b069e0c24183847509d105ee00e8668803f01741c683f507660d2c1a7816501de05ec0688163024a04a40aa401d817a012401b839900ba0e441f883a9071e0fdc1d883a3071a0fd41c0839b003a007c0d7864d072a115a00fc31906420b5400c8049069a0d2c1a784e909da025c04a84e7000a01bc0528309022e17b400f8129025a00cc02a85da803b0c6419082d5073202f41cd8019009200dc1a6834b069e0074326866508ae0b342b380ef0ad60344182846f824a04a43ac401d817a012401b839900ba11bc00e864688df0c6419082d5017a012401b839900ba0e3c1fb83c907360d2c1a78485024e11bc09144858cea0804166839688df0344094846e87371d94079839b0cf511f61b2830f069a0d2c2b78321063215c418183c785a215aa1cdc0f30cf202ec00c83c70eda0e6c330447583920562237c049006e01741c883f1075200643ad80ed02f6058a1e3c31906420b541a686790c921a143408365059a15aa1cdc049006e03cc0a2805d071e0fdc1d18111003204cc04b80710bf10e0e1a6834b0ae215b41848568829b19e40a8868481e703cc3b280bc81e70d3c0e9814d01e61db400c83638cd20a8e35786910d4e05461a6834f035e0d94276414d8eca03cc3b68049006e05440a6805d071e0fdc1e480f30eda08020a8c0f30eda00640248037029a01741c783f70792054433281d788ae075c3494151809200dc02e8019069a0d3c1b1839307ce0f6400c834d02a20d94150822586f2146a100c01900921aec33786b103af078c11240bd817602f434a40f3869e074c079416582ca0172079c0f30d2a02f4079864d009200dc34986910732115c0f182cd00ba0e441f883c70402084434b40f387320c3405d8049006e01741c983e707b20064190831905aa03cc32b865f03ae0a8a079c0bb009200dc02e839107e20ea400c834d06960d3c1c182cd09ce15ac0d781cd06ca19bc3c380f2870702ec024803700ba00641a6834f0d7605441b1c1af06c613b2151c36505450c3600c834d06420c641a5834f0d4e1abc16a836509da15bc2b581af060619a41cd8570843f191c09a85c683bf173c09a866483af096c32a4183869e19b427a40438cea04d42ed401d871a0fd41c0803706960d3c09380db0c660074021820f0ca9054e06880ee81af00dc06b415187220fc41d486750eda197c0e28399006e0e0c06980ed030a181a0a7c1850305046e0a4814f0c91035e16680ee8033054435d832106320d2c1a786b10032019c02f86810bae1d9434a81350cde0bac0d786a7059e1ae416384f281270b34279401982a21ac400c87650d2900660a886bb00321db41dd866e8033054435d8049017600dc0a9805d071e0fdc1d88657003219bc17581af01ae046a00cc1510d76012405d803702a6017400c8681061a054c02e838d07ea077a00cc38f07ee0dec1c683f507120544024803706960d3c09a8123024e175c09480d10032075c027821f0126002222ec2cb0d7d115e3b28698803f00dc357801f0d41075e00c805082a30a0435a81510cd61d9434981af06ca1a8c1a780f50d660b1c27b415185020544033805f0cfa04d42e9415185021ad405e8049006e0d2c1a7876d024e194c068815100ba0e441f883a901da05ec0eb83c1030a1a4a0efc3b303bd113e033805f0b95077e0ef815888931aec130860686bf0d7c34943bb835e0d2c1a783ba878318141408600829b052c332814d0d310efe03b84670c41099e2e985db0502089617582248297052c133401f803e082c02143bb85d60d8427d43af83ba06bc22943ab828a052433243a180ba1d641c683f5076606c4332812b0c750e6e0ad812287330e640a881530c990e6632f814f0d310e5e1a686650cd60d94140856a872b0b343c240ef872a03ba1afc2eb06bd035602780d50759058e1a6834f02c6071c0e584ec870b0d341a784a30a36073426b43838cea046432241458296051433c437d85d61ac2056c0190036171c05685e084cf054c33a41b38cca05fc33141b183ba05620cec69302fe1a220c1c03703060f6c1d680ed000a000c3b04183806e0e141d0877a82cb1dcc0784163869a0d3c25f81c9092d058633c81850bf1036606c84de8233036c08c413586960d3c09a812282831e2c02e41338cc206bc33c40e583e2039208cc34b069e04cc09240f586420c6416740e786aa0d441a5834f024e050206ac3db071502861ed837c804f002c01380b50141027e1bc857680ef01dc055876501ce03d42fe809f0c5a02dc01c8679069a0d3c05180110226199434c8145009601a406a411386960d3c09340d58eb20c2c34b409f81ea19e41a6834b069e028c04f83a5002201cc05285cf0bd2011c0318021009e0e241fa83af024e173c023867906aa0c54192831906a2)) (q (ReplayFast.packedGroup 6 0x18543088325063218743108365017a062430981d9012902f631086110006167418a832106a2023408480ad0c160c3c30f82c30c2e0c2c15c8584812f001c306803b0c36013402186150236184403b834b069e182405c81dd00d20efc310805d071a0fd41d9875b036204a418181530249001e0218007012e1a4a056c02b0961025e34a828108ae19e4190831906a20c3c168869706160e0a04ac17d0959012602481c90965024e1a5834f035e025a003c043000e1ad435883650d6a19f4329832106320d4405640078086001c04980950cae0c8418c8351061e0b4435c830b05921de40c181c90b150256190831906a20252003c3250632001c35d40ad861e0b44359830b0592162a04ac30f05a20d341a5828106ca0e0c2b783030ad5024e342868105020d943428649069a0c8418c8683078d01c6095845480df0d2c1a780f50266036202ac67d0c5e077433581af00a9017e1aa835106960d3c0a1812280ab0d341a784d709c20d4c358829d05521362003c281000d007e001834d069e16a42d5859f08c606bc00f4049869a0d2c1a7849d092e08842494043808618843068615064a0c8418c82d50c320b340c785ef030a132c1b2861c8087010c088805503be046431d80230c9a00ec22b869300920d3c1a5812701a21a440f182cd0bfa01c4004837b07ee0f14101869480ab0c9418c818f06420b5402a86530c021ad43c6806f0d61015618c8325031e017c02a815880bf0c6419082d5069a017c32f86510cae196c14082c70979017e191831904d20d3402f84bd096a1aac22486ae80bf0a0435d86ab00bd01460a0805080ab0a041e081850cad010e04a83250632063c001832106960b5402185b10d26193434884570bfa0b341758055098d010e18c832105aa02541df8325031e0d3c0d780430ca6180435a878d030a126a021c095077e0c9418c818f035e010c18c832105aa0d2c1a780930cbe025e17580d881270d2c1a781850bfe181c079809280870c6419082d506960d3c24e849b05d6010a04ac3250632063c33280678c8e17dc0c2867506420c6433482d5012e017e1b084ca80ab06040858686803717d40be85fa800b194c0be868880070d3c0e980030d26001400180770036012e326803f8eda007633282eb08ad006e00185fd0036030434a401b803a000c33c80050c2a0d341a780a300e617a405e879307020fd41c68147009a00dc02e4003800a01dc001876d022e000c3b68095069a0d3c0518073003a02f40a58037007e17ac335801b00961d5a01fc0030eda02541a6834f014601cc00e80bd029600dc026805d000a01dc3b68037071a0fd41c0803f05d61e3c2f1403f871a0fd41c080370f1e17b2001c019003a0e6403380bd01ae0e6400e8067064a0c640c78055030e01341a6834f014601ac05e803700ba0e341c883f507e20e041ce814d00be000c056803e8007013401b805d07220fc41d4838d07ea0ecc1c48129000a01dc0ab875b0606058c07780f10442000c069818500a217cc09b85c080bf00dc2fc80c30c9101561a6834f014601ac02a805e80cf001431080950c22186c306804d00ce02fc2f7406780ce001403b803706960d3c02e839107e20ea42f7818502ca03b418180d108dd03ce079860681eb19f433082eb0d09035e329814f0c0102f603280670efe113a018c1450756198200ec00500ee00c422b801d05d61a4a00ec0310039017e01b86070cea197c05f818506fe053202ac34d069e028c035800500ee00dc02682eb0c8e17dc0c28083073e0f9c1c9805d00ca017c31383a50b9100c6018876d012a0d341a780a3002203d402a4095800a0efa018c00500ee0d341a5834f00621abc30c80a30022049c33482eb0d4500c60028019073201dc1a6832506320d2c1a780d70146063c008806b024e00c4032805f012a02f4175862f074a174a04ac31906420b5433780970129035e002807706960d3c310860d0c36119c0268135024e170c068805f01ad00c60028077006e00c4025805d07220fc41ce814d05d6194c0618600829b00dc30380c30cbd00c601b80310c8e17dc026818500ba1dd43cc4117817e181c30080f385d617da061c185010502f631883a50bb5025e33a82cd0c8d025633a86470bee01be1b2818509950156192831901ee03fc0c5401d800a0d341a5834f0c2a00743324031800a0d341a5834f0c3619ac00ec7810145006605f80c30c0900163b2800500ce0064018801d029a1a0200ec03100320d3419083190696007422b86930d220bac34b82cf058e159a00ec01900620d341a5834f035e13a400e815106f9007600c801d069e0d3418a832106320d4407c80ff05861afc167834509ca139c16c84ea803b00c400c834d0696007422b835f0d29010e32f845d0d5d00c600c800500ce0d3401886790d0a1984340876d06ca192402186830ad5010e0028067006219843b6877c80630064002805f06420c6402181df00621db433783630ce60b3c16383968063001402f821f008600641a6832106320b5418682cd0ad600c41b282110d7100c61a6834b0ace15ac2a28305045a0e0a00fc1dd09ad007600c83250632001e0c78158800b1d9400c801d0eda0d8c00f80bd009200dc1cd80f3003a1db41d5805d071e0fdc1e4801903ae007c05e8049006e0e6c079801d0eda0eac02e838f07ee) (ReplayFast.packedGroup 6 0x24403b8069001619ac0c381290eed002e3ae81150b710026003809100ee002c01f800700120e9400585cf0ed202a42f480210bfa00e4002867900461a1c1a6834f01460044052804d069619340c08013024e1992009c14700c61d7409680d480170024003876901520e940268091064a0c64011818b00ee00141aa8351007a0564110800b0eda00c409f8013007202fc00c80fd0b8a006c0bf86390bce1734012806300a1006e1a7844d089607242284019800e0014048807700161db407a401386aa0d443b6813f009a0d3c2fd85f90bba17042fb81d90042018c096801d08be114c0e780508017001c04883250632008c0c58077000a002401e834d069e028c0358769074a01341a9831506a20c8c01d801b0236010c11580ad043600641a382650192004c041839f07ce0e4c02e801f00c6173400585d4803f1a0433f825d04e212e2009c319062a0d1c2fd85f90c06002e0ec827104dd00260038091064a0c64011818b00ee0014004862d0d0e19e402581e1012217f405b8039009a01dc1a78181028e12443bb8129022a061c3324009800e00140118013009a00243b680fd0062007c3a980bf006202441928319031601dc0358073004e002c31586230bbe07640bf819a801702fc01c806903ba002c3ad817f018606ca013c0bf0c5219dc31b85e502fe025200fc04d003a0122004c007064a0c64011818b000a004c00f800880170d3c03481dd0eb601742488391022a0fc42f1839d0015007e0488077003e009c1aa8353062a0d34192832106a20d3c3b480a3002201cc05a817700a603ac11482c080470014003800300c216dc349867d0c02040c084811b0072194c31f818501a603b41d683db0716019c1d287690ba6029402380630262008c0274067800e001403080030b6e040c32981090c7e034c349811b0c0200e40c280ed074e0fd41d983250632063c33e809100ee0d3c317806903ba12440aa81150252061c335406186aa0c5419283190026040c084818f00c202343b480a902f20c5418c83430359018601d80090bfa193431686790d2e18ec05b806901a6051c02680ef05961a42004c3250632063c026809100ee0564111803b023601241a6834f014601ac03980610c4a188c2ef818501a60094076800901420eb2030c34d069e028c0398769014a02fc08d803b00c201a40ee80c680c300ec32485e50c6e05840698763001501262f885f90be602e403481dd0eb604a409581870bed004e00185b10b5600f40a48012807b01343b480a9014a0e9400185ab0b361e5c2cb8599029200e405f8021007a0504027403d800604a409681870b51007601e85fe8027000c2d587910b36167c05f81dd0006166c01c804d0ed20294063400b80da020a002c007012200140558101000a1db400e4005800e000c1aa8315069a0c9418c834f031e00141d28769014602a40088113001617f42d8864d0b9e17a4332810b020e1e8434381770c76039c0c0806080170d341a780a30022044c3b480a9074a024403b8353062a0c8418c83510646007408380e7058609941298067001608ac02486b50c02174c31f86b1025e0d94230400b8026002c10d81fe80c305b422240438126056200dc0710035007600185b70b520bac2df4005800e00ec0488077000600142fe85b10d26193431680b7009a041c31d869701a6007408881df00c20e6422b82c901dd0016003834b069e1e0c002401f80860562002c007064a0c640c7801f0216041c3cd808f06420c9406f8027012201dc19180ad03ca005c03580970f2a18bc344863f0c02001404a85ea812f03cc05f807100ce0bac31885ed0d1e0254322402780520d541a9834d069e009a024c15901e6088402481850c8e0bac32f409583b6066a021c221008601c4024409384420122038c17f030a192a024c049093d010e2fa85f10bf6076c0be849e807700e401d85f4803f024403b800306960d3c2db85bf05d61e0c2d44007800e1db41df80070eda000c1aa8315069a0c9418c8351003e16c43498665008619e408180fd068a1a1c31d813b02ea04ac03882810d2901c622384650332116a021c0030129007e003876d06aa0c5418c83510086007c0d78071020603f41a2813b01260d3c33e8689017618fa049c32506aa0c540ba81af069a0d3c04b80bd0502115404980c3825618e205ec34f0d16190405dc1d90256114a04bc6810cee0a040494071803e06bc02180070eda000c1a6834f0b56025c03880fb0b5e076426b4071800616ac1aa834d06a20d3c2d1813b00e1025e00184b6803f001c3b68043006202ec00f875500060d5418a832506320d442d48661020603f41a28663027618d40ba81d9012e0ef42f1816d0682121a04bc5c90b8a018c1fd875a81270d341a784d709d6066423d401f800e1db404b801f0d26199422b82eb08ae1db43328679000616c41aa8351069603f418786970c7604ec185812b08d901562b2836d0a2d007e04b80070eda007c02a406f81fa04ea00fc355012e001c3b6832506320d441a7801f017a040c07e813b031601bc04986310c8a04ac1d740bd81761db4018875506a2198433a862700d2077407e830f0ce60c2c1ff83a0803f1db400f4097800e000c04a8043800e000c021800702021db400185bf077616a204ac1010b61010e08085b6800f025c003860d0086))) (q (q (ReplayFast.packedGroup 6 0x8bc096407d8392104a03dc243048e028a00bc0170132054203cc36706e610ba038c1cb0392112a037c1c708ed01b617b830e808301b401c402f805e0102034c297048a005c03c803e80cf10bc22181990821018e0e481cb092901860e3841a80bf0bd41a5835c80bb11c40e6847880ab0a4c1ae404b80960ddc026c36d0881012e2158369085d012621b836d0841011e0898110807b0b6c2c440258aaa0db427f4009825a00940938007008e018401e8009013e035c02a822101860154024804b06da08fc287404b855a03bc02a804906da143c252829f00b901260268526808f011c1b6807b007a10ea023c03d00f6109201ec36b06f2018c14b803d0012146c282809f08be0884024848901c6017c0258191008d017e1b5837908be1224071809f055a045c09a83d500be030c256403d80c60a5c0e0834f0079018e1bc836b00c2048c00480630a361414244809f08be07b411082ad01c60af4003813d07bd018e1bc836b009101860e0834f053200f601e811480bb0174037404d8aca11a415684c10abe122c071815f047e0cdc026813880bf057c02e823900c501760af833700cd012603d842e808f01c404981e700ea02aa01ec2f900d1002604d81c1011e0c7419482430372002406e808103460632004c28f013607043a5803d0012067c040403d838201840a4402781c604fa012c12d007a052c09d81c1069e027c08a8123004e0a3c02a823d01ae0884012804701220a141eb805d00be089c08a81e7029e02fc09b4047822a0704023831f00921d42012c09f007a0d3c0e08115004e0a3c02a814b01ae030c09d8123004a01f404880b281af140c1b68556816708f4110828507aa0f5c1db805f01de045417b800b012a04dc07085270272130203ec047063e1d3a024c2f7038202cc0248105061d00f609d8123029600f4096837906d6027c0a385050442001c08b826b05361d0a023c2f702a500960e08167008e053417b802501ae012404c80e4808f01f40748046810307540214061801a0044040402585ee054c012816902d601820aac00d002a07f20a9c0b30e9601220a7c55703d2151a0a6c2b50566053a059c327056a0522040c0810165004e0a68012816707040594151829a010a0a7c1c1029a005c04c8148829b05a40b580168167033c059413b852e0704196834f06ba0bdc08a402785ee01a2012c027027600920a5c32d05fa031a09bc36d026e147a0a4c121037104f61e9813480c70edc031817102920af205fc2f7017d02ae09e80aa8293079c03a801c828f08942b240c7869e031a0a2c58706da14b20a1c03503fd05061898317059d020e012804903f6020a09fc15f02dd04f6029817282770c9c3a5413982be064c0b74137855e0c2417641358a3609cc28a413380e601fa098c13106da0d9c28c41318a360dcc2b9412d825a0dc41b983670a4d04b6096836d06f215ea096c54306d61492095c32b0171049e093836d06f215d2093c52f06d61472092c1250a1a0da4285412586da0ddc2ae412382460db41bc855a824714241b5850c8237141c1b68558822b046c1bb83790229046e08d836b06d2148a08dc54106ea149a08bc51506d6143a077c0ef09160db4240409f822e0db404f4117822e148208cc1910ea1045e1b5853c822b15e41b6852281df0de41b5848881db03b407740bd85b202f201ec28f013600f2089c31d0e9d0446148803e82130b9416f82e90afd040e16b82e505c6154205dc54d0176152207ec2430075037606e812081eb0a5400e40f3842e1a6a078c20d04261b42077c0ef0e66086439a40ef842a085c39d40ed84160844107873681cf1b6410386d481bf1b5c36982090db9036607182be81af0bdc01340d5867a068c3a840d383560d22068c0d10e2e1c54163871881a3034439f82c90e81034616582cd0e9103260df8042818f070425740c3867a06843a840bf8562009a030c1f103ee005a027c04f00c2092a029c053077102f617382e30a9d02ee16e82e105b2152a05cc0b501720da41b6853e8173164c1bb8542816b0dbc1b383730a8102ae15682bc814b09d4086405180a20e1a050c6f50dee0b24375409785e20d7204ac74f06360122049c241007d023e147809b007502160fa874c81070ad400b4077852e0d72038c241003d01be1ea828280d70aac15e406986560d72026c04d0769016609e835b027101061148058806f00dc020403980720212003c32b000d019e1f983ec80c70fcc1f0406187ba0f3202fc3e907c901761f483ca80a70fa41f1404d87f20132028c3c307a1013e1f78310809b0fac188404b867606a2024c32d0585011e198817880870d3c0db403f865e094a01ec34d051100ee1a6828a80630d341434027865a0b02012c32d0589008e197825880430cbc12a401f865e094200ec32f04ad006e1a582ee80330d3c0dd4013869e06d2005c3390e9d002619881bc800f0cec1a140058112032a001c76500060d54192831906a20d3c0038091000a008c0c58077001216dc349867d0d1218040ce81d90922002c3b6866b022a01bc00d400b864a0c640038023031600141a780090c02067433e86930d12076424880390292024403b8653002618bc1d285d300c6002c02f866a80270024002867d0046194c1928319000e062c300819d0d261a240ec834f09220ff405f80390292) (ReplayFast.packedGroup 6 0xdb40698424808f001c02380d30875011e1bc80d3085d004606080ad007d001e00381f5046a004402380f506d2034c21e4047808e0ddc16b80d8808f011c069842a808f034c0264011821e004406e836d012d00f6055805300d5001e07880d3045e001c214836d087d001e0788007008e1d3c19e831f052200f415481370176075401c807f06da10aa03fc5410ac613f426981c700fd010e09b8042806f081401b40b5840a02d206bc20501ad0096105802481d3083c01240db842a009201dc2070049006e01d801a815b0a3400d401d82760072010c0d3015a0084116802881431cb412f86f2813b027407480db014103a616380f6813b0274050825d0e79036e06d825d05921cea071c37900bd024610e8090816b02d413b40e1816a09ea06ec0b50a7d031e16d8024818b1bfc39782810e510306121801a8123024401240318062006a021c0430035020e0e28013010502fe13680248157038c0b94093880608fc2008403080a101c0af833701b9017e02f80d30841017e0708512801f003c02f4055801e015203bc077022607ca02bc00f00ad01de118812c80cf01dc11b403d85be009200dc01b007a02fc0698518807b006c211402f83d6009200dc36d0155003e00780c50255004616b8108801f050400d80c1004a0cbc00780f9020203fc2dd85ad01e6019c00880c6801f050400780c1004a0cb4195802f007a03f40ad811705ce11aa017c02f0216050419583310d521af432c868d059a024a017c0b50282006c19580e9022d006e060802500361aa410786b680370304012821904221a92007c0c1004a0cb419783310252006c0078107028603aa00dc129003604740608025023e00bc075c0eb01e7048c07985b48247082410885b2823f17642e882110b2904760808313062e0b4c1958125018200942ec86a9005e048a00dc129023a047c09380c1004a006c34d82130d49049e354811f8182009408f801b02471a7c10386b6823f0304012820d04121a7400dc0c1062e0cbc1ab80110036048208ec0c1004a0c5c189832b023a047c108812302020b4c092c0b501fa045a091c5a7025e168208fc643025e19c208ec63d025e199a086c43d06da109a060c0c1046a04aa074c5a50b6a0b342de402581d20092081c1690205037e3a2874705021c0a04ec25b024d025603f810d013a04d2036c06d05ee037c04a40e981a603a206cc3690a6d027604e80d8802707040094017802e049208cc72f054e1c1200bc22f024500260048016817f0cfc09840ab8262034c21c4009817e0022013c0ab004d04362b0836d0a21016602c876b021904261718116820b0394206836d081503a6074843081d716ec354820b0d3d02f620f836d08690056207836d0821003e00a800f01d5017e0e1805e80e709fc039407f817a0422006c00d00fd03de12d82610df103d607b858481df0db420b40db8e2609743754035806a07d406d409380ce024a06fc1050691036e06d807901d501ae071806a817b02f407a40218226008206ac36d0abd019e033833d0231019e06a80b500f2037c03340d581de08bc06a80b881df035409640bf823a02fa009c013002d036639182cd0e1d004e08f801280fb01f43a740ab80a6036203cc07901da06940d3844306da03b40d281a7085a03b40d280aa80f303b40d28078805700ac022409d85920b1c386406381de02740e6806309a9045e29a836d0b19043e05a814481ef0da409e40c781ee043a04bc097018d03b61a480ed01e308bc05c40ed869204b204bc09705ba0b8c2c040e785021b6a048c09101da03c407680e6802300340084093827e024a04bc09705b2161203bc34f00ed028e08b80a2827f04fc0ca8197090504fe254819908e502d605a833f011d04f61b6852a816702cc01f413b86b20c3a04bc3730a650096012836706e6140203bc077065e0a5c0e08096827308ec19982ab009d026e04d86e2826f02a40654097812e002209ac7310e220b2c39240f581ea1bc2093c2610df5042607a86ee8207047c0dc40f581ea098412e871e81eb1c8412f872a818f16342c982d70b0d02f612d825d0dd902ee06582a880df01bc23f40af86d61092041c1270269015e02b8082805b02bc01640178382005a045c08b005101de17d80768107002417f80c680af0bcc0634011802200540aa808303fd00b60168056813b018c250403d8176042401e82e705c215f201ec1090b060adc084803c812f0d2c04b408583f203d2039c073013901f618d831d0109018603e80610396073420c40bb817602f408185528147028c27b81c7099504d6262852f038e13c2093c127094e073426d41278396072424c41178146072c0e4849a80e301c42268453039a117a038c07108a2071c22c406180fa0184217407d80fa105a07ec0fd05920b2c35640fd8cba0b1c327407d80fa1052077c4e30976071c28a40e986da1072041c2fd010503960ad82fb061d03861b3851481bf0db421640dd85561d7c15d40d784f20dc413e40c586ae0c3a060c32b025901de19781c300ed02fe00a800d0382004a059c033003d02ae1b3842e814714dc26e81cd095101fe008807e813f0a44154409b8dd209843734099885e10ec06284088127132429a819309190106060825d0081010e14680fc807307040214001800200e2014c0290089024607680de811f)) (q (ReplayFast.packedGroup 5 0x1052003c07f0029000e02380048003002c001809f000e0004035807f008a00ac0148085001a007411b4007804a0006003807f00f201ac0008021016600fc004803b026500260108007006201ac026801e800f01ac010801f03de0144009803f016600c4000822d03aa002403980510026075418f806b0042007c000806d0032057401a8038800b01fc025400380d6008400f803f0066006a000c05b000e000415280cf0006001c00082a503a2098c00780050042004401180330086038a003c00103a2000c0108051005a0c74003801e804b008410d8024805b0464396400180060002012c06b003d000e03f8060800307440168001006e000c1248291004a0044011811100f6015401e804080ab1c9c39582810df9010607083cf0ee2015407487210dda010437240558d9a1b0c02086c0804b006c0124037813e000e131802d01aa017a000c02d03a200841248051063a00fc00f8003000e086c39686f30d9e1c1405a8065016e0f3c01b8771000100b60e8802100a20c7400f80070059010e03386cd0e5603a4390402d81421c8a012c02d004900f6007802a8073016c052403380060084035803e8007086c0014027811e009a016c08b01d9003e04680ec801b042c0764005811203b2001c0ed0112010c076801b03de01f4019808903ce000c0038051026e004c03c8005011e01d4010800b0162003c034810303a20314051808300ba00f4038400381da098c00180ff01da022409b800b00a20c7c009806303aa01e4064801900720034090400381da006c0018089005a08d4067402d81da022403b805100260c7c03e8263019e03b40448137019603b4005802d01620154180808100b203ec031401b806601e40378087049a0134010801a800b0014076406f81da02240548132809b001c06f804d01d201ba047c19101d901be39c873f05021c02036c1bf0101018e0e8806280bb0174037848880c702540518063013a0342033c29b053e019a023c06d008d01f603e804680d7044c02340518e9e011a009c33d008d00260098008806f00dc02880d680cf01fc21d405d86da0172005c00b008d016e061804680af098c08d403b80ae019a012c05b004a1b2406d871e804b00ec01286ca80b71c7436380e90e3500861488115008e1d3c19c8295052e01ac02d806d052201fc0668263015a0cf403c802103ce093c00380150126012404d808f014e026414f86e0811f1c1c385825b0e1100860238021012101fe069804680d70a440728114806303040184053817e00bc09c404d8dbe039c3624007808e002c0034047811e02e2018c0ad0061001e02380070259011e003804706d6) (q (ReplayFast.packedGroup 2 0x31c0038009005e009c002807f02090036006800f000a01fc008826b00260db411a84248027001403f8235087500460008016801f0004001800900fe001c05e800500fe003c2178235015d003e00682ab066a0db411d815f00fe013c0f6823308650036131807f0091000e001807f0219002603f805b01de) (ReplayFast.packedGroup 1 0x1e4005800306da01fc000843e80070004005807f08510006003800902be000c006800100a60042000c0050002015a002c003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12599 : (runProg 5 (evenMask 217) (s12599,get4 s12599 0) p12599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h79 h84 h96 h103 h104 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12599 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1788 u39 39),(R Z4736 u12 12),(R (R Z6212 u75 75) u101 101)⟩,⟨Z490,Z2310,(R Z5345 u96 96),(R Z6524 u111 111)⟩,⟨(R u84 Z1002 84),Z2821,(R (R Z5597 u96 96) u127 127),(R (R Z7381 u99 99) u116 116)⟩,⟨Z1349,Z3351,(R Z5856 u127 127),Z1349⟩⟩,⟨⟨(R u1 Z40 1),Z1879,(R (R Z4829 u12 12) u96 96),(R Z6292 u119 119)⟩,⟨(R Z650 u69 69),(R Z2425 u39 39),(R Z5434 u96 96),(R Z6628 u119 119)⟩,⟨(R (R Z1072 u69 69) u87 87),(R u121 Z2958 121),(R Z5634 u96 96),(R (R Z7779 u99 99) u111 111)⟩,⟨(R u84 Z1429 84),Z3428,Z5974,(R u84 Z1429 84)⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z2112 121),(R (R Z4902 u12 12) u127 127),(R Z6392 u111 111)⟩,⟨(R u7 Z723 7),(R Z2607 u116 116),(R Z5493 u127 127),Z6739⟩,⟨Z1127,Z3091,(R (R Z5651 u96 96) u127 127),(R (R (R Z7831 u99 99) u111 111) u119 119)⟩,⟨(R u126 Z1536 126),Z3593,(R Z6036 u75 75),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 Z336 7),Z2207,(R Z5267 u127 127),Z6452⟩,⟨Z864,Z2674,(R (R Z5520 u96 96) u127 127),(R (R Z7034 u111 111) u116 116)⟩,⟨(R u57 Z1242 57),(R u64 Z3220 64),(R Z5810 u127 127),(R u57 Z1242 57)⟩,⟨Z1623,Z3778,Z6120,Z1623⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1821,(R (R Z4750 u12 12) u127 127),Z6236⟩,⟨Z584,(R (R Z2345 u101 101) u111 111),(R (R Z5351 u96 96) u127 127),(R Z6548 u101 101)⟩,⟨(R u84 Z1010 84),Z2836,(R Z5610 u96 96),(R (R Z7484 u108 108) u116 116)⟩,⟨Z1389,Z3372,Z5866,Z1389⟩⟩,⟨⟨(R u65 Z63 65),(R u104 Z1963 104),(R (R Z4833 u12 12) u96 96),Z6308⟩,⟨Z679,(R (R (R Z2503 u108 108) u111 111) u128 128),(R Z5438 u96 96),(R (R Z6646 u99 99) u116 116)⟩,⟨Z1076,(R u121 Z2963 121),(R Z5639 u96 96),(R (R Z7785 u101 101) u116 116)⟩,⟨Z1436,Z3501,Z5984,Z1436⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2136,Z5204,Z6408⟩,⟨Z797,Z2620,Z5501,(R Z6849 u99 99)⟩,⟨(R u7 Z1137 7),(R (R (R Z3123 u108 108) u116 116) u128 128),Z5693,(R (R (R Z7852 u111 111) u116 116) u119 119)⟩,⟨Z1557,Z3663,Z6056,Z1557⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2241 u75 75) u99 99) u111 111),(R Z5297 u127 127),(R Z6468 u99 99)⟩,⟨Z910,Z2683,Z5562,(R (R Z7170 u111 111) u116 116)⟩,⟨(R u121 Z1279 121),(R u64 (R u62 Z3266 62) 64),Z5829,(R u121 Z1279 121)⟩,⟨Z1723,Z3830,Z6136,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1828,(R (R Z4798 u12 12) u127 127),Z6252⟩,⟨Z599,(R u126 Z2386 126),(R Z5418 u96 96),(R Z6576 u99 99)⟩,⟨Z1023,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5620 u96 96),(R Z7604 u119 119)⟩,⟨Z1394,Z3385,(R Z5871 u127 127),Z1394⟩⟩,⟨⟨(R u65 Z69 65),(R u104 Z2067 104),(R (R Z4848 u12 12) u127 127),(R Z6348 u119 119)⟩,⟨Z690,(R u121 Z2535 121),Z5447,(R (R Z6664 u101 101) u111 111)⟩,⟨Z1088,(R u126 (R u121 Z2998 121) 126),(R Z5643 u96 96),(R (R Z7796 u116 116) u119 119)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3519,Z5996,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z270,(R Z2183 u108 108),(R Z5221 u127 127),(R Z6424 u99 99)⟩,⟨Z811,(R (R Z2661 u116 116) u119 119),(R Z5505 u127 127),(R Z6856 u99 99)⟩,⟨(R u7 Z1148 7),(R u126 Z3197 126),Z5700,(R u7 Z1148 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z3732,(R Z6074 u99 99),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z2248,(R Z5314 u96 96),(R Z6486 u116 116)⟩,⟨(R Z942 u20 20),(R u126 Z2800 126),(R Z5576 u127 127),(R (R Z7262 u75 75) u111 111)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u64 (R u62 Z3276 62) 64),(R Z5836 u127 127),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1741,Z3854,(R Z6176 u75 75),Z1741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1838,(R (R Z4813 u12 12) u96 96),(R Z6268 u99 99)⟩,⟨Z631,(R u126 Z2394 126),Z5425,(R Z6600 u119 119)⟩,⟨Z1046,(R u121 Z2954 121),(R Z5630 u96 96),(R (R Z7631 u111 111) u119 119)⟩,⟨Z1407,Z3413,Z5960,Z1407⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2083,(R (R Z4882 u12 12) u127 127),Z6364⟩,⟨(R u7 Z713 7),Z2576,Z5479,(R (R Z6704 u111 111) u116 116)⟩,⟨Z1123,(R u121 Z3046 121),(R Z5647 u96 96),(R (R (R Z7821 u99 99) u101 101) u116 116)⟩,⟨Z1498,Z3568,(R Z6020 u111 111),Z1498⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z2188 u108 108),(R Z5234 u127 127),(R Z6442 u116 116)⟩,⟨(R u65 Z840 65),Z2668,(R Z5514 u96 96),(R (R Z6867 u99 99) u116 116)⟩,⟨(R Z1207 u20 20),(R u126 Z3207 126),(R Z5760 u127 127),(R Z1207 u20 20)⟩,⟨Z1611,Z3754,(R Z6094 u116 116),Z1611⟩⟩,⟨⟨Z473,(R Z2264 u12 12),(R Z5327 u96 96),Z6500⟩,⟨(R u84 Z997 84),(R u126 Z2812 126),Z5581,(R (R (R Z7288 u75 75) u108 108) u116 116)⟩,⟨Z1339,(R u64 (R u62 Z3280 62) 64),(R Z5851 u127 127),Z1339⟩,⟨Z1756,Z3881,(R Z6192 u75 75),Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1791 u39 39),(R Z4742 u12 12),(R (R Z6220 u75 75) u108 108)⟩,⟨(R Z514 u12 12),(R (R Z2316 u46 46) u61 61),(R Z5347 u96 96),(R Z6528 u116 116)⟩,⟨(R u84 Z1004 84),Z2826,(R Z5601 u96 96),(R (R Z7393 u108 108) u116 116)⟩,⟨Z1351,Z3352,Z5860,Z1351⟩⟩,⟨⟨(R u1 Z41 1),Z1888,(R (R Z4830 u12 12) u96 96),Z6296⟩,⟨(R (R Z651 u69 69) u79 79),(R Z2427 u39 39),(R Z5435 u96 96),(R (R Z6632 u99 99) u101 101)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u121 Z2959 121),(R Z5635 u96 96),(R (R Z7780 u99 99) u116 116)⟩,⟨Z1430,Z3443,Z5976,Z1430⟩⟩,⟨⟨(R Z164 u20 20),(R u121 Z2115 121),(R (R Z4903 u12 12) u127 127),(R Z6394 u116 116)⟩,⟨(R u7 Z725 7),(R Z2608 u116 116),Z5495,(R Z6755 u75 75)⟩,⟨Z1128,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z5652 u96 96) u127 127),(R (R (R Z7837 u101 101) u108 108) u111 111)⟩,⟨(R u126 Z1546 126),Z3613,Z6040,(R u126 Z1546 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z2237 u75 75) u99 99) u108 108) u111 111),(R Z5284 u127 127),Z6456⟩,⟨Z882,Z2677,(R Z5558 u127 127),(R (R Z7051 u75 75) u116 116)⟩,⟨(R u57 Z1248 57),(R u64 Z3221 64),(R Z5815 u127 127),(R u57 Z1248 57)⟩,⟨(R u1 Z1672 1),Z3780,Z6124,(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1822,(R (R Z4771 u12 12) u96 96),Z6240⟩,⟨Z586,(R Z2346 u101 101),(R Z5402 u127 127),(R Z6560 u111 111)⟩,⟨(R u84 Z1013 84),Z2885,(R Z5614 u96 96),(R (R Z7486 u111 111) u116 116)⟩,⟨(R Z1390 u75 75),Z3378,(R Z5867 u127 127),(R Z1390 u75 75)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1975 u101 101),(R (R Z4835 u12 12) u96 96),Z6312⟩,⟨Z680,(R u57 Z2509 57),(R Z5439 u96 96),(R (R Z6648 u99 99) u116 116)⟩,⟨Z1077,(R u126 (R u121 Z2992 121) 126),(R Z5640 u96 96),(R (R Z7791 u108 108) u111 111)⟩,⟨(R u84 Z1440 84),Z3503,Z5988,(R u84 Z1440 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2157 u46 46) u58 58),Z5208,Z6412⟩,⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z2623,(R Z5502 u127 127),(R Z6852 u108 108)⟩,⟨(R u7 Z1143 7),(R u126 (R u121 Z3155 121) 126),Z5695,(R u7 Z1143 7)⟩,⟨Z1560,Z3675,Z6060,Z1560⟩⟩,⟨⟨Z387,Z2243,Z5298,(R Z6472 u101 101)⟩,⟨Z915,Z2735,Z5564,(R (R Z7220 u75 75) u99 99)⟩,⟨(R u121 Z1280 121),(R u64 (R u62 Z3267 62) 64),(R Z5831 u127 127),(R u121 Z1280 121)⟩,⟨Z1726,Z3833,(R Z6148 u101 101),Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1832,(R Z4799 u12 12),Z6256⟩,⟨Z606,(R u126 Z2390 126),Z5420,(R Z6580 u101 101)⟩,⟨Z1025,(R u121 Z2949 121),(R Z5623 u96 96),(R (R Z7614 u99 99) u108 108)⟩,⟨Z1395,Z3386,(R Z5872 u127 127),Z1395⟩⟩,⟨⟨(R u65 Z70 65),(R u104 Z2068 104),(R (R Z4858 u12 12) u127 127),Z6352⟩,⟨Z701,(R u121 Z2541 121),(R Z5463 u127 127),(R (R Z6668 u101 101) u116 116)⟩,⟨Z1103,(R u57 Z3032 57),(R Z5644 u96 96),(R (R Z7799 u99 99) u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3545,Z5998,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨Z293,(R Z2185 u108 108),(R Z5222 u96 96),(R Z6428 u101 101)⟩,⟨(R u1 Z814 1),(R (R Z2663 u99 99) u116 116),(R Z5507 u127 127),(R Z6859 u108 108)⟩,⟨(R u7 Z1149 7),(R u126 Z3198 126),Z5705,(R u7 Z1149 7)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z3733,(R Z6080 u101 101),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z2250,Z5322,(R Z6488 u116 116)⟩,⟨Z943,(R u126 Z2806 126),Z5577,(R (R Z7263 u75 75) u116 116)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u64 (R u62 Z3277 62) 64),(R Z5837 u127 127),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1749,Z3861,(R Z6180 u75 75),Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u104 Z1857 104),(R (R Z4825 u12 12) u127 127),(R Z6272 u101 101)⟩,⟨Z635,Z2402,Z5426,(R Z6602 u99 99)⟩,⟨Z1049,(R u121 Z2955 121),(R (R Z5631 u96 96) u127 127),(R Z7769 u99 99)⟩,⟨(R (R Z1415 u12 12) u20 20),Z3422,(R Z5964 u75 75),(R (R Z1415 u12 12) u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2086 57),(R (R Z4888 u12 12) u127 127),Z6368⟩,⟨(R u7 Z719 7),(R (R Z2581 u54 54) u58 58),(R Z5480 u127 127),(R (R Z6708 u111 111) u119 119)⟩,⟨Z1124,(R u121 Z3047 121),(R Z5648 u96 96),(R (R (R Z7828 u99 99) u108 108) u116 116)⟩,⟨Z1499,Z3575,(R Z6022 u116 116),Z1499⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z2194,(R Z5239 u96 96),(R Z6444 u116 116)⟩,⟨(R u65 Z843 65),Z2669,(R Z5515 u96 96),(R (R Z6872 u101 101) u116 116)⟩,⟨(R u84 Z1221 84),(R u126 Z3208 126),(R Z5773 u127 127),(R u84 Z1221 84)⟩,⟨Z1612,Z3756,(R Z6100 u119 119),Z1612⟩⟩,⟨⟨Z478,(R Z2265 u12 12),Z5332,(R Z6508 u99 99)⟩,⟨(R u84 Z998 84),(R u126 Z2813 126),(R Z5583 u127 127),(R (R (R Z7289 u75 75) u108 108) u119 119)⟩,⟨Z1341,Z3319,(R Z5852 u127 127),Z1341⟩,⟨Z1757,(R Z4201 u96 96),(R Z6196 u75 75),Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1818,(R Z4745 u12 12),(R (R Z6224 u75 75) u111 111)⟩,⟨(R Z515 u12 12),(R (R Z2320 u46 46) u61 61),(R Z5348 u96 96),(R Z6532 u119 119)⟩,⟨(R u84 Z1007 84),Z2827,(R (R Z5607 u96 96) u127 127),(R Z7459 u116 116)⟩,⟨Z1358,Z3357,(R Z5861 u127 127),Z1358⟩⟩,⟨⟨(R u1 Z43 1),(R Z1897 u39 39),(R (R Z4831 u12 12) u96 96),Z6300⟩,⟨Z652,Z2454,(R Z5436 u96 96),(R (R Z6638 u99 99) u108 108)⟩,⟨(R Z1074 u69 69),(R u121 Z2960 121),(R Z5636 u96 96),(R (R Z7781 u99 99) u119 119)⟩,⟨(R u84 Z1434 84),Z3469,Z5978,(R u84 Z1434 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),(R u121 Z2117 121),Z5193,(R Z6400 u119 119)⟩,⟨Z774,(R Z2612 u116 116),(R Z5498 u127 127),(R Z6777 u116 116)⟩,⟨(R u7 Z1132 7),(R (R Z3119 u116 116) u128 128),Z5682,(R (R (R Z7838 u101 101) u108 108) u116 116)⟩,⟨Z1553,Z3644,Z6048,Z1553⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z2238 u75 75) u108 108) u111 111),Z5290,Z6460⟩,⟨Z899,Z2678,Z5560,(R Z7138 u99 99)⟩,⟨(R u57 Z1254 57),Z3231,(R Z5822 u127 127),(R u57 Z1254 57)⟩,⟨(R (R Z1706 u99 99) u101 101),Z3806,Z6128,(R (R Z1706 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1826,(R (R Z4783 u12 12) u127 127),Z6244⟩,⟨Z589,(R u126 Z2380 126),Z5410,(R Z6562 u116 116)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u64 Z2887 64),(R (R Z5616 u96 96) u127 127),(R Z7598 u99 99)⟩,⟨(R Z1391 u75 75),Z3382,(R Z5868 u127 127),(R Z1391 u75 75)⟩⟩,⟨⟨(R u65 Z66 65),(R u104 (R u103 Z2062 103) 104),(R (R Z4836 u12 12) u96 96),Z6316⟩,⟨Z683,(R u57 Z2512 57),(R (R Z5442 u96 96) u127 127),(R (R Z6650 u99 99) u119 119)⟩,⟨Z1079,(R u126 (R u121 Z2996 121) 126),(R Z5641 u96 96),(R (R Z7792 u108 108) u116 116)⟩,⟨(R Z1443 u96 96),Z3505,Z5990,(R Z1443 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2171,(R Z5209 u96 96),Z6416⟩,⟨(R (R Z807 u79 79) u96 96),Z2632,Z5503,(R Z6853 u111 111)⟩,⟨(R u7 Z1145 7),(R u126 (R u121 Z3156 121) 126),Z5696,(R u7 Z1145 7)⟩,⟨Z1566,Z3713,Z6064,Z1566⟩⟩,⟨⟨(R u1 Z389 1),Z2244,Z5307,(R Z6480 u108 108)⟩,⟨(R Z938 u20 20),(R (R Z2740 u54 54) u61 61),(R Z5565 u127 127),(R (R Z7258 u75 75) u99 99)⟩,⟨Z1302,(R u64 (R u62 Z3268 62) 64),Z5832,Z1302⟩,⟨Z1729,Z3837,(R Z6168 u119 119),Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1833,(R (R Z4800 u12 12) u96 96),Z6260⟩,⟨Z623,(R u126 Z2391 126),Z5422,(R Z6592 u111 111)⟩,⟨Z1032,(R u121 Z2950 121),(R (R Z5624 u96 96) u127 127),(R (R Z7615 u99 99) u111 111)⟩,⟨Z1398,Z3388,Z5954,Z1398⟩⟩,⟨⟨(R u65 Z71 65),(R u104 Z2073 104),(R (R Z4867 u12 12) u127 127),Z6356⟩,⟨Z704,(R u121 Z2542 121),Z5473,(R (R Z6672 u101 101) u119 119)⟩,⟨Z1105,(R u57 Z3033 57),(R Z5645 u96 96),(R (R Z7801 u99 99) u116 116)⟩,⟨Z1495,Z3563,(R Z6002 u99 99),Z1495⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z2186 u108 108),Z5227,(R Z6436 u108 108)⟩,⟨(R u1 Z817 1),(R (R Z2665 u99 99) u119 119),(R Z5512 u96 96),(R Z6861 u116 116)⟩,⟨(R Z1203 u20 20),(R u126 Z3199 126),(R Z5707 u127 127),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z3737,(R Z6088 u108 108),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨Z440,Z2259,Z5323,(R Z6492 u119 119)⟩,⟨(R u84 Z952 84),(R u126 Z2807 126),Z5578,(R (R (R Z7276 u75 75) u99 99) u116 116)⟩,⟨Z1336,(R u64 (R u62 Z3278 62) 64),(R Z5842 u127 127),Z1336⟩,⟨Z1752,Z3866,(R Z6184 u75 75),Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z4826 u12 12) u96 96),(R Z6284 u111 111)⟩,⟨(R (R Z647 u69 69) u79 79),Z2404,Z5427,(R Z6614 u108 108)⟩,⟨Z1054,(R u121 Z2956 121),(R Z5632 u96 96),(R Z7772 u108 108)⟩,⟨(R u84 Z1422 84),Z3425,Z5968,(R u84 Z1422 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2089 57),(R (R Z4893 u12 12) u127 127),(R Z6374 u99 99)⟩,⟨(R u7 Z720 7),(R (R Z2585 u54 54) u58 58),Z5483,(R (R Z6710 u116 116) u119 119)⟩,⟨Z1125,(R u121 Z3048 121),(R (R Z5649 u96 96) u127 127),(R (R (R Z7829 u99 99) u108 108) u119 119)⟩,⟨(R u126 Z1533 126),Z3581,(R Z6026 u119 119),(R u126 Z1533 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z2196,(R Z5243 u96 96),(R Z6446 u119 119)⟩,⟨(R u65 Z849 65),Z2671,(R Z5516 u96 96),(R (R Z6879 u108 108) u116 116)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R u126 Z3210 126) u128 128),(R Z5787 u127 127),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z1614,Z3763,(R Z6104 u75 75),Z1614⟩⟩,⟨⟨Z483,(R Z2266 u12 12),Z5336,(R Z6512 u101 101)⟩,⟨(R u84 Z999 84),(R u126 Z2815 126),(R Z5585 u127 127),(R Z7366 u108 108)⟩,⟨Z1346,Z3325,Z5854,Z1346⟩,⟨Z1760,(R Z4319 u96 96),(R Z6200 u75 75),Z1760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1820,(R Z4746 u12 12),(R (R Z6232 u75 75) u119 119)⟩,⟨Z583,(R (R Z2342 u101 101) u111 111),(R Z5350 u96 96),Z6536⟩,⟨(R u84 Z1008 84),Z2830,(R Z5608 u96 96),(R (R Z7472 u99 99) u116 116)⟩,⟨Z1363,Z3359,(R Z5862 u127 127),Z1363⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z4832 u12 12) u96 96),Z6304⟩,⟨Z663,Z2461,(R Z5437 u96 96),(R (R Z6644 u99 99) u111 111)⟩,⟨(R (R Z1075 u69 69) u87 87),(R u121 Z2962 121),(R (R Z5637 u96 96) u127 127),(R (R Z7783 u101 101) u108 108)⟩,⟨(R u84 Z1435 84),Z3498,Z5982,(R u84 Z1435 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 Z2119 121),Z5200,Z6404⟩,⟨(R Z779 u12 12),Z2619,Z5499,Z6848⟩,⟨(R u7 Z1135 7),(R (R Z3120 u108 108) u128 128),(R Z5692 u127 127),(R (R (R Z7849 u108 108) u111 111) u116 116)⟩,⟨Z1554,Z3645,Z6052,Z1554⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z2240 u75 75) u99 99) u108 108) u111 111),(R Z5291 u127 127),(R Z6466 u99 99)⟩,⟨(R u84 Z903 84),Z2680,Z5561,(R (R Z7156 u99 99) u116 116)⟩,⟨(R u121 Z1268 121),(R u64 (R u62 Z3265 62) 64),Z5828,(R u121 Z1268 121)⟩,⟨Z1712,Z3823,Z6132,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1827,(R (R Z4786 u12 12) u96 96),Z6248⟩,⟨(R (R Z595 u75 75) u108 108),(R u126 Z2384 126),Z5413,(R Z6568 u119 119)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z2926 u116 116) u119 119) u128 128),(R Z5618 u96 96),(R Z7603 u116 116)⟩,⟨(R Z1393 u75 75),Z3384,(R Z5870 u127 127),(R Z1393 u75 75)⟩⟩,⟨⟨(R u65 Z68 65),(R u104 (R u103 Z2064 103) 104),(R (R (R Z4837 u12 12) u96 96) u127 127),(R Z6328 u101 101)⟩,⟨Z689,(R u57 Z2518 57),Z5445,(R (R Z6652 u99 99) u119 119)⟩,⟨Z1082,(R u126 (R u121 Z2997 121) 126),(R (R Z5642 u96 96) u127 127),(R (R Z7794 u111 111) u116 116)⟩,⟨Z1461,Z3517,Z5992,Z1461⟩⟩,⟨⟨Z268,Z2180,Z5218,(R Z6422 u99 99)⟩,⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z2660 u99 99) u116 116) u119 119),Z5504,(R Z6854 u116 116)⟩,⟨(R u7 Z1146 7),(R u126 (R u121 Z3157 121) 126),Z5699,(R u7 Z1146 7)⟩,⟨Z1569,Z3725,Z6068,Z1569⟩⟩,⟨⟨(R u1 Z392 1),Z2247,(R Z5309 u127 127),(R Z6484 u111 111)⟩,⟨(R Z940 u20 20),(R (R Z2766 u101 101) u119 119),Z5573,(R (R Z7261 u75 75) u108 108)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u64 (R u62 Z3275 62) 64),(R Z5834 u127 127),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1740,Z3840,(R Z6172 u75 75),Z1740⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1834,(R (R Z4812 u12 12) u127 127),Z6264⟩,⟨Z625,(R u126 Z2393 126),Z5423,(R Z6596 u116 116)⟩,⟨Z1044,(R u121 Z2951 121),(R Z5625 u96 96),(R (R Z7630 u111 111) u116 116)⟩,⟨Z1401,Z3412,Z5956,Z1401⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u104 (R Z2082 u72 72) 104),(R (R Z4875 u12 12) u127 127),Z6360⟩,⟨(R u7 Z710 7),Z2560,Z5474,(R (R Z6694 u108 108) u116 116)⟩,⟨Z1108,(R u57 Z3034 57),(R (R Z5646 u96 96) u127 127),(R (R Z7813 u108 108) u116 116)⟩,⟨Z1496,Z3566,(R Z6008 u101 101),Z1496⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z2187,Z5231,(R Z6440 u111 111)⟩,⟨(R u1 Z823 1),Z2667,(R Z5513 u96 96),(R (R Z6865 u99 99) u108 108)⟩,⟨(R Z1205 u20 20),(R u126 Z3204 126),(R Z5737 u127 127),(R Z1205 u20 20)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z3738,(R Z6092 u111 111),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩⟩,⟨⟨(R Z461 u12 12),Z2263,(R Z5326 u127 127),Z6496⟩,⟨(R (R Z969 u67 67) u87 87),(R u126 Z2809 126),(R Z5580 u127 127),(R (R (R Z7277 u75 75) u99 99) u119 119)⟩,⟨Z1337,(R u64 (R u62 Z3279 62) 64),(R Z5849 u127 127),Z1337⟩,⟨Z1754,Z3868,(R Z6188 u75 75),Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1876,(R (R Z4828 u12 12) u96 96),(R Z6288 u116 116)⟩,⟨(R (R Z649 u69 69) u79 79),Z2413,(R Z5432 u96 96),(R Z6622 u116 116)⟩,⟨Z1067,(R u121 Z2957 121),(R Z5633 u96 96),(R (R Z7778 u99 99) u108 108)⟩,⟨Z1424,Z3427,Z5972,Z1424⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u57 Z2095 57),(R (R Z4897 u12 12) u127 127),(R Z6380 u101 101)⟩,⟨(R u7 Z722 7),(R (R Z2586 u54 54) u58 58),(R Z5487 u127 127),(R (R Z6712 u116 116) u119 119)⟩,⟨Z1126,Z3071,(R Z5650 u96 96),(R (R (R Z7830 u99 99) u111 111) u116 116)⟩,⟨(R u126 Z1535 126),Z3589,(R Z6028 u119 119),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 Z335 7),Z2198,(R (R Z5246 u96 96) u127 127),(R Z6448 u119 119)⟩,⟨Z859,Z2672,(R Z5517 u96 96),(R (R Z6881 u111 111) u116 116)⟩,⟨(R u57 Z1239 57),(R u64 Z3219 64),(R Z5801 u127 127),(R u57 Z1239 57)⟩,⟨(R u64 Z1615 64),Z3775,Z6112,(R u64 Z1615 64)⟩⟩,⟨⟨Z487,Z2295,(R Z5339 u127 127),(R Z6520 u108 108)⟩,⟨(R u84 Z1001 84),(R u126 Z2818 126),(R Z5596 u96 96),(R Z7368 u116 116)⟩,⟨Z1347,Z3326,Z5855,Z1347⟩,⟨Z1762,(R Z4457 u96 96),(R (R Z6208 u75 75) u99 99),Z1762⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12599 ok12599)
