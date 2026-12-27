import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26211 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026915282100977708) (lf 155653) (lf 155653)) (node (lf 1351817) (lf 94566456229932) (lf 1351817) (lf 1351817)) (node (lf 1053954476615417994) (lf 1117002667207360584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1666396739890462770) (lf 130851011411976) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 1008916276754251848) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 8855401024664405458996) (lf 12819243183) (lf 12819243183)) (node (lf 8855378520966094717072) (lf 1053968765098475622) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1040449) (lf 13959299092) (lf 1040449) (lf 1040449))) (node (node (lf 29138736029701) (lf 9150359763266782461976) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 101166076067876) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 810733699129049116) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 963882476215304256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2040009) (lf 1130525565012131902) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 882809986475393086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 100064886784054) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 8855473077860397006892) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 116556688998484) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 738667310608580620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 1080980467862077524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 9150666023434607001652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 8781397859094644441110) (lf 3449251) (lf 3449251))) (node (node (lf 819738705199775878) (lf 8855256894083166552088) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 66524816023605) (lf 102260621705274) (lf 66524816023605) (lf 66524816023605)) (node (lf 105785658228184424664121374) (lf 1130534358689366042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424567) (lf 7231979452087373643814) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 1026906483658850332) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1008923970718318656) (lf 15235326147) (lf 15235326147)) (node (lf 16175177963) (lf 1130534363252768862) (lf 16175177963) (lf 16175177963)) (node (lf 3506539) (lf 15972810840) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 1053944576715079738) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 8855256909476329340980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 1008923972731666518) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 8781532961585907662860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 8456454155) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 954863182198341686) (lf 3959840787) (lf 3959840787)) (node (lf 122060220809366) (lf 1130488178260787212) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293455) (lf 10067050518) (lf 3293455) (lf 3293455))) (node (node (lf 10330573028832560988180) (lf 1053925882802470936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 16845684774) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 11409227818) (lf 3408201) (lf 3408201))) (node (node (lf 12148121765) (lf 1026906485403975708) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 1080987063388209216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 7453160220494521352200) (lf 69826438324327) (lf 69826438324327)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 126452897726528) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707655931444491223180) (lf 1053941275965259828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 1026943868799320160) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056413) (lf 792723697592205332) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 128652189614186) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 918834387998048310) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332377) (lf 138000520839188) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 828746999737548826) (lf 3326235) (lf 3326235))) (node (node (lf 102814874558611) (lf 963853891597418520) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 8855473085556978401338) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012121219110) (lf 16845766704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 936845485422542896) (lf 3539285) (lf 3539285))) (node (node (lf 8486322024707295297670) (lf 837764092986343468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 136347898544192) (lf 114362699776136) (lf 114362699776136)) (node (lf 7584210993) (lf 96766150443016) (lf 7584210993) (lf 7584210993)) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 1515657) (lf 9150503889449974857772) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 1117004865827717196) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1071931485487562760) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 109960223506504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 98964502954036) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1080992561886003306) (lf 5839167571) (lf 5839167571)) (node (lf 925793) (lf 114355115524116) (lf 925793) (lf 925793))) (node (node (lf 83417800140907063963435012) (lf 7379508360984463310872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 9150611981338590085174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 12819316910) (lf 1035940071326974016) (lf 12819316910) (lf 12819316910)) (node (lf 1630363545429098570) (lf 16845979722) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 909831584239665214) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 100064887291958) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 9150638997438796218412) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 9150611997831264501844) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 7453250294686092181516) (lf 2007221) (lf 2007221))) (node (node (lf 385035) (lf 1008923973335646294) (lf 385035) (lf 385035)) (node (lf 132503030849709) (lf 7527109351664846848054) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1103483072902791176) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 792716003695263766) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 7822257240352062128152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 1053944574500143162) (lf 12416639157) (lf 12416639157)) (node (lf 123160269340878) (lf 1103483074781839396) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440955) (lf 114360350015526) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 85770363207708) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 1080981565829988416) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177957) (lf 630578720528236552) (lf 16175177957) (lf 16175177957)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 112155286831115) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 7822257255745224917044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1117010363788755030) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 122055186694156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 1026920777310011446) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1130500272888872972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 90170288537626) (lf 3162391) (lf 3162391))) (node (node (lf 12416393353) (lf 7822320290746845429784) (lf 12416393353) (lf 12416393353)) (node (lf 1414162721943142426) (lf 9150548933142830039098) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 999892582073565226) (lf 3293515) (lf 3293515))) (node (node (lf 99517413499013) (lf 1053928083168247836) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 1080989262411497536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110621361578709332567638062) (lf 7010456377123196321800) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3219847))) (node (node (node (lf 13490004101) (lf 131948912050183) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 7822320306140008218676) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1080987064327864416) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 828755793682972692) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 136347898544135) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925874) (lf 954863185017077814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769417) (lf 2056212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 8191210137324945391642) (lf 3522845) (lf 3522845))) (node (node (lf 102264984453258) (lf 1008889887871205400) (lf 102264984453258) (lf 102264984453258)) (node (lf 851282596235411612) (lf 1053944575842664506) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 16711999717) (lf 1130525564072607792) (lf 16711999717) (lf 16711999717)) (node (lf 3490135) (lf 855785090176237624) (lf 3490135) (lf 3490135))) (node (node (lf 1368229) (lf 8633913990591875072044) (lf 1368229) (lf 1368229)) (node (lf 58829979639883) (lf 8855392028460266979400) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194321) (lf 101164197019656) (lf 16175194321) (lf 16175194321)) (lf 963856091224653852)))) (node (node (node (node (lf 1138821) (lf 954862082686615563) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 8855401020266358947884) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 8855464088253328293964) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 6493929530858903093260) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 1080976068271767563) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 9150593965840568942644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 1130480481410842632) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 9150395792063801491480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 9150639002936354357302) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326257) (lf 8781532974780047196196) (lf 3326257) (lf 3326257))) (node (node (lf 15100747921) (lf 7822257242551085383708) (lf 15100747921) (lf 15100747921)) (node (lf 4362592313) (lf 963886874261880896) (lf 4362592313) (lf 4362592313)) (node (lf 13355938164155175485482) (lf 16846143582) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539301) (lf 114362363281476) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 102263910039610) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 6863008549512073887796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 9150621005030519259220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 7010591487311040937996) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 117656200593419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 8264979114614571089974) (lf 16174686353) (lf 16174686353)) (node (lf 134155184283844) (lf 16442785800) (lf 134155184283844) (lf 134155184283844)) (node (lf 3178765) (lf 8781478923887937257494) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 900803493190172696) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 900822186095870010) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 1130514568150859812) (lf 6510338129) (lf 6510338129)) (node (lf 3211583) (lf 6789194546121779052586) (lf 3211583) (lf 3211583))) (node (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 55530236715013) (lf 125351037190208) (lf 55530236715013) (lf 55530236715013)) (node (lf 15906676909) (lf 855758700151996424) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 73735) (lf 117656804573248) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 900818886352961588) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1080990361923141722) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147449) (lf 828744798566531092) (lf 8121147449) (lf 8121147449))) (node (node (lf 5435957257) (lf 123153758814219) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 1116992771199598646) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 16845471756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 747682206444732442) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 900803496814116888) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911211163) (lf 1053944574500356154) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719848542244) (lf 1130514568553513002) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178833) (lf 104465416306736) (lf 3178833) (lf 3178833))) (node (node (lf 10846928735012479320070) (lf 8264952087519248678956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 1080990361923141696) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 90169080578056) (lf 132507192090799) (lf 132507192090799)) (lf 900803497418096664))) (node (node (node (lf 1138699) (lf 136348502523968) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8265060178308352278580) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1035953267077333092) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126034063100707004) (lf 12348489748) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3422773267) (lf 6641530511643681980440) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 8634040096878999814198) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173080) (lf 1130488178931875862) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3227943) (lf 91270471270436) (lf 3227943) (lf 3227943))) (node (node (lf 156132597514252) (lf 8855473066865280729112) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823350956091) (lf 963880277192015936) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040039) (lf 1130514569493037112) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 8781532985775163473976) (lf 3391835) (lf 3391835))) (node (node (lf 12416508041) (lf 918828887084367916) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 9150548940839411433544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 7453340364479616499720) (lf 16175177905) (lf 16175177905)) (lf 85770362912779)))) (node (node (node (node (lf 1204359) (lf 1080962874132037643) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 1008900882987483180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 9150639015030982262860) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 1008922873824018516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 1130488177992351752) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 738672808166719510) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 7527091320773662916632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558553) (lf 1116992771602710582) (lf 35737953558553) (lf 35737953558553)) (node (lf 69825364451407) (lf 16845586458) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 999889283538681892) (lf 3473717) (lf 3473717))) (node (node (lf 15033630864) (lf 900805692213428252) (lf 15033630864) (lf 15033630864)) (node (lf 1597507) (lf 1080980466318344256) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234498218) (lf 1130534361910591562) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359083) (lf 13556711498) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 102263910252602) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 819754094268170292) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1053958869493825620) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 7453340366678639755276) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 136347495645195) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 137997836812296) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162383) (lf 8781505945485701529622) (lf 3162383) (lf 3162383))) (node (node (lf 31337759285257) (lf 83568924033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614280857) (lf 8633995063081749282874) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709958095056) (lf 1130500274633703462) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326271) (lf 7231952432688632627242) (lf 3326271) (lf 3326271))) (node (node (lf 10773132750418740527108) (lf 85770363420700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 8456454208) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929895) (lf 6493929528659879837704) (lf 62129856929895) (lf 62129856929895)) (lf 3252619))) (node (node (node (lf 1237127) (lf 123151745286155) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 98962086821940) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 128651317035098) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708437688) (lf 82469277843476) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456909) (lf 126452293746699) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 8855337975369133785142) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 1130525561656688652) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 96767358402586) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 954846692342661144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 1008908579568877626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369543845) (lf 1103483075587145776) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 114361021104176) (lf 3391829) (lf 3391829))) (node (node (lf 11745419427) (lf 6863008545114027376684) (lf 11745419427) (lf 11745419427)) (node (lf 12101460473106039078920) (lf 1117021358502264896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1080995317913600174) (lf 6494019600652427411464) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1080947480969019403))) (node (node (node (lf 614411) (lf 8456241163) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1080989263351119972) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438225983) (lf 909831583300042772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 945853788618670227) (lf 9150287705672744402968) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638307581975) (lf 1116992771199811638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1130500273559961622) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 7231916400593078714404) (lf 3195179) (lf 3195179))) (node (node (lf 12684861595) (lf 1080947481909264408) (lf 12684861595) (lf 12684861595)) (node (lf 69823216705591) (lf 1080973869248479296) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040037) (lf 1130525564609478712) (lf 2040037) (lf 2040037)) (node (lf 3539291) (lf 130854232637496) (lf 3539291) (lf 3539291))) (node (node (lf 11879620745) (lf 1035922479140831276) (lf 11879620745) (lf 11879620745)) (node (lf 129206375243971) (lf 9150593976835685220424) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 111059801817096) (lf 974899) (lf 974899)) (lf 954857688062918700))))) (node (node (node (node (node (lf 286725) (lf 1053936877918584843) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 7822320301741961707564) (lf 12416589961) (lf 12416589961)) (node (lf 1053955576127045770) (lf 8855392030659290234956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023669) (lf 909801897425715208) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 1026930672914726923) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150548929844295155764) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 9150666050922397696102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 991345) (lf 720916) (lf 991345) (lf 991345))) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 1008906380545622070) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 1130514567211335702) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 828752497295687716) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 112156226453568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1117024664420122824) (lf 1130534361105285182) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342687) (lf 114361960628286) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597579) (lf 900819990360948790) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040053) (lf 91268860657676) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 1080980466318344203) (lf 139275) (lf 139275)) (node (lf 91882494649641645491191824) (lf 1080962875072053300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 1130496974085505032) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 9150404799263056248856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279119897) (lf 1008908577555349562) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025162959) (lf 1130494776941264932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178809) (lf 104464745218086) (lf 3178809) (lf 3178809))) (node (node (lf 3422871587) (lf 1035913683047809052) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1026938369496236096) (lf 14161633475) (lf 14161633475)) (node (lf 15906726117) (lf 5534653800828964536328) (lf 15906726117) (lf 15906726117)) (node (lf 3539307) (lf 130856782774366) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 9150404814656219037748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 1035945570495938646) (lf 14027448523) (lf 14027448523)) (node (lf 16712130775) (lf 111060070252556) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 963870381587300406) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 1130493675819008012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178773) (lf 909809594007109654) (lf 3178773) (lf 3178773))) (node (node (lf 10330573028832560988168) (lf 1080947480969347096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414164371814629418) (lf 954865384040333370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 1130514568285077542) (lf 15772459235) (lf 15772459235)) (node (lf 3457353) (lf 909820589123387434) (lf 3457353) (lf 3457353))) (node (node (lf 11611185285) (lf 8634112140179386712092) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1117015860944044096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076833871) (lf 7674521149379438624776) (lf 61030076833871) (lf 61030076833871)) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 126450682822667) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 1080962874132135988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461164236816) (lf 9150639026026098540640) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056381) (lf 90165859352596) (lf 2056381) (lf 2056381))) (node (node (lf 1450129) (lf 1117024658312331376) (lf 1450129) (lf 1450129)) (node (lf 1387139475112755220) (lf 8412670160794827784246) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426865737) (lf 138001057775636) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7231979445490303877146) (lf 3375389) (lf 3375389))) (node (node (lf 85772310036618) (lf 1116976278525394968) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058221) (lf 1035930177333149754) (lf 12685058221) (lf 12685058221)) (node (lf 1612353544697692198) (lf 1130514568956166192) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359063) (lf 999895880608448560) (lf 3359063) (lf 3359063))) (node (node (lf 11879637157) (lf 7527109346167288709164) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7453277314084833198088) (lf 62129856716849) (lf 62129856716849)) (lf 85766202163211)))) (node (node (node (node (lf 548899) (lf 94566456066059) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 918828890439909420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 112158642487372) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 9395404812) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 112156226453515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8412724202890844700724) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1117021358905032810) (lf 6107603027) (lf 6107603027)) (node (lf 925761) (lf 122052099637268) (lf 925761) (lf 925761))) (node (node (lf 83418980732527781374738436) (lf 7527082313574408159256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 1026920779055136822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7674728330355460833316) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 9150404801462079504412) (lf 6375858207) (lf 6375858207)) (node (lf 12819284142) (lf 1080976068271767616) (lf 12819284142) (lf 12819284142)) (node (lf 1630363545429098538) (lf 16846028880) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 936853182003937342) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 102258876825607) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1053936879261270060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1026937271729553492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 765688908372852748) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 1053959967663112203) (lf 647179) (lf 647179)) (node (lf 16174686383) (lf 7822257256844736544822) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364932) (lf 1130504670667014152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 7231952421693516349462) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 8633913979596758794264) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1080966172667019322) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967029966) (lf 1130504672546062372) (lf 14967029966) (lf 14967029966)) (node (lf 3473723) (lf 11140792358) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 7822320292945868685340) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1117010363385823296) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177933) (lf 675614712372822024) (lf 16175177933) (lf 16175177933)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 116557292929088) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 8633913994989921583156) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 1117015860944044122) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 909804096448970764) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 1035927976698970166) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1103483073171226636) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 7453223280784909303834) (lf 3211543) (lf 3211543))) (node (node (lf 101165338640520) (lf 8265042148516679974936) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559979) (lf 963872583295090746) (lf 105016045559979) (lf 105016045559979)) (node (lf 8634112179769926238370) (lf 1130500274902138922) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375437) (lf 101166881374256) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113556504708) (lf 1080949680932519964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1117018059967332416) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 84671522357256) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479))) (node (node (node (lf 10268844169) (lf 131950455947328) (lf 10268844169) (lf 10268844169)) (node (lf 3288719403) (lf 7896107282434980642868) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 1117015861346893920) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941725) (lf 93464394285076) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 136348502573176) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 8265105215404137693238) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287234073) (lf 138002265882644) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 107762474844186) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 8855464059666025971736) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1080966173606936634) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1130534360165761072) (lf 1892581) (lf 1892581)) (node (lf 3178841) (lf 107764488110136) (lf 3178841) (lf 3178841))) (node (node (lf 12416589991) (lf 9150422824656682041388) (lf 12416589991) (lf 12416589991)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 828737104132898824) (lf 16175194289) (lf 16175194289)) (lf 1026906483658555403)))) (node (node (node (node (lf 1204357) (lf 98962086723595) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 963864886713696300) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 82472767504396) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 1117004867103031372) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1008905281033994292) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 137997836255240) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 6272631657866327261206) (lf 3219847) (lf 3219847))) (node (node (lf 84023517438318590189256710) (lf 810731504266543128) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558581) (lf 1053942376819408950) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909938767) (lf 1130504671874973722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 114360215797796) (lf 3375413) (lf 3375413))) (node (node (lf 10470228112) (lf 837755298638151708) (lf 10470228112) (lf 10470228112)) (node (lf 4362592305) (lf 116554273030208) (lf 4362592305) (lf 4362592305)) (node (lf 131407411962059) (lf 16846274670) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359079) (lf 13154058308) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 954865384644313146) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 819754092523339828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898083468) (lf 1035944470984310868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 828739303156154380) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 123151745499147) (lf 1187979) (lf 1187979)) (node (lf 1080961229026328720) (lf 8412553067204515938358) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 16845438984) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301641) (lf 918817891968090136) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297241) (lf 900822188511789114) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321437) (lf 134701180977188) (lf 15101321437) (lf 15101321437)) (node (lf 3244351) (lf 96768432144426) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275619) (lf 9150539909450900865052) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 126450683035712) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 9126969352) (lf 15906480301) (lf 15906480301)) (lf 3424627))) (node (node (node (lf 188423) (lf 117653516058635) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 918833285130879028) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 126452293746778) (lf 53331750395977) (lf 53331750395977)) (node (lf 8120901689) (lf 855766396733407252) (lf 8120901689) (lf 8120901689))) (node (node (lf 5436219409) (lf 1053967664244621323) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 100064014368822) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1130514566540247052) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 6789167515727921758234) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 9150503878454858579992) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 1080966172667232314) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1603336999258325028) (lf 1130517867088445482) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 855780692129726512) (lf 3244369) (lf 3244369))) (node (node (lf 10847144907794593103878) (lf 8633886968994110799916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1117019159478976576) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 7453223270889304653832) (lf 132507192058031) (lf 132507192058031)) (lf 954846692946640920))) (node (node (node (lf 106507) (lf 136347495432203) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8486421107193269551156) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 8855491123045232099428) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735135) (lf 101160975794196) (lf 8523735135) (lf 8523735135))) (node (node (lf 5570256915) (lf 6862891440528599253016) (lf 5570256915) (lf 5570256915)) (node (lf 34638441930791) (lf 8855401025763917086774) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7231889378995314442276) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 9150620972045170425880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 109957203165248) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892553) (lf 1130517868027969592) (lf 1892553) (lf 1892553)) (node (lf 3440987) (lf 114361557975096) (lf 3440987) (lf 3440987))) (node (node (lf 1515687) (lf 963864884029161516) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 963880279876485192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16174948529) (lf 855758701897170952) (lf 16174948529) (lf 16174948529)) (lf 837764092583575559)))) (node (node (node (node (lf 1335431) (lf 98964502642699) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8855464070661142249516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 1117004866230616140) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 84671790792716) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 1008922871206674443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 9150620987438333214772) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1103472077786349576) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 8191093041535610290198) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524816023607) (lf 900822184887844922) (lf 66524816023607) (lf 66524816023607)) (node (lf 69825364451359) (lf 1130514567479771162) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 96768163708966) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 954848888547180572) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1117009263874179136) (lf 5033730115) (lf 5033730115)) (node (lf 9224444023324234301610) (lf 1130525566220091472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391851) (lf 13959364688) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 1008908580441292858) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8264961099116549947444) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 855760900920426508) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 136348770959450) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 837769594705231926) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856315822102) (lf 1130525561388253192) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3211535) (lf 107762206408726) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 1008889885857677336) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622809) (lf 9150503897146556252218) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1103483074916057126) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 855777393594843178) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 9150593952646429409308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1026943867054456896) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 6789077433839769534472) (lf 69826572574827) (lf 69826572574827)) (lf 3375481))) (node (node (node (lf 1368199) (lf 125351036977159) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 1008905279020466228) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 131949851967578) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056427) (lf 855768595756695572) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 1080992560946429963) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 7822338321638029361206) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 137999044263956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 792718202718519322) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 8265105198911463276568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 9150611983537613340730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 1130504673351368752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 11811881008) (lf 3424597) (lf 3424597))) (node (node (lf 12282290339) (lf 819749694476828716) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 128651317035072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317645164718) (lf 93467615510536) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 774704900767711243))) (node (node (node (lf 1155211) (lf 9329164352) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 9150539922645040398388) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1117018060370149476) (lf 132506252353681) (lf 132506252353681)) (node (lf 1040505) (lf 104459510726676) (lf 1040505) (lf 1040505))) (node (node (lf 29138736029715) (lf 702645113209454616) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 100064014581814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 1103483073842315286) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 96768029491236) (lf 3244331) (lf 3244331))) (node (node (lf 12684861581) (lf 1116976278928293912) (lf 12684861581) (lf 12684861581)) (node (lf 69823216705567) (lf 1117002666804314176) (lf 69823216705567) (lf 69823216705567)) (node (lf 16712081609) (lf 16845881406) (lf 16712081609) (lf 16712081609)) (node (lf 3244383) (lf 909828285704781880) (lf 3244383) (lf 3244383))) (node (node (lf 1450149) (lf 1053936877918748716) (lf 1450149) (lf 1450149)) (node (lf 129206509461699) (lf 9150611991234194735176) (lf 129206509461699) (lf 129206509461699)) (node (lf 811091) (lf 114358336749576) (lf 811091) (lf 811091)) (lf 954857684640038923))))) (node (node (node (node (node (lf 548869) (lf 1053936880133685292) (lf 548869) (lf 548869)) (node (lf 1515697) (lf 8486403088396713525292) (lf 1515697) (lf 1515697)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 936823495189987336) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1035926877187555380) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609772716176) (lf 1080990362862747750) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 991329) (lf 14898937876) (lf 991329) (lf 991329))) (node (node (lf 46731190509573) (lf 6862999526919656341528) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 137998776336406) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 7231979450987862016036) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 810733703289798684) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192430) (lf 1008918473160097856) (lf 105015844192430) (lf 105015844192430)) (node (lf 1925227) (lf 16443277380) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 12751405118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 954863185889493046) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 1035922480751755308) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 1008922873220038740) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 747674509863337996) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 116556688949259) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 1116991672091082804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522515988) (lf 1103478674856214536) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3383707) (lf 765694405930991638) (lf 3383707) (lf 3383707))) (node (node (lf 7896026202252887867526) (lf 819738703521300504) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 1026922976333267002) (lf 66524816023577) (lf 66524816023577)) (node (lf 123160269340878) (lf 1130496975964553252) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 855775194571587622) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 1080949679992602652) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1035945568885194816) (lf 15235375299) (lf 15235375299)) (node (lf 15906726093) (lf 76974940848136) (lf 15906726093) (lf 15906726093)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 102263910547514) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 819754096684089396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1053959969005453398) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 114358605185036) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837190414745734) (lf 1026943867054456843) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550840499) (lf 100061598449718) (lf 12550840499) (lf 12550840499)) (node (lf 135254360342678) (lf 1130494775330652172) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195157) (lf 936831191771381782) (lf 3195157) (lf 3195157))) (node (node (lf 10268893321) (lf 1116976278525181976) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814629402) (lf 963872580879171642) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 1130517866820010022) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 8191264189316566958122) (lf 3490121) (lf 3490121))) (node (node (lf 12148056197) (lf 8855473069064303984668) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 123153758814272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076833839) (lf 675614716802023432) (lf 61030076833839) (lf 61030076833839)) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 128649974513675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 1116991671687970868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 1053965466563592288) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 91265370996756) (lf 2007277) (lf 2007277))) (node (node (lf 1712273) (lf 131950456062064) (lf 1712273) (lf 1712273)) (node (lf 103915996995749) (lf 8855392018564662329398) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972287513) (lf 138001460477972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 7453340374375221149722) (lf 3440925) (lf 3440925))) (node (node (lf 102265051635850) (lf 83571340165144) (lf 102265051635850) (lf 102265051635850)) (node (lf 12685058205) (lf 8855491099955487916090) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 1130517867491098672) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 7231979461982978293816) (lf 3408215) (lf 3408215))) (node (node (lf 12416508069) (lf 837764094731173932) (lf 12416508069) (lf 12416508069)) (node (lf 50032947060803) (lf 9150503904843137646664) (lf 50032947060803) (lf 50032947060803)) (node (lf 7583965233) (lf 792708307113869320) (lf 7583965233) (lf 7583965233)) (lf 85771235622940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98960341893131) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 9150593979034708475980) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 6051207673089068548108) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 1026932871938015243) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 8486511179185817124916) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1117024657439916144) (lf 6107619411) (lf 6107619411)) (node (lf 794689) (lf 7010456384819777716246) (lf 794689) (lf 794689))) (node (node (lf 1237015) (lf 7822230218754297856024) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855473083357955145782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1130494776270176282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 882795692824231972) (lf 3244337) (lf 3244337))) (node (node (lf 15100780697) (lf 819740902544556060) (lf 15100780697) (lf 15100780697)) (node (lf 105015844192430) (lf 1117004865827602496) (lf 105015844192430) (lf 105015844192430)) (node (lf 1630363545428901930) (lf 2007128) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457381) (lf 999903577189843006) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 102263641604154) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1080958477025542188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 8634112170965712289876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 96766418878476) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 1080981567373705302) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 7896044233139708969014) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283858) (lf 1103486371437723656) (lf 134155184283858) (lf 134155184283858)) (node (lf 3260681) (lf 101165136543766) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 9150422813661565763608) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 1116994970222854202) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 936839987864404006) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 117656200593472) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177901) (lf 792708304429285384) (lf 16175177901) (lf 16175177901)) (lf 3482023))) (node (node (node (lf 882795696314450053) (lf 116553870213131) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 95119232770189) (lf 9150422829054728552500) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1117018059967332442) (lf 16040845519) (lf 16040845519)) (node (lf 1117028512710705334) (lf 999876089399148556) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1053942375476887606) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1130504670935449612) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 738675007189975066) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 8855337958876459368472) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1008908577555562554) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 1130507971483648042) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 828759094365454384) (lf 3457357) (lf 3457357))) (node (node (lf 56628540137507) (lf 1116978477951549468) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 125352782102592) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090855) (lf 7674539163777948139528) (lf 132507192090855) (lf 132507192090855)) (lf 3383707))) (node (node (node (lf 13490135177) (lf 131948912050187) (lf 13490135177) (lf 13490135177)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 8634112179761805312100) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 96762929217556) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 136347898544139) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574692) (lf 8412679167994082541622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769369) (lf 138003608223764) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 10335485978) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 9150611964845915668504) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1116994970625966138) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712081639) (lf 1130507972423172152) (lf 16712081639) (lf 16712081639)) (node (lf 3342681) (lf 882806687940509752) (lf 3342681) (lf 3342681))) (node (node (lf 11879637129) (lf 837764097147093036) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 954873080621727816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 7231979435594699227144) (lf 132507191877809) (lf 132507191877809)) (lf 1080949679992307723)))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1035922479141044268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 1026932873683042380) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 675616915825278988) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 112158642372619) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 8486529193584326639668) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1103464381204840456) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 6493992586751244533782) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 6863008534118911098904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 9150666024534118629430) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 1130507970409906202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 11006574628) (lf 3391797) (lf 3391797))) (node (node (lf 15033663640) (lf 9150422815860589019164) (lf 15033663640) (lf 15033663640)) (node (lf 4362543153) (lf 1008922871206674496) (lf 4362543153) (lf 4362543153)) (node (lf 131407411765419) (lf 1130517869235929162) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408231) (lf 122058944790596) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 963872583899070522) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7822239241346715402292) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8855491114249139077204) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7231979437793722482700) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 128649974726667) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 855766398478565398) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 954846689523925016) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 7822338323837052616762) (lf 12416622745) (lf 12416622745)) (node (lf 15101321425) (lf 1130534359360454692) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 7453277332776530870314) (lf 3277119) (lf 3277119))) (node (node (lf 55528894341157) (lf 954848891365916700) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 131948912263232) (lf 117111747289283) (lf 117111747289283)) (node (lf 8855504637150434525356) (lf 74772696432648) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506547))) (node (node (node (lf 319495) (lf 6040322059) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 954862082686713908) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 1080992560946430042) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693419988264353848) (lf 10066509844) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 9731940489) (lf 1080989262411497483) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1130517865075179532) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490073) (lf 7010528444612839030810) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 8265096191712208519192) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 102263037837370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 195719848296484) (lf 1130525563669954602) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342673) (lf 107763951239216) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912193109417990) (lf 9150395803058917769260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477229061658452036) (lf 126452293746752) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1080995317913796814) (lf 91268592222216) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 963853892201398296))) (node (node (node (lf 221195) (lf 136348770959424) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 1053967665586847844) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735103) (lf 882809985133166612) (lf 8523735103) (lf 8523735103))) (node (node (lf 10403111059) (lf 702645109048705048) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 9150548930943806783542) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275530) (lf 1130494776001740822) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309863) (lf 93469494558756) (lf 3309863) (lf 3309863))) (node (node (lf 156132597465100) (lf 1035911485635477528) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823350956087) (lf 1008916274136809536) (lf 69823350956087) (lf 69823350956087)) (node (lf 16712081637) (lf 134702523154488) (lf 16712081637) (lf 16712081637)) (node (lf 3473755) (lf 12348751928) (lf 3473755) (lf 3473755))) (node (node (lf 1368201) (lf 94564040310828) (lf 1368201) (lf 1368201)) (node (lf 113813212455107) (lf 1117002666804461640) (lf 113813212455107) (lf 113813212455107)) (node (lf 1085498367919390896) (lf 8781505937789120135176) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94562295316491)))) (node (node (node (node (lf 1597575) (lf 837769595577647158) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 1026915281496997932) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 9150548947436481200212) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 693631314334793740) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 1026937269984591883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1035926878798266420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 963886882651390098) (lf 1130493675550572552) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3318163) (lf 91269531746326) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279136281) (lf 954865381221597242) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364418639) (lf 1130517866014703642) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 101166210285606) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 85767947288604) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 116556688949312) (lf 13624713411) (lf 13624713411)) (node (lf 9224435015574619766954) (lf 1130534362313244752) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441003) (lf 122059750096976) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 1053944574500093959) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1080980467258097748) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 8456454151) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 900819985864589366) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 1130534357481406472) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 882787996242837526) (lf 3244303) (lf 3244303))) (node (node (lf 48932092846101) (lf 1026904284635594776) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116994424628740248) (lf 954865381624414266) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7181475939) (lf 1130504672680280102) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 7453367404769078444074) (lf 3522881) (lf 3522881))) (node (node (lf 11611185315) (lf 1008892086894460956) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 1035951066443415616) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574823) (lf 7010438362724686807048) (lf 69826572574823) (lf 69826572574823)) (lf 3408249))) (node (node (node (lf 1122313) (lf 125351036977163) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1026919677798383668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 136347898544218) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056379) (lf 84668301131796) (lf 2056379) (lf 2056379))) (node (node (lf 1187977) (lf 1117021359777448042) (lf 1187977) (lf 1187977)) (node (lf 1387139475112869924) (lf 918834385582129206) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287332425) (lf 137999849668628) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7010591495007622332442) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 8855401009271242670104) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107381) (lf 1026922978078392378) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 122057602613296) (lf 3473749) (lf 3473749))) (node (node (lf 12282355879) (lf 8633895976193365557292) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 1117024657037197376) (lf 13490495625) (lf 13490495625)) (node (lf 1076488969238724782) (lf 765686709349597192) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 810733698323546123))) (node (node (node (lf 1269899) (lf 954873081225707592) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 954862085505450036) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966728) (lf 8855491124144743727206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1040497) (lf 13153894420) (lf 1040497) (lf 1040497))) (node (node (lf 29139004497941) (lf 7379472332187444281368) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 8412724203990356328502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287405265141786) (lf 1130504671606538262) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 792723700276658212) (lf 3309867) (lf 3309867))) (node (node (lf 14832345229) (lf 8486276978811053899804) (lf 14832345229) (lf 14832345229)) (node (lf 96111964126363120197550110) (lf 109959619084352) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040049) (lf 1130514569895690302) (lf 2040049) (lf 2040049)) (node (lf 3277151) (lf 999900278654959672) (lf 3277151) (lf 3277151))) (node (node (lf 12416491657) (lf 1080958476085624876) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 9150620998433449492552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 9127526408) (lf 811059) (lf 811059)) (lf 963864887317676076))))) (node (node (node (node (node (lf 286739) (lf 1080958476085461003) (lf 286739) (lf 286739)) (node (lf 1450121) (lf 918828888023990316) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 963882478899740748) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 999873890375893000) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 1080973870792310856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1116991671688183860) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1117019159881777254) (lf 1728595) (lf 1728595)) (node (lf 991297) (lf 111056580591636) (lf 991297) (lf 991297))) (node (node (lf 46732801187861) (lf 810731500105793560) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8855464076158700388406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1130525562327777302) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 104464611000356) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 819740898383806492) (lf 4228112407) (lf 4228112407)) (node (lf 12819316918) (lf 1026932871938015296) (lf 12819316918) (lf 12819316918)) (node (lf 61030076604459) (lf 16845930564) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 122058542137406) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1080963973643681803) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 8855491092258906521644) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 8855464092651374805076) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 93467883945996) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 117656804606038) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 837769590544482358) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1130500272620437512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 96767089967126) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 837753097870065688) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11511056563710617616408) (lf 1035930175722225722) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15034212558) (lf 1130500274499485732) (lf 15034212558) (lf 15034212558)) (node (lf 3391803) (lf 107763280150566) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 1116978477548437532) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1053959967663112256) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 109960223064128) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 837768491032854580) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 1080981566769725526) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 9395961868) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1008906378532094006) (lf 12148170915) (lf 12148170915)) (node (lf 135254830145686) (lf 1130496974353940492) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227925) (lf 999881586957287446) (lf 3227925) (lf 3227925))) (node (node (lf 12416393367) (lf 83571339952152) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814563866) (lf 8855401027962940342330) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442819) (lf 1130525563401519142) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 936842186887659562) (lf 3195211) (lf 3195211))) (node (node (lf 15369412773) (lf 1035913684658733084) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1035953265466703936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 8781325793804024987656) (lf 69826438324303) (lf 69826438324303)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 128652189450304) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488437388) (lf 98964502741044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595533) (lf 9150666047623862812768) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007261) (lf 792726996127137812) (lf 2007261) (lf 2007261))) (node (node (lf 14027202705) (lf 131949851967499) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 9150539923744552026166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865689) (lf 2007060) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490077) (lf 855768597501820954) (lf 3490077) (lf 3490077))) (node (node (lf 837755303000948874) (lf 9150593950447406153752) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12684992669) (lf 9150639005135377612858) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 138000521166896) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 104465953177656) (lf 3424599) (lf 3424599))) (node (node (lf 11208532105) (lf 8486340038001930223660) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 8781442887394336833544) (lf 16175194349) (lf 16175194349)) (lf 954848891969896476)))) (node (node (node (node (lf 1106053) (lf 918833285130780683) (lf 1106053) (lf 1106053)) (node (lf 32438613270563) (lf 8486466138791496826924) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495239061920104460) (lf 1008918475173527628) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 6272568601973985820684) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136196747268) (lf 1053954470104891403) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 8855446060660679245876) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1103458883646619656) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 693636811892932630) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 8855247886883911794712) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1035927978309894198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 8191237164420267802660) (lf 3309873) (lf 3309873))) (node (node (lf 15100780689) (lf 837755296893321244) (lf 15100780689) (lf 15100780689)) (node (lf 35738356228145) (lf 112158642372672) (lf 35738356228145) (lf 35738356228145)) (node (lf 1630361895557480490) (lf 2056280) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506533) (lf 1071961172301512766) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 102258876825611) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 1116987274044571692) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132620) (lf 8855473099850629562452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 792710506137124876) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 1117010364392734806) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 837769592289312822) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098999269653364932) (lf 1130507969201946632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 828744800714293270) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 837753102030815256) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 102263037624378) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 16845668388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 999890383050309670) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 900805695837372444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 123151745499200) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676941) (lf 828737101985120264) (lf 15906676941) (lf 15906676941)) (lf 3359091))) (node (node (node (lf 1105927) (lf 116557561364544) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 837768495193604148) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1053968763756265562) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1071933684510818316) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1080963973643763766) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1130507969470382092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 7010510430214329516058) (lf 3277079) (lf 3277079))) (node (node (lf 50029859676187) (lf 9150485864056349065240) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 1035930175722438714) (lf 103916399583387) (lf 103916399583387)) (node (lf 195719848542276) (lf 16845717546) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490125) (lf 7231979457584931782704) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 6715425585324827770924) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1053968763756265536) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090831) (lf 693629115311538184) (lf 132507192090831) (lf 132507192090831)) (lf 9328656391))) (node (node (node (lf 7379382255801213173892) (lf 131950724382784) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 900818889976905780) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579145) (lf 8855473108646722584676) (lf 132505178579145) (lf 132505178579145)) (node (lf 1810621) (lf 855785088431357972) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 136348771008632) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520925860) (lf 8486466144289054965814) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 66526426767385) (lf 138004682096660) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 999883785980543002) (lf 3211559) (lf 3211559))) (node (node (lf 156132597514260) (lf 1026904286380720152) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356244511) (lf 954873077803057216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1974503) (lf 16845832248) (lf 1974503) (lf 1974503)) (node (lf 3359067) (lf 8191237175415384080440) (lf 3359067) (lf 3359067))) (node (node (lf 1450151) (lf 900814488306450476) (lf 1450151) (lf 1450151)) (node (lf 99740291179273090748661770) (lf 8855401035659521736776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177937) (lf 104462731952136) (lf 16175177937) (lf 16175177937)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 1053941275965161483) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 94566456442924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1035940072937799756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 6272586616372495335436) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 116557292978260) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 1026919679543509044) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1130485978969063432) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 90170020102166) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 819738699360550936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279136309) (lf 1080963974583681078) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909938719) (lf 1130511268944838682) (lf 52232909938719) (lf 52232909938719)) (node (lf 3424565) (lf 909817290588504100) (lf 3424565) (lf 3424565))) (node (node (lf 15033663632) (lf 837755301054070812) (lf 15033663632) (lf 15033663632)) (node (lf 1441187619047669808) (lf 1026937269984591936) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457383) (lf 130855037943876) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 102263641817146) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 7896026217641687826484) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 9150639019429028773972) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 104463000387596) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 131948912263179) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 8633913996089433210934) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 1130517864806744072) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293453) (lf 8191210135125922136086) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846103) (lf 963853888912883736) (lf 48932092846103) (lf 48932092846103)) (node (lf 16711622837) (lf 918836584605384762) (lf 16711622837) (lf 16711622837)) (node (lf 15101305041) (lf 1130496976098770982) (lf 15101305041) (lf 15101305041)) (node (lf 3309887) (lf 792726998811541546) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275589) (lf 963856090620674076) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 136347495645248) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 1071931485487005704) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 1122439) (lf 9328869440) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 963869282075672628) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388905489) (lf 1117021358502264922) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130745) (lf 909809593067159572) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187981) (lf 125352782102539) (lf 1187981) (lf 1187981)) (node (lf 31339638579237) (lf 8265042165009354391606) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882121) (lf 137998105247756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 7453250302382673575962) (lf 3522841) (lf 3522841))) (node (node (lf 50031738707987) (lf 9150539907251877609496) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 9150593969139103825978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 1130534359763107882) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 882802289893998640) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 810742499382820908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229061188648968) (lf 1080992560946430016) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1080995317913796782) (lf 7453232278088559411208) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1008889888475185176))) (node (node (node (lf 352267) (lf 9060728896) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 918833288486420532) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353737) (lf 9150666049822886068324) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523604031) (lf 12751192084) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 7822122132363240767512) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 963870384271835190) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275482) (lf 1130496975025029142) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 765702102512386084) (lf 3162411) (lf 3162411))) (node (node (lf 10537361549) (lf 9150638986443679940632) (lf 10537361549) (lf 10537361549)) (node (lf 69823350956063) (lf 1026930672914726976) (lf 69823350956063) (lf 69823350956063)) (node (lf 1974501) (lf 138001058037816) (lf 1974501) (lf 1974501)) (node (lf 3490139) (lf 122058139484216) (lf 3490139) (lf 3490139))) (node (node (lf 12416589989) (lf 1008900880973955116) (lf 12416589989) (lf 12416589989)) (node (lf 129206509478091) (lf 109959619231816) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 107761266884616) (lf 974931) (lf 974931)) (lf 918828887084204043)))) (node (node (node (node (lf 1204363) (lf 100064618348598) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8634112148975479734316) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323589) (lf 963886876946251860) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 90169349013516) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 1053958868151468043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124835161333678124) (lf 1053941277307781172) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 1103473177297993736) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 747680007421476886) (lf 3326211) (lf 3326211))) (node (node (lf 118209782145171) (lf 8412535036313332006936) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 963872580610555962) (lf 35737953542169) (lf 35737953542169)) (node (lf 105784551419033653416149022) (lf 1130525562596212762) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 828753596807315494) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1008892084880932892) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 117653784674368) (lf 14161584323) (lf 14161584323)) (node (lf 9224444022773874507946) (lf 138003608223832) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457387) (lf 14898937944) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 1053944574500093963) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 8633895980591412068404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1117009264277127252) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 9060728922) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 918834384642506806) (lf 3959840803) (lf 3959840803)) (node (lf 135254830145746) (lf 1130485979237498892) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260687) (lf 114359276273686) (lf 3260687) (lf 3260687))) (node (node (lf 48932092846089) (lf 1035911484024553496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 8634031091878768312378) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 1130507971215212582) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 8781532978078582079530) (lf 3547567) (lf 3547567))) (node (node (lf 12148056227) (lf 9150611967044938924060) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 1053965465221333056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574799) (lf 82472499068936) (lf 69826572574799) (lf 69826572574799)) (lf 3424633))) (node (node (node (lf 40133852209157) (lf 125353654517824) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 1035926877187342388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298487312) (lf 9150612004428334268512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056429) (lf 765702099425329172) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 128651317035019) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 8412634131997808754742) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526963769429) (lf 138000118136852) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 101165404979226) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 9150548914451132366872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 8634112156672061128762) (lf 12685107373) (lf 12685107373)) (node (lf 1612353545167495266) (lf 1130511270421233712) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3490133) (lf 909823887658270768) (lf 3490133) (lf 3490133))) (node (node (lf 15503646887) (lf 819749698637578284) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 131949851967552) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 7010555456314998652936) (lf 1974385) (lf 1974385)) (lf 819740903416971292))) (node (node (node (lf 1400971) (lf 963880280480464968) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 8412679166894570913844) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 9150639029324633423974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040481) (lf 107758045659156) (lf 1040481) (lf 1040481))) (node (node (lf 46731190542357) (lf 7822194189957278826520) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 8855446061760190873654) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 1130507970141470742) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 7231952429390097743908) (lf 3375405) (lf 3375405))) (node (node (lf 990895282651873420) (lf 6715425576528734748700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96114251527134608856825886) (lf 954875276826345536) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1974473) (lf 1130517868430622782) (lf 1974473) (lf 1974473)) (node (lf 3293535) (lf 107764890763326) (lf 3293535) (lf 3293535))) (node (node (lf 1515685) (lf 1116987273641459756) (lf 1515685) (lf 1515685)) (node (lf 1053955576194228362) (lf 1080973870188331080) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 679987) (lf 122054918258696) (lf 679987) (lf 679987)) (lf 1008900880973791243))))))
set_option maxRecDepth 524288 in
private def p26211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159c6c98d61095617d450a897d210a01ec32d89c5012e0ffc061902a92fb01dc32e8d952116350c06985e303424124628815516c112ae331865f12e20834109825f140a01dc25590552102183430a85672016364c6b0827101b6407c8458a0f142a350c0d090750dde1a4c37c8217042a287c4e28c8312f9287e2dd8c530402055465a80cf2091285632d85870bc231f2507c6630cbe083412f82710cb6177c2be820112fa161c4f3cc810cf631fa4becd43196a41d40678fd6842728144b880770956415430686150ace402c6b08d930cbe197432d8a1513ce287c5128a0f0426161c2e385f501b6407c6a18d1b02aa054c824897d019e288e6418fc4940b12ac6b08d931446281421d84411b1635de7da8d909447016430b860d018e034c06780cb19aa32447da814500de004c8254a05a07225c425590550c1a18542b3900b1ac2364c502907e941f196c50f8a250b76289a502d00f2102402c13886170c1a18147da8d77047228545128a050cb212fc5118a0f0a2a135c6cf4d7780ee33146608cd91aee41d24b8d05520e625c46a750898d721f1c35849718cba196c03f8287045e25c481c50738956016432e865b1a9e01fc143822f046640e400a80d520e5421e03d804101312d7e32e865b16c616ec5af49c58cba31445b081531389320e02c8c8320e705140374c838cc61984020817e895712ac81c90131a9e402c25590392026416482a860d0c2a159c6c98d610cb6422483990871906020422183ff08de334411c8a1f144a28862dd8a20a0e7033c06590731921422683f80d301963352255d0550c1a18542b3900b1ac2364c255897120b24224846905720fd4236641901f8886407a641c2710cb6422c64180cf193232d47e28587189d422e21f8d889907420432e865b1a8234646c490750b0e1bc45af8c4f0d2e05546415089a0aa25c46a74d778de2061434b8c838d7a02c24b8c07b0cba196c143822f071a0934180820a8957415430686150ace364c6b0865f07be17d4842806d12e2198c33086190c2e1814104820107ba160417384ab19062a64617832309ce35da843c3df20ff420430686150ace197c2fa907ea10b178c6c550838cba196c63e8b6104220a82840c0551a8141fe03b82710cba196c6c5843b0bc631f46288b6104220a84384868f0d721bb4058907502aa343283ec4490a5541ee7da8d8aa0f3074c83bc19b046541d60d081d2a0e7034c1ef8d8aa0e30f7c037501f80f6196c80f506f84222d82836c0250465402e03e900a944f196c5108a270b8228b2835c0e901de400c687506980c2000408842a381a610ec1515067810e0a74832c6b320c71f2438550618102110c062470f8e1e02c282fc7b90d994176366905b8f721af2387c6bf1fa60442151c0b10bc61b04151869d8d3a1c3a82cc07500ee343a82bc0d3019e32da82ac28b20551c8e687818119ed0c9e02982db025e0c9c08887230d931f1c364505380c2401605890050d4d414632e865b035208ca827c28707114136143902aa09712fc091504984da015432e80b10d7a1a5c1c386f105e20742823d00d05e20e1a812d0250dd941160c08110a08705dc81850418cba0e1a81fc7c70dd940e6331865f0cba196c131826700fe0a1c81c503d816e0e2281dc26720730694119501d9b4210dc80e50378f921aea81ac65d20670a041c450318cba40be03e8164a05b1a3c3538060a05719741c446f38d9e1e9c379502982220184813c6c9204b1f1c35350238f921b12810c7cd0f5d404e32e865b00fe404a80fc41707fd40767da8d9c9f9f02047e741b985b600ec0dc501b8da206840e890198d3a1bd280bc0c307111e6e3e5879aa02b1bd4058869d0d81402e32e900aa0270a1c11750119f6a3682807c65d06020e1a806c1a103a1402e07a8168a0130a74803c0b10e1240163e386b8a0071974800c07d02d13ffe32e828f07113ff631383b70a0a12aa7fdc6270cb13fe608e830a9fef054c0b747158f961c527f9c6291fe53fd631d84b69fe70b0c174471f8f9a1c7a7f8c6270926141c2564fef8c4e0b141744fed8916129217dc10f05f51ece3d986008edf1b943adc7c10eb51b563b787cd0dc51a8e35186d48d4b1a943b784f49fd713dc1a28fe98eee1e143964fe78eae1d9e3e6876e8d4312dc1f3876709ea1a843b94fe5896e1d5c3b1c7cd0ec5287637287178f821c5a50dca1b0cfa28727f1c48d09ed179e2f386709fc30094013854a9fbf0a1c1154485850a08b223ec47d017212127eec4cb1fb712242514fd986aa3f5403f81a5050e08b2125c1a5049608aa7ebc2a10dda1f1c38443598cba0d7c1ac4fd58cba0d627e9c7a70d9d3f4605e80c100553f3e22484029f9b03740a281929f9711340624fc98a0210ba7e3c43708bd3f167da8fb69f8714042194fc1816a065a7dfc9ff06be2cb27dec535088a120a7ddc65b0cba2da2263c0e305651306263861109813ee629b86709f6f32d42798cba9f6702041ce8fb29f6b14d4222852681c3015c07083db00dd3ece209844307f93ec628483670ce13ebe28486709f5b1ef43c4c7cb0f11182630b86090b663eae280867088f30f9c27d446988d211e40624fa9892a125c0154fa7857a0db41a14ad783520a140f04ad58a1a123427a44d389a62b542748aea89a7134c26b8ad69f4b2eac5e184d116f5) (q (ReplayFast.packedGroup 6 0x186432d8a61159a0ca4173439b846a197c32d865d1a1e01fc118822f002a00a40d281a9016e030c134827d0512100c6858d0d1a22348468d823d00aa074403c843f19821bd404e8781080a1b043a483ef0736345c2108d1d0bea034c2f180b106f63222824c36b209241ac837837120fe07fc83f86190c1a196c566908383d20c1a83fc6630c0a18643068d0b046e344410282e720e6344c32d8a3f05b6336a837c36b0cb62c4c8378d0b046e344410286190c1a41ce0f78306a0df0dac30c860d0cb607fc1838d1303c634441c78bdaa0d7196c82d50498cb6412482dc37906da2f6a824d00b06d640e41b89048a09b402c30c860d0cb6412a824d00b0c32183432d904920970c245665049a01640e432d8acd0cb60cc433d8bd8a0731864306865b16260c241988bdb068f1a1c64542c1868a0d1c16082b92072404c11a8d15195e411c66780d502ee421a823c23b047234b40fc8d5ca073404c68a900b19fe410c6678ce5019204b4810805100c21b1635487c90d8a01f432e8ce5021205ac0b2502180623392809c65d0712403e147828102a9401e15e837906893f162f485d89f6f343c2c38d1a9b3f3edc64c4d258cb631fa691c4470189330e06a908698ff17742b785d898fb01641808120989f03740c94b618d0e280250aca1516c2331a5b3c65b07fe1a5c202802f0111289e8068d4e94471ee43784a1f825a044250bc0cf0196324250ac23d047234924f3c7b90d551a4e02a8a168d1f161c6a1420f80a602c482e811882ab41546a0820f20aa197430c860d02aa288a14fc0d3016105560ff815485371f343924155841234bc14d8d89033a364c6b0820f1a02415430686150ace0a7c32f865b01021a3c2dc86930bea113c2218697080601cc11e802702aa400c68c46938cc6197c815828704be353c11b8a268d1f3584349819d00aa364c13881d30dda1a3c3538cb30066018409a8d8e8d27033c0659057203e324214fc20f1a020a7c82a860d1b26358432e838705e21864107830b13ce014c03b82710342403437786930df2085c11b81ff1a5d279e81582871a9d1a5e32d808107fe334420b8d8a85370a6c50a86970342364c2c38b6700aa01e46b082710cba196c1c382f10662403437786930df2085c14b872397b219ec5ed429b9b261a5c2c389e716ce285421f80791ac209c414d81810e4608dc11c81ff1a16410c66147238342015450f429b80aa09c432e829a8d2f364c6b0820f00f210fc50a8b6713ce313c6918c7d202641ac02a82710cba40ac05b80c3070e0bc4197819302d61a5c8218cc7047a31fa34bc0790e46343c05886bb0d7a1a4c34b86db0d9a056c08c84f3096614ac6aa4d23a026031c06980cf0196354c6518cc700ae0524020806f00f60274236819898fb404c6918c7d0e45348e824819d18ff07fc6924c7da026337c818816b00aa09c432e865b20860e1c66382f1006e021c35886b30d1e1a4c376870b03aa0a842dc85bd1455313e5b386630cbe41340ff825e93cf2d9c50a8d93041e35844f3904d19ed279e03c82710cc6197c32d820d0b0e068410481ff192e33cc12f80cf046e279c10b8a2b0b7a1be483182a096cf083c82a865d0c3218345114b61846e330a50ac20f20aa197430c860d142a288e1858386942f00c40304a159b2641546b0904d1a6e161c331865f0cb607fc12f8d23046e28ac34089fa841f19748279055041e35023d2d065011517863e486b287bf401c150429fa0aa3502109d01f0be9083e8058213041e34646a790591b26068402a8d6104e219746c4829f142a05566c98d610cba170c2dc85c107be407c81c8cd1142e27b4065815487bf358432f865d0bea362c62d8b6b01a605560aa9048853f364c6b082710cbe197411b82391a5e3344100901f0bea362c82b843b0bc60a7c2e0821116d50a7e02a865d0cb631545b28155053702c435e86970de2411a107d00b1a32364c6a78d6120aa0a6c80590590bc2161c805865b210231f42f08587087e0f8c138820f07be1a3c38482a1053e031c067868114450f7e35c86f7042e08640cf81551a4602c410080cf1941083e2f08587087e09c432e865b046e348c10081ff194234f40678395054a1c2434787a5189e1724107867b16ca15f45b3429b9b26353c2c3843f07c6402c82c82131ac209c432d805503422d8414d83df189e1a3c38485e1054a1a043438c890afa322a627c6b90dee02c40aa821a87bf196c62c85bd189d0a6e11a900b0cb6031c06980cf01960a6c6688d8b07be31f662c8c4f98aa15f433d8c5687bf3f1484383df1905288e32f865b1f7632240a985f50afe288c4e44b61834201542c38271143f197450ac2170df21a4c3779046941f180481087868ce719cc62c4a05808e02624f3c07700aa068483a897d842e25c637785bf8f921be2255d05b0de1084e8058d931ac2415432f86150c1a159c4b88a05042616fc25585f50afa407c4be89c58b0e36224bec65b13cd16fe03b908104e2196c2f18b5f053608446408c4f1b1616fc4be80b102aa146c7da8d1e92fb420435e86970de241d46a044ab8cba196c8378c7c842728144b8807720aa420430686150ace402c6c98d6104e2197c1098d0d034241d437686ef0d1e1a4c38486f9042e161c68d901f0bea347406985e32105084e32f89710426281482a860d0c2a) (ReplayFast.packedGroup 6 0x11046c944ab89560752525c65d15f60dc45574a3fa05a1ae236ed05f0db9281600680b1206e1a424fdc6c1042a1e0437e49dd8bd6175a4e9c9d31a4109160d2824493a70d046ab497d80f6196c32e8249045d24ae14185eb0bb1238684480b091bf01fc3a442458cb6197403f82450461219e4f386b4907f0d0410a483d80ee08523dfc6630cbe196c32e826704ca1dc613e82328e93196c32e87488e4f1f2c39347598cfa2f6a129c07b01b2094c502474983520a14119469b8f021a6a2f6c5ed0bb11c963e587708def1a3463246ed8f821efa234c6c101610dee68a900b19fd0a8e3e5875883d70ae416f410185720d1207dc1eb03c6404c08080fa82cb0824657410182020a8c8058cff00a6357432d865d02d205948218025004e05ac6678ce500e6032c01b80870d661ac43e487c70d761c2c37b837b0466030c134828908060a846c18d7d0bc610fc6bf80b11f6a06246c0437b999e01cc6ae86630c0a1864306865f0cb63534131826b042e27ec0d0819f1a7e34b40f283091ada0ba44ee831313a50a8e80582a30432040433186190c1a197c187830903ba41440f2825f0dd90a8e08086630c32183432f86ed05460c3c18481dd20a228fa151c65b0cba0dea07dd0130cb6197468a80fb05460dee3a487251f750a8e8098d1501f6086632d865d043103ee07d81e31a22404c68a826f03d60bc40ee8d0d00aa11a41448d211a2209bc32d883d07262f6c1bd86791a3e3ed468e8865054520f66908d110cbe196c32e8fbb0cf2347c7da8d1d0bea20162f18b648ddb196c32e86ec88d301546879059034225f480640fba026078c0f580fb1a2a040432d865d20a211a4376c83d13d111a6331865f03d2097a10cc74916510406331865f0cb601fc03d8263100903ee686805503c634448098d1504de07ac331865f0cb619742348fbb16a227a4420883f16520dd41c78ab719e2344c37a86f106520cbc3c087b9149624ac34d86fb0432343c11980290336069413380d70326025c66d84011672040407d8d1b07ca0032234d0131912016468681e31a2234540f586190c1a1d24183832f0dda031c06780d30196064c0cc8c991a3a3304641807b08d11bb63a482f100aa09bc32d886706e20dbc4708cf10dea1bb43c087c70d821c2415085df1a16237c0584d0b8cb610d406285d901ca348421d8d1c99e3015432d865d19e1219e02a865b0cba219c14e870d0f721bc4678d00d03a241dc6874c899a1a345430c860d0cb61974678830f05f21d2455b4a3f83ca097a0f1d03503c50a56102830a83c7078c30c860d052a34543a4820520e528ae1028306907b28ac1b889fa8e93196c82d865b16260dc45664295840a0a5214bc68b19110a5680586190c1a0c240f1865b052e2b345ed8379052a33fa14bc6190c1a0c240f1865b052e0dc41b68b12852f1864306830919fe0a540fd865b1ada198c30286190c1a0b9c51f83210cb22c4214acd6d05ee07bc69f41e38cc6181430c860d0cb619747dd8b29206a0a54805820506122adc1ba8cff1ada0bdc1898d3f1496078c1734295840a0a5c68a41eb852a40d40f5438d8f720afe378900c852b07ac15f8295040a0e32392c375156d0e3668a865b0cba2ca414bcfbb0c32183432d865d06ea41cc55b42959f76198c30286190c1a196c32e900b040a0c2455b8b2906ea33fc6b6831305ee292c69f81e905cd07ae15f8fbb0c32183432d865d20261c94805838d03d6357414a8b2883d7196c32e8b29071a402c7dd86190c1a196c32e81eb052b0dd455b81f3061d07ae14b8295046a0e6c805865d0cb620fc41e8cff1a9a07ac11b8d3f1a5a06840fe821b195e339437d9021025a1ee43558060871b08d41cd900b1f761864306865b0cba0c245948ab706ea0e346ae4725857e404c32d865d1a2a34443928d13071e2ca2392cd11057e404c68a865b0cba21047dd82350e4a02dc06187491a1608dc11e8d0f198208c414480151a42027433c8d1f0a4e40e45b28299165140e632f8d1788e217d23a4c2bf20263444392865b0cba210411a81e503fa326406790491a1a030c68a8d1104de197432d883f107a3eec68782910342086c37d86f90f721f24378870b201a41d41ba855d054a177c2ea47258cba196c15f8841046a08bc687823703fe342a362c5df0bad0afe80982be85830ae416e42bf85821b146ae820505820afc68a900b20721a0482646c58582345411a839b071b353411c8748857f0b0415f87250f9a1c4c15e838d0d8a345a0f5c1e503d634b411b8d5c8d8b0bc48208235073635348058cff05ee1b1411d8748873701f432d865d07351b166b68d2d05ba07f40fb8caf0d8a3572824c1a504611b160679021201633fc67280eb025a1b143494d1785e2410469f8d1703d234b268bd00305e2410403e82350cb6197401282311a9a08dc0f78d5c8e93410c667438d85e20b0432e8d15201e0e32160c65b20b60b021cdc231004a400a160d04906d61864306865b1a2e0dc4160839b2016412a1cdc2350cb61974687839b00fe1d2268bd04906d608d432d865d11c240e48058d0f07361d260cd82308583196c16083310e450b0632d8acc857f1864306865b05820dac8248349057e0af415c839b201640e41b887491a2e07941878acc9a2f402c33186050c32183432d830905d228fa3a4c6630c0a))) (q (q (ReplayFast.packedGroup 6 0x1974122808108920ffc201840500520e741bf8d4f205a08cc118827d046a364c6b08d87087600d434b87a519b50dfe22480810cb6100c00e802906d6014432e8d4f0e9240b41198d0f04fa02c46c98d2f1a81091604685cb048a10ec21f8fb51b29091680a85cb04f6060c6a78245011a060c03a8d4104f60144058837f017e34be03f86bd0f721bc435c87c70e121a9c13d80510cb619746b08cdb046a08c4012819b034a074469782f105f233c4680812b0241336e13d82a10bc641ea1bfc07f0cb6197411782350d721f1c384827b1ac20e4c14e424580fe01d402880b10cb6197413e8245087208bc119823503360dfc6c44b6581c603121bfc6bb0f921a4435c87c70d6201d40288d2f19a200cc1bf45cb811a364c32d844d0b9624ae1468b648b97172c4be892b16bf36246a784372042362a4bec26f04ee34e2495c44d030601d4028865b01621af43dc86f11a9e1ea639a828919b51cd6028865b0cba35046a7807f051241e22e5c44d08bb196c495420f81de0be4107408d811a364221cc27d12f90f9681a815486ff344c04383e502a20032046c08d0872414422e837f20aa35ea1bfc18500ea0d045af827f20b22d7c13f8275041a2ca402886630cbe19740588d930d7e1b0433c87a70f021cd43d4904107060dfc825901f04c627b482d904d0b95416e32e86630cbe098c4f6865b16d216e45b5857d03d207cc5b68a150636356a5afc05b01022d7c06380cf01a2031422181ef1ac92d7e13a820d16520144331865f0cba02c435f87a70e6a07bc6c9867906fe4104825901f16be098c5b589ed209b0a646b0504b9aca0e3c0f98d72a083197432f844f0bea2dac2f18d6088bb10e4046845d208235ec140904aa08308341b583410522183430a85670cb619746c9867916c62da42dc82ab16d5117621c845d2082412e0aa8d7aa083117482040e78102196c0735041a06a35ea22ec4390c1a196c82886150ace02340c280750cba0d0413a8d930cf22d8c5b485b916d62d7c22e8d2581a2362a22ec6790cba196c5b4860d0c2a159c5b185b916d6197c5af85f51652014405886bf0f4e1cd422e838296bf110c82549c3873a0364219445d9a820bcc1028d6e81cf110c073904d08050236046845d11be41546a6445d811a353c22e82871af511766a784391b26414432e8d2508ba0e24687445d8cb6020432e8233005210042028403088608bc11a860d0c2a159c594818500ea014405886b90f8e1ac43a88d1319a210644be809708ba143c4e1845f1b15270e32d85bb0b7a2d7c0a989c2811b405482880810cb602340618403005209a432e8d4f04fa08c48209059819e034481c901f1ac9410621c860d0cb6414430a85670102100c1ce83ff1652061432e86171b2619e422e844f20822da45b185b916d611c45ac850d097e2d2a820c07500a202c435c87c70d6202040a98b6688bb198432f865b0cba10cc2fa809708ba054c5b48b630b722daa22ec65b08b902368288d25011a405646f8d4e9a4b020432d865d018e033c06480d1202a08cc00d80c5088635944be8cd4811b10e41b58d0f0c1a196c82886150ace0204594818500ea014432f865d01621ae43e386b11b2619e46a7822f046608d401484030802110c202808d02a62da45b185b916d617d44be8cd11a2700bc045408d880a08d402880b10d721f1c358860d0c2a159c32f865b011a33444be80970bea11764e589c90b72271a21ccd911a4a0a3c6bd84391a4a0a24146828304d2030c2798185208201d4689901f1a9e40e42f480511a8211746b05039819e03246644d1385120a341418269018601446a88d631a86033c2f4845d8342196c32e85d50aba074c3e586f10a321ee45b586fb0e66085414c837e887334941478d7b1a4a0a341418269018602ec279818500ea196c81c905907fe100c202839d1a2615742ea85df1b16061403a805101a210e40588d870d720f3c3e3875108b9344e6c5818500ea014406884391a26350282cc0510cb636546b18d4301a210e40d080b10f961ae42ae87c70baa1c242ef83930549412e32d80810806007482550378cb6197403f8233003640da825c65b0102412c1ff50378cc6197c32d865d00fe08bc11980c5034a40da692cd2520a313cc6c4503989e640e2820d0411b21413600e80c49f8b111c32d8fc4a0834104826828f1af541368268d2588963492826d04109e63ffc6be504b88ea0312824c0d70189410627983412073353c8168d88a06f036c133502d8cba01fc32d8289046600a42258402a05315743e55021888e196c1448fc4a02b35546638d5309e6407c6a846738ce635f26c1cd091b0603bc1a0815e80170d0432d865d00153eee33c8382990703ec7db8d2087e7161c1f943eb84ea320a005c5870cea2da2004c27506820024005815f07d6086a68dc6b901613456660826f1a99344e0d087ca9a230ab41174d0f9a1e09e413d8d3e9a1f352413b8d828f9740540e946738b0e19ca3d8c7cb0f621802686c1a1068208d410a4a4b8cba292c1b6837516a9342e32e8ac517720de45904cf180a233c21bec34106f933fe4f3870c99e300cc0304cdb8aba177251fc051147d330613a826b1ab932260188cdc990709ec6ab4c659afa0bd46b84b658aca177259cc05116721e0437a81d1000e000c8144b3980a21abc36890689653) (ReplayFast.packedGroup 6 0xbcc5574001800a02b40aa8001015a196c21a828f18fd02b600080350cb6197407980ad165212ac057834116a22d542e39010815f00040568b2908a2101a056c5ed015a0a347e240ad9af617b47da851d006a03cc2f680010bb20d0401a8d47015a02bc03a80510c3218341788307201a0cbc37a87810dbe0574072816b032514762f680f30682197401a8b55000214745a28d4101ca176401a80ad015e01d402886190c1a0bc4187900d023a1a3e37a878103261b7c0b5815c8cef08e44f245ed88a2362a2ecca4b1a1503ce00080f3165235dc255c0011652114483d8d9a81e700046a780f1a05a2d7a003cd651a960a2481b4001800a000433b8154800331542288005006a01d402885ed0002237c68a80b10d761f2436d86f901e603c46bd86ab1a2a17b403a865b0cba0d045a8815f000e03b410a82390d2e271467740f1a02a000622885ed18aa01d402880f11a1e02c435c86bb0d7a1f1c3e487b90d4e1c2436d86f90de212ac6bd803508a208343558d0f0bda01d432d865d06822d440af8007042a08e434b80010d1e3522000c4510bda01d401a834102be0004074865d106e2d54028900d20ea01841788735025604846c144ab9af6350422885ed00ea01440788d0f0162315400280351a9e17640cd80bf016e12ac6c947358cb619742e085bd18a22d42255c6bf0f4e1df435c87c70e121864306865b1a5e364433c8c590a4216e429682a514960c3c18381470331066e03f80b10d721f1c384865b0cba12ac3e582f10336292c11882350539176603f8c550cb6197411985d9045d17b60c187a50bd917660cd8235144d114639a843b1b263ffc228843b086e364c21a80350cb619746bd8d890102100c8168d4f073a0d046c383cf1a19114621d8d930cb610d42ec82891a9e175401a865d1af60d045a984510ae62cc239ac0050cee055439a4c5186e20a9239acc550e6a35ec46f844f000a197c33b85f5006a19746c98d4f0bc60d045a9473598aa113c002865f0cee17d401a8734944f01d402880b10d7a1ee43788035201207441788a4a8e93178c33c8c5a8e6b18543068d930ace314233bcfff01e700d432e80f111be336c226867681e303c40c18d7a81e335ec62a85b7006a01d4028865b0cba09bc05886bb0f921b6c39a834116a22d540af800701e603c43a48b4f0a8218d43d4c55f0f621e523a4c7491a811cd603a805118aa09bc05886bd0f721bc439a8d4f0cb61ea239ac03500ea014432d865d017a030c22685ed1a8235ec13b80b10d721af43e387b90e121bc439a855d0bae177c1ef82a5046a292c11782f1144d1cd66a0805120ea1cd262ac0051ac131462f1865b18b631542e08c509f8f35745a68d6a8d8b15743624d0d8afe2cc2629cd9b1b2a3f1c29346ab8d56353c1bf8d7b1b222d3632e83410cf22d521bfc37f1b2524ae22684471b3522fe262852a8e8f19745aa8b4d0a222d12002c1ef000919de6bd8d4f07e636422f6c183030a3602002d035000912ae25580b0887309cc80644078f4a36021f8c65b050617b2002cd7b07e2001483d43f1917e0fc468643f3868219dc5aa43f1800a0dfe2238d8a800b00146bd40098f921d1a002c005086a10ec22e8d92800b0024002845d1a1e117403a818300a202c435d87c90e8e1ae43e387510d4e149c296865b1b26363c1e9845b080a0dfc6c483ed81020ffa1bfc03500ea0dfc20483f319a210e46a74005801211346878d4100ea060c02880b10d761f243a386f90d721f1c3588449018602f401a865b0cba172c6c4840707e20fb42c38005125500266bd8009117f00d422e86150c1a196c32e8d911b26159c33c8c5316aa316445f85b90682316c6a7827d0cb6197403f822f1a230abc06240099af600d402880091a1b030c05e80350c2a183432d865d1b22364c2b3867916aa316462983410b72353c6888c5a8013060c21a80c3017a01d432d865d089636246a0827701621ae435d87c70f921ac436d86f90e8e101c1f68005001224ae6a78439045e334411a808a880f09dc05c80bd00ea101420384091b0e334421c80491a9e343404e43e5999e10e46a6403592560f9401a8d7a96cf02c482e8112925700d47ff8d7a8f4b3ed46bf47538cb602360408402806b023401a80d120f51aae2228d8a8bcb016c13f80c488c73ed46b2424599aa10e46a940358f4a00d412240658cb610ec4958d92806b020432d808d0892100c1ce8d870a4e14b41ff840516ce11746b0907b006a01441e780650d561ee43a985e508c52d9e6c9843b20f5091604687a50892149c29680810cb6100c1ce83ff080a091413a818300ea014405886b90f8e1ac43a88d87006a2d9c6a08fc71ac2408434b8239011540861e7845a9f8f020432d8403073a00741ff865f04fe039c06280d91f852d9e3d280810cb602342248403073a149c1ff84050732091413a80750306014405886b90f8e1d446c380350d761f2434886b10a5a0684006815116ce363c1e9845a8f4b362404687a5086e41ea3d2c2450f4a002c6c447a5811a172c6c98cdb0f4a362266dc65b12551e9604685cb0a4e14b4122827500ea060c02880b10d761f2437c86b90f8e1d441a0865b1a82068410d83e71b261d242ea85df1f8e41ea3a4c0512051083e0c18075041d172e2268d9286ff01440028064848b060c04680750cb6)) (q (ReplayFast.packedGroup 6 0x3ff46708d5f1ace128459e427d8d7e02c210ac37f1ad1083e079897d030601d4331865f0cba09f41078d451a6e34e421b80d3068208542268527057e0f7411a825f03fa34f41c7882b20110afe69c8d371a8a198c330865f0cba098c2178cc5081208e44f142159a6e0d041ff8d46841f03cc13e897d030601d4331865f00aa0a0c2268527041e353c1a081a107ba08d412f82bf042a07f437c86fd0f921e043608731053e35cc1c782f306f90a7e21b829e87bb010403d80dd00ae198432f9087013a063421583dd00dd0afe0d0834100aa25f403a86630cbe08d412f821503fa1bec6ad87b905e60afa107c44d0a5612cc293852d12fa198c330865f0cb61974131842f1a9e0d041078d6519aa08e44f489e507ce278a107ccd1086e0d0406e805500ae060c03a865d019a1024058820f13c61ae411c823b0f8e33e46938751028a010c22d83cb00dd0a0e02a897d03060a0c1f5834103420ffc6cd843707e50ffe330860d0c2e13cc25f85390e8d0fce06e80751ad2034c05886bb0f921b6c37c8215046a421c0b58ced01da05621f5cd5506ff13cc104838c8507198c330865f0cba098c217828306820f941bf8d651b3608e427989e487cb198c32f82630cba332466c84f313ca28540fe838d8c32183418385d886ff197420489e3166e08e42798d688507198c32f82630c32183432e8d4b198e35546a984f30812281c59b8c0b142a0de40fe830715b909f64be818300ea00046508cb71946329c02a80d3086e0d040d080b10d761f2436d86f9042a08d411c82371922327403d804701ae324c04c80ed02d60562126c65b0cba2adc55783e715510916470808a83ab33d41798cfc82bb0aac06240f3840e039e0008cb2818f0e3439940af89e6000432e83f3195d02b66a182f31ae10196145838880030004807902b000300046bd4007889a336a001c05120a5000600380010006019446f8035015e02b432d808100020144306865f0cba185c6c98d611a32353c067900b02d201dc0138403080210d42218449080a02c46c585f51b22132435c85e30e9219e43e38c470ea2143422f40af8896336a032c00300020194056c005089209f48058d1880cb001c4be80011ac234646a080cf20160ffa001c00101f6031c00188df06fe402c12280c70006237c1bf800701ce402c1f58051015a340c6758d51006204b403b8a3f016210d40328b291b2a3ed46cb40ad818e000c46f837f000e039c80583eb00a201e405780ad016102be00080fb11be057402886b90f8e1a9c0798587015e337a079c6b90f8e1a9c02880af19dd000e141900b0006061c6804003800e031c687828301ce402c22e80c71a1e001c141900b0c3218341878407000602b621e843f2039000e1cd80790cba01f40b480e901ce402c02880b10d721af43e387b90d4e1b341f280f30006322467a80ad19b9000e03c805101621af43dc86f10d721f1c38486b1046a000407d82a1201216e452587cb03aa0f9c001819d05f2022c679824d197d03ce0288cf919c203cc69c44078cba01f40b480e92016101c228415d82ba3422231cd631a96161c6b540c7818e336c00380c70506402c073897d1a8209f41ffcd0107fe33a222ecd431a0633ac1ffc2f9025a2ce213ec0010c1a185c45f800481cf410c81c40c7800e0004028865b0cba02f40618435088e113469280050506402c0b48025046600d46c48d0119d201e4018812d20a500d66608d151a95001e6bd80350cc2197c32d800704fa237c13f80c701ce0dfc227808107fe100c4e185e484fb001c000865b0cba09f404084031a32009c0b4427d806a343c003800101f61974141807d201605a406380e904fa11444e2900b1aa233dc0c3840688a301446848d571a92061c17c901b07c9101e32e807d02d203a4805800101f6014403c843f0b0e34dc66f8cf7025a0be408886cf0f4e1afc05880c907e3410c66340c78cba031a1bfc0011905039e00080fb1a3a34840738fb6800f000400380c3017a03ec32d865d06fe34640b480250466353c2c38d8901ce362a003c1ef0002001c00280351a1e0fc2003c0c3017a000407d85cb0892271400343f181a210d406180bd00a2196c32e8283201605a401280e90466353c6a08d0119d201dc17c812d0e1d0f960288d0919de03cc6a4428380023462122c1871a12340c0aec58719ed03ce17c8a1e806b00d46bd40c780fa05a400c8b64806b029c692845d000211340028435006a09d403b805101621ae43e386a70002014468c900b1a0233a4057c031015b04b403040a7888e0fc201ac45d050602f4003c0010cb6197468c8d4f20da05a2002c1870316341c8058d1e800300040028fff02a9001681a8001800203440678035000a02b400384631f8e35a2003c1ef015a00d400080cf0192034400280070cb6029c3d28ccf1b26360480f8672815b00040678d61000203241f281ef014f00d430c860d14561762003c6150c1a196c32e8d651afe36741228341169a2d445aa8d9b0b0e17046ca8b4f0892314c2b340058002033c01a8005088e0fc46ae85d9000a111c1f8800101a2033c0038d5d0682197401a80c7207201ec41b80c5051a34e405280a700ea014430c860d05e20c3c183900d028e1a3a002c00101a2032406780351aca35fc122834103de35fc30c860d0cba351410283071ae6) (ReplayFast.packedGroup 6 0x18a4176437d810210021bdc65b0b31078602d81e0846701fc119422b80fe08aa116c07f045908c603f823086ab19741aa435b8c4e12b21abc65b0b39048602c8120824f0164093412980b204a2037c05700dd026e03d809a813301ec04c409f80f6027a092c0590249048e02c812286a718942ad43278c4e12c2177c627095d0ba632d859a85cf196c2cf42bf8cb6165a14fc62905d10a0e31482ee849b18a4173422f8c46196210cc65d06b5085632e8356841f19741a9416380fa058a0b3c07d02cd080e02d8ad683fb000465c41f9800232aa0f8c001195d07b612c867083cf0a3c69141d580b2051c09041d38a8e00aa0b4c7190f5a1c0a07dc0cf0d2503c62128fb881d3035c0c940e18b66097a063c16b1f9902c683186f8815b039424040a78f021cda01ac27700aa060c063837c8017061c59c40078f8e1b62002c00720160754053865d000a340c6328d631afa35c41c78187000232d403e816901d233ac19382011a6100166bd8007208601e40a686190c1a402c0ea830901f6029c331865f03a617641f483e7000a237c01a82631a02014c0c3800b03ce285405682f51a56338c666803b01960912056c65d13b627641b889de8017001c80580a703aa410c0a686190c1a0c2407d800511be34040e980dd0cba01f40b480190cc2197c6ad846305ea0a3407880c5088e10ba002c007029a1864306900b03aa0c2407d80a70bb20fa40e9865d00fa05a40749031208601e433086050cbe185c00580ad12fa03c421784311f6a03841ed80050cb2130c095818d03e2044436787a70d7e02c40fc80cb199a07b466b41f99ad2359c25a84d315e907c630686050cb233f467c8d0503db0e3c2698fa483ab029c003900b0002075465a8d7d1ac6340c0f881fd12fa014c6a18d3105f206740e886f50f021adc821903119a605ac0f2c073019608f401c808683ab08240ea41e3801a1a6c37a41d5800232bc0e9c079206205ac821900b0002329c64b8a171922324c1378053030e00dc0e980870d661f2435d829f016232dc21e8fb51975074e000823504720e6c65140a7800e053405381e303da029c46f8001196a328c10785871979056e01383c6814f001c805814d00fa000433186050c32183432e830f208605a4012815b014e0dec6578d3f199e33946a6820303f2411c6b682e91a5a1efc17b81d2814f01f432e8169004a056c821814d01f6402c10380a683a70b6c4e7415b8cb619743b840f182b61762056c0f103a9029e2ec80010cc2197c6508cb5192e328c17c83e70b0e02b465e80a7085d0596075832682b70f9c05640f185ea0be469e40ad82b62afa005c05300aa33d2003c001015a001c0fa8c98800f02b40008165015a07d40e98341001602b446f80010cba329c0788007042a0794655838f164108560008ca70cc6197c32e8c9d04be08ba003c001000e367a078c001194e32d432f8cbd07ba3ed42fa80f083a74054056400b815a08540e981ed000232d40058cbc842b02b4107c27f0cb615944ee41d3815a237c00081ed194505960fa8cae81e7046c07c40ad9a3202b46bd40e1808a0382057c00102c902b605780f30cbe02b47da85f50c3218346c981d3041e0c1c1c982190bc608546a242198cba2cac5ef8379159d085610c85e30b7635cc1798ad2841f082407341d38c32183469c82bf060e356c179839103a5056e126837115c103c6000865b0cba328c65b83410b0e2012056c0af01e6000430c860d01e232d46b18d991b2e19e410483071ae202b41c78ad281e302bc07980010c3218341bf820f042a03c465d8d4704120c1c6bc838f05e6074a078c43f12fa060c30c860d09e619e41c685d9061e051c1048075000203c406b8193033205ac2968c930a4203b43c1815b0e761b82078c8bd01e2285c05b80b103321afc29687a70efa148210ac0f3015e0dfc32d865d07ba08546a382831aa9085607980af06fe13cc5a6838d042a34da1eec0011946367c5a68cba86ff25f40c18075000218643068cbd1a92368402b80dd00aa2ca4279838d0bb205240fe82f1061e34d47e6819d033205ac0e8852d0dea1e0436f877f02b6147c07484b302450afe0008209194d085607980af042a0afc079865b0cba353c07382838682161c14183dd16a10afe00086630cbe197465e8d5713a636840fe84f304be34d4117c23713c908560008ca71a72352c15f828283a719d4569419b80aa074a078c07f0cc6197c32d865d207608ba057c0f312fa060c03a80010cc6197c32d865d015e083403f8289045e08cc11a801b034a099c06b80f1018a066c2238cb51ac63654840820901a608546b8419b8cbe198c079865b015e01fc144865d045e08cc0d2826701ae006c11a820d12fa060c03a80f1018a111c2269081041e066c104838d09e624ac6bc80d3042b0e3c804419b8cba0a2432d807f045e08d40008ca11b3e415c0cd86c507bd083e0008215194d02be6c480f3041e3ed40728d4f057e0dfc057805700820f741c6814920e10f762798d76815f3ed400080af19750dfe1a080f312fa060c03a86630cbe196c32e826306fe0f9411c80cb13ca1fcc4f484f307d2351c05881a113f50dfe000865d1b3e19dc64842bf868203947da80010cc6197c32e8617194e35a402b84f3071a20e40a481fd04be349c4f2823b1992010404e806f01c2)))) (q (q (ReplayFast.packedGroup 6 0x281e255871893d30adc07e82de90f70adc16f485789fe1e12427c08100f611c421748298a7a1542412c50b10470f9c27a42fb8c7e0bea410c489099e129240ec53d04221f961f3858e8fc312943efc2df0f9f172c3b0406380c6007c0908129028e2114390c8750d0223ba28dc33b1089065e2d68262820b134c39540718956153a031c9e901760e14031881d0fc204140cb84ff00e1065e059819680c7018c08242fd9cf605b471d41058d0e215a031c01f02521e1440e87e1024204ac05d807b00fe008403e838500e21f7c412882102a620a41b88ee71cb63b5470c84e3020a208c7e68dc90192018c353903f0ae60fac0f08ece80e3007c090812b140e01c41b6837910f501c608687e502a618cc15e808100f601c403f807d0e420d1472d8ed51c321ca439680370c2a166c34382fd109e1f3c7e682730916138c6e484f710f60324031843d0a364012503c7e502a601f477649e98d0e20823f2c6870fc9207640e88cf8d0e20ee33d887a903b007c090812903aa063442288750d1a233a3f0c01f024220743f0818d10621a3441d481d903a27ec4f4884293f71a1c41849e9803e0cec090481d803e04a440e8843108b190c117481d9062207418d8831103a02ec1c2807b00fa21141ba8edd1c6205b473749e5809202720d5c1ab035a18824f1c7a706ce026a4eec0ef0fe5274e03c843d0bd9273e1a88166938b069411549c3808601ba4bec67b0d0e2f52495c8d9125619f43408bdc925732343458be091c319ec4ac48df987e1a045cd48d98d0619ec3438bde917f016426048bd8a7a154a433c12d02763aa23e4c61f098905660c080ef02b100e601c87c88d2b1a5435a486390ce021a41fc0d1086e1fca41cc07f050e031241bc5a506f520ae0678060900b02dc1c547f380a62d9a3e6c0eb02da06040ac86dd022502c6135829d016220f23e5c26b033e08dc10b47c9881208f4045906505411f1e07a81288f830b0c1b2829e87230d441c8432d8c8a0cb4117433986720a7a3dfcf1f05ea3a7a3dcc53b0aa11ede23187868f6b13fc33847b389fe0bba3d7c28707151eb62d086708f571c5c0f5474b85c217f42a943c98e9610421dfc3bf002e0f223d3c0db013910660248419073a0f023d2c5cb05b91e7e3ba84af08211e661628fd48f2f0a8c3c4854f0bf6128a3c9c3b3082113f628a84fc8f1b192c184478b8eb6128a3c2c49306b51e0e16182ea8f03121437f435387760d4a3bfc64b023a0c222c6c5bb0b191df63ad87288e9712143a544c38c96047426147778ee61d6c2524771855234423b6c35f0ce11da60c780c482e7041c0b9475f8b8e09023aac29b0dc51d46112837a8e9f12bc3ba434985720d223a6c1a504591d2603c80770e8f14f42c7474590c61a0446c4743891613ea39fc07b20911cf6024809a8e770fb4046839d1f851cde39d81810e6d1cee39d8e8d03123ba239dc1870306062c74846d981ca1b6239bc18503063ada399c7331bbe09ec6f347358a8a0afa399c27104de37d2397cf5b07a23d52390cee51cf205b471c471d8082026a387c5b3086104460c382f90221150e2d1854283a715240e947098a0e19c2383c36504991c0e280842a82fb108c0be809a8dfb05ec33846f989260bba37ac4b502251bc624584f48dd70674678902503a11ba6161824c8dcf16941ab46e180b2031201ac2f300691b7e29d85528db700bc03046d98a6a065a36bc38b05963f52367c3670b5a0992366c5cf01891b1e08e83868d8b0e7c1e246c1851e3f2a2a1c54306ad1afe04381090c021ad235ec5a106ad1aee15c834287ff044c7e983fe81e31ae406b80f08d7317bc33846b780520f0a359c6230ce11aae08986c90d851a7e28286708d371a6c096813b1d851a6e72b81351d0d0986190890e84bb0984336825c8d33011c06b82590d2f05ec04c45998b32100a34ac9e700c11a4e2d382628d230a84345829c8d1f05ec0be86708cef14040cb439f87420e7c310425b808e096c214809c83db096c0f6430d8062018481383e8818f032c1368039033a08f40e886ef0bc2031c04340f1890603c42404305860a184c186467580e6419a122c073048919ce03b883e8cc319747ec465f80e6344a32cc0011b3d0186028806080c70144031415980ea05620e8c05503a1022e039808a811f01cc047421780ee085a0afc07502bd021e039808687df01e41f741d780aa075a08cc0530231044e0298112822b014c08a411780a6045a088c053022102260398088843701dc10d46198f821eca30ac7c10e4118163e0878a87fb1ee41fe46018f721b1a2f6c7c71a35179639f873c8bb31cfc39745cb8e7e1c722e3c73f0e0d167e39f86e88b3b1cfc36b459b8f0a1dda2ccc7850ed1165e3c2875e8acb1e143a7455b8f0a1d1228ec7850dcd134e3d6879e89631eb43cb44af8f5a1d32256c7ad0e8512ae3d6878c88031f3420044858f9a1e62231c7cd0f25117e39d87aa88bb1cec3c1445b8e761db2228c73b0ea910fe3d3877c87e71f241f944398f921baa203c7b70c01100e3da860088031ebc300400d8d3e00321ffc69900190ff634a800c87e71a4400643eb80aa10e21f4c0ef00a641121f2c6431ff50f761ae8fee87b701fc242439180fe3f7a125c07f04950e360728fbc86ff02041fe40a180f6028204ec07b01390bae31482ea85db) (q (ReplayFast.packedGroup 6 0x16bc2d985a5045a1ff40fb88010ff2096e1d784cb1f2507de32f84cb10a2391a0afc3cb1906001e102803100ae039c1e580bf00b60164027872f019e230c12d8ec11e5604b407580fb04da1a9c35486c9000e17840888f8503ee3ee429a8cbd1f3e3bb40c2807507d217b408982f10a260e1419f815e83ef015c07380c1016a11fc7e0840503ee327212dc0cf0062015c07383cb018202d402d805902760f4475d8f2701d603ec35386a90d92178412d847f1f8210140fb816b0ce202240bd8e3c84b7016475d805b1e4e04447bf805701ce3ee429a8cbd1f2a3bac0c286f48437086c1e983d11f21086e7c983cf1f3507de05a85090ced075e24f810a82130a8c25140a7803209b413b82731ea2273c799408f896a1f5201ec05709a237a465d803d1bf9021e325830e807b015c02c8dbf079602d400e800f026200f424f84a11bee0f0404386770aae015c65880e70ce2015c02c8dbf01d6016c6ea80c1017e006465f81130d961b442df80a72032023c6e58167197a0cfc1a78def1bb609dc17c83830342086c0eb85c10b0a15742ee8e00811f015c02c8dbf01d6044c36590230bc2007400783c1080a016c6ea80b500ea023c6d28419084202646fc8dfb049e095421b8de1196a034c4ee408f81d600dc3e6816d011e042419f823505aa0da2043c3cb007a127c00e800f00ae12846fb83c1080a155c02c8dbf026203ac05f801b02d614240438da5006e096c6e5817f03020d841b3811304561b2c6ed85e10112023c06581f684b7015c65880e702f219c2043c3cb003a003c1e0805b00ae375402c8dbf0832108404b8df91bf601e421b82051bc209b406987f303022d3c6e5403d80ae01646df81310032021c6d2803d1b9605dc0b1403d80ae01646df8131010e369465880e7016a003c01e809b013216cc12d83510846229c0a9876d1069108e2d98c93112e054c3b6883286a3015c21184271bf60f346fb425b8fd2324c3f3403d80ae01646df813101d6060408986cb2046021c6d2816b021600f401d8df71ba202d412d80571962039c347408780ae01646df80eb010e372c0c086ab1981021e01b805700b236fc075805b1baa00640b1900102d6042c36186010d921ad408881131bde02941a88087196e376a65dc05700b236fc2598dfd096a32ec6ff4cc1806e05b40854cbd803232f265fc05700b236fc00c8187030237bc6e58cbd82f20d340b34cbb818214aa65cc61b05dd328e32a8ca307ad32de11c81f7847637840fb8dd0915b030405a8425115a120265ac26d04e63762659c23d011532be1b083849957147c22e86d2993306740e848cd84223e9a264c61f0c261322457cde907a23daa268c0591caa233426881351d05214611c8f4089a31344738850b117e3a0c25a87d50676214434388ae919b015c6d948c79eea0f4c7b948c39b1a0f446c248a1836a0b8c425ca070aa91a5664c84808cbf212c14c88a08067033c02d8ef11c4600cc11e86950cbd1c2e21c870a915b02d400789e30f4e22a62d686708ffb22b442882990ff9226600e800f0c4e18941e247d780b63cac3eb8f2891133c541e98f1289a3015c6d984d11d020f4c74144d19d0a14d4444844f00ae36cc1e580c1016a1344466848308fe15dc2b788c3118e32ac1e884e309ae39f444c88a9083a1e12655c4d1119a18bc32a87c30f7612b43b183d5074e0ebc44c850505de121c2498ff51151329e32a84010f752226296888898b318a462c4ca38ab61f12444c68509a22222650c02f20a53276338816b02f602247234c998aee0f0a2fcc5ff0bf212da64bc12d1d81324e2828784991306044ee4c65840a17d2444c68d10e1221e0da8554910322046f448858a76153a440c3cf1ed5155e00e800f0aae0f1243fc5970fa3040c25444d198fe134419d8c891f3d134663284d1067632241178581018202fc320857d0bb6324c7d183d3110e22142de888889a316043e8864309a121f63228333045d1f5e02d805707a637523e9c7a50f711f463e884d1192e21f23e8c7d709a21f4464b84dd0fa513566dc81311b59134626884d5115213ac43f44d589aa136444044d18fae1f4426887d4992f016424984c490fb21f427284e1110121f644c84eb10f93196632833b18fd324e02b8dfe992319141174c65991216042be8c649913030442285289907030405a84830b5611fa63fc0b50331319606080b509063e7262cc3651f5d315608181eb0e36165c4104c538f9e07aa2ccc63b0b323fd2628c61b0c3e06ba605c2cb16cf0d7c1aa4041808203540374b6591f223d419088f096bf02e405b85dc96ab026404e8b5386c23eba5a8c18b04f63eea08cc18101de0462234c053031211a25a7c0d702ee02625a6c499168b0e9431046d589a61dd20b8c6d502e105d60428174967b124c3258620966f1914198822e96630ebc3f0c53d0a9d17de2fb85f90fc12ca619587c095c30eb42a74add875e1e5a56bc53b0a9e103455bc5650f1d2abe28784f495530d9c2d9809704c505d60ba876f094d056e009815a949714f42a887a58f4a1e424fdc9fb108528fe75c8eb105e63a823c5c3a70f15285e308822e909f14044274543810201fc2a1807b004600442d28a1694570ecc201c403144f165c2514a1f8a1210ba173c35705ce16842ed484f8b56213a50bc431085e11b41e24a158aa2) (ReplayFast.packedGroup 6 0xc443d545ef88e214e22d8c5b10cfa1a2c53345b195461a0453145a38cf61a0c551455d954a19f45504543820e05ba297cb590d022c8a293c687177d13f66348681178113463468b9d08ff19ec5cd42858cf62f320d4c1a9050a08ca230cc230cf63092228c67b137910e633d8a92885319ec489442794ca108633d8a66883319745aa440f819619d21f4c3ad15ad0f062228528849718c4125408f8b4e023a1c1c62716790a8624684fc84af09d433942518a02150a055c0751a3102a61628382801f0a1c00740a38b5a16842d580a301721342051c5a10b560fb204ec09d0b42108c2d188d5078201cc03c80770b4e201c0da82410dfe1d9c2c280750146142c23f40a380f201cc1f48077100e09043828565081e113c37f876700ea149c20c88b70a6213e204ec09d014601cc03c8e428147027403b807307820fa42028427084610e471383ed018608b4014837c813b0f0421184270bde035c21080a307d21014335807500f2279404e85b50aba1dd445b84fb0e86121c17788a2813b0fa4336866b0b52101404f807500f201dc04e81771dad0276202809d002a08b41188287080a027c04e80470156279405482ef0c3e05dc1aa40ab80ea01e40bb8eca815301e403980770ade1d142a084290792163a051c3e9014602ac054807900e601dc11a85b10b5a095c12888d51e8a3cd43a487a1054215943888411081e11441d684610a5e3d0a2f7c3c10846109c06b83e9080a10e4268c5ef013910a62bf842911060eac44e4429836a10a221cc42107d201e403985b10b5a23543a487a10aca103c2278527119601e403985ad0b6223543a487a10aca103c29884d088430fa4335807900e601dc46d84390b52234c0da82410dfe1c143b385650822103c1d383b3089e227c293841905de124c210460180ea01dc1a445ef802e0df2293c66b0a71109e21183c100ea01e403980770a16109c46d84390b52234c0da82410dfe1d9c27c88b4884f0f04211850b09a2109c29345d7889a0a2406244278b52142c03a807900ee15bc2be87450a82163c3d187a10b8e166c21384f90d0e22e22eac44907d915ae06b809c8abb01e403b84d30b1e15042abc56b0e89149e473868110d9134603a80790b6216b446a87490f42166c23fc4f9116d10e646d85ad100510a61d987fa884f01cc03b87f5083a2172211c67d0d1621e2210c07911562b5445a441d836a090220cc3e90cd601e403980771192169c2d187ff118a06d412086ff0e0a1d9c2b28411074e0ecc44d82ef00ea01e424384fb11650fa61f485a90b5e224433e889487d30fa444685ab11aa19f446b43e980e601dc1f48419083a16ac2d288db100e1d240da875f0f45107620c807300ee22443fb85a1036a223c12087810e9110662d685b311210f6e1ed87008827040c41043e987d219f440585b311290fa603a807900e601dc0da82410e021bfc3028767090a15443a485fb09f6222c2d288b487970e9c3d943c187820f2c40c43db8c0a15421e0c5a9102a168440b87490f3a181429e85ab101e153c3d0859b0cd601d403c83a7076620441e082ee879719f440d43c1890e13ec409438386ba083a1a8c0d70d2d0d3e30f830a86970c94190890485fb0ecc45e424b899a122425c421b85fa3b9a0fbc1071212138c48841d789fe0d6a0ddc63b0c6218dc64341b9827a36aa0cdc19b14a20c8c498419b86420c944844111805e044208bc6f3022d05f60ce827703a1035606a871c82bf06343b48523024504ce0d483da8223032443180608217112429340f181ea31f2073c5a50a8e0fe415f40b58a060d9c4544031806220aa053c5d50186175a047c22504bd022e0248098811336d40998e5880af06e4385829c809f1414177403d8916128a019c48b0211006637781d0801f0d2c1254007807a134402c80071d5a04b402b88c71eea052c63f8535117e023c7bb4007807a13441e580c1016a016400e800f040a001c01988671eb60f4c7ac869500ae039c0788e2d019200c420280190d52018200cc0c900b23a9c02d8f1b006200642f08089011607fc0b5816d1df63b6411d80a71e661bac4e782f91ea100ce1e580071132134401e803100ae039c05a801d001e033c0be812d01d600cc07887d704da03ec35386a90d5e40fc81184390d3a07fc444819d0336157402784270852042c1e2854d037608d437e80988217013c05a800f093e0eec085816b013208d415085df03260cec2c1404f816a0074007809b078205ac0eb403382fa04b40678031079600cc3eb80fb0d4e1aa436485e1087207fc444804f1c8a0f4c723404f833a0074007815f047a10140dd854d078500ce06080b5003a003c34a841d08261014075812d019e2264018805701ce02fc03086a70d521b242f081ff006609b4088815f1c6e387c02786eb071a1b641788caf0d71057e00d8089011605b465982350472057c76483911de9013e0278e491c8606244e9417d819e00c402b80e70796016476083d302763afc03086a90d5e178434e80f11c2605f4202808b047a07fc74b417d80b2016c74e826d018202d400e800f09020f0c2ef8559054208f474b40f19132030405a800f02fa03c421089e282bf016474b8f0701d60442003c03d09a2086c102805701ce0f2c06080bf016a006c461872f02be14dc29a8327117e001c45685ef0902))) (q (q (ReplayFast.packedGroup 6 0x308a0cdc19b14da253c18f8b7a9603259c4a784dd12ad240e5138903120e0c6c4884a35975a3fd45ea4a1994f6295418d8a34937726ec50c4ad780b604cc56aca8b041d2abe00d81af044e0312547caaf151d29de03e8021083129c67578f1f1bd63d347398f69001709dc17c812d019e002a513ca2714ee29c255bc62d0c6618bc5874aaf817e08b254fc355042a01fc5454a9380fa01fc10a4a8f86c22a2c0158a8d82c21062545c2d105a600aa41fc079107d2a163198631158529de1908313063e248a538cad1062a2512513c31706460c8448b4433886610c250ccb0106262f0a4e9c48705dd26ee18b8321158d189631285af0eb120d62468834926316b43b6489b940e1ee244ac2ab0415028e2be80a288333f541aa82870459028e20c83ed112a028a20cc0a30c4e16ac28288030eda106244ac80309fe225220cc5050b56106c44a841891333eb432a48978d1a26ea444cb8f010a28022f7c5ef1179028e2be80a28e03188c32e82cb0c8a1882051c0a3102d19ce1c5820e8b53122c242445388a61f82298c489090b0ebc5988453944e1e3a20ac31f12010df634286871775028e20a866b0b560fb422185390ce610542d5837d07da112c401856d0b5a030c014822d002e16a40e5839d01460f8c22984850d0219fc3808bbd13ee2e142e081b507663c42242c4850f0e19fc44b889b113224c41d982fd1e7e08ec72044538b560df41f6856d0b5a030c014822d002e16a40e5839d08860f8c22987010b5616b450c81b50a62303c1d988891de608e44e945318d1a2e3c1d9853088a715ec22945319e1e14c478544158afa10523acc65d16a512163b384850eb1114e5498a9714ee2a742298a6e919323244c247f7980219fc5fc4415882a200c20d8797902a1c1628185388daf31ec3408bca8837110c20d44198fee0204046873b002e035c1a88419169e02643058fd50e0a0d522cec3b30f2d106e23883ec882305b4208441588361b5c20a859c8daf15f436b4a1994021a3450c46d79006140429c441b88360fb41be80c30052009c1168443018605ac36b857d0cde14e4401441b88360fb4156870a915b03fc48946d782c61b5a3acc8ad150a1d6454646d78dae08524f2c20d0e8d1f7e3ef84a893c7041c44788bc93bb1a1c5c7488d911a1e3a4ebca770cf629d24e9c5f11df1274633588b6939f150431ec2b70c7a10024dec2b705b917be50382e28b3b15f42f744138fbe104a0a0c7610b3a05020aec2b102b922464488a6692632a4c2e08a8c91cf0adc18981b505b9235e2088ab70aa5234e22785b70be9011e02380a09197193c40b47a5862e1e9417e48c98cf6260a463c9850d022602462c3a31689230e327834691732a7c3408a60916f11dc29c48b58e3614740b74889836a0ecc44448b38cf62d82456c5410b821622455c085082122a633d8c3888a31a1422848a78b960b82451c3b30fc1227e22580c4913b31ec33f8c5e9137275c33f89d0913329dc33f8a70912f2a5c33f8a8a902b2054388c6870e21223e3c787910b96165c44782e0912b110c29c48918b82297a447c5ff094d22362cb84a8911718c45d6488985fa2adc20848838afa205a400c3b30a9d0e961d2854a8a4f20043428526902b273434089a68fe72e343408c1a8e17110c385445388a60fa220dc7f306be106c1af88148837106c44146d782c61b5a441c2ad04c5219e14785f490c71a3433f88788edb19743b646418c82159a428c2ad0be920d628a84f4886702342218432904314141de82ee8f3b1e7430287e08fe71fcc2848367012e20843fd8833a00205fa415c80f09f920861b385090cba19c4311892b0a120d9c40ac65d0ce2188c2f7c5ef1005204640886810cf62eda408cbb90d0e31723f9c8110dfa204440a820d07c616c4410868b0cfa2ee44d487f3165d2086410868116562ed43f989a49043272c62d87f316d5206e40d867d0cf630ea40dcc3d0d0630fa40bc4d10d0211fa268cb9d0d0e30fa230c4d108c120561af865d102224ac31186710a0213f2409c8130d161a1c3468c669027204c34286831781204e5ee86891785204640787238a0217ba1a3c7230d020d1a407c57d1007200c405c6850d0e19ec5e2480390061a043468c6a90072f8433f8bc290032f643468c628ffb1ff43ffc68708411ff6552868114c910e63fe868508711ff6548868d14c91fee01280270466030c04647f98d0e2f5a3fbc01d018202323fac5010d651fce0a987431fd20d223f4c4a70fcf165c3c747d788960a24119802901191f563de871505460b7c2ff84a48f9b039424147ab969a02323d1cc350b7a30b23c0c5bb0b8230ba3afc107020623ea3acc48b155d1cbe24d86208e3b122c3a184a39fce128a388c67b13511c2e22585f48e0b0a1c3b447018e021a043468c608e032f3433f8bba8dff1a043438b6c8dfb1bf45ce867d17311bf6340868b18791bde2dc8c328deb1bd4340868d18491bd65ca867f17391bce53e868114a916462a085c10b211b4630c879d0b1d13f6368868b0d1a13f2368c6d10cfe19f45e046d197be1a245e246c386e22d6a35cca930d02296a35ac75b094d1aae1d78fdc8d4f1a2c3468a8e8d2f296c34ac68914c50a5e34a8681052d1a563ac8bd68ce719cc34086f68ce719cc5df467788da14e233ac311045d19ce33f8bda8cbf) (ReplayFast.packedGroup 6 0x257a2eac82b08da17543a6cc6712551756162882b0a060d8417685d50186198629585388bab0e2c3a680a885fb212c16e41ad85fa20ac2818641035913e609084c4835b13e4327879d05fa189c1b081ad196e28d433d8687068e20445008b8f0baa06d41f38f170cc228840a68627105632dc5c78503175a12341938479074e30ea2eac5d501452c465668941021e2e9a51ac4f90c9e1e743fe4a2190ae20aa4fac53d15c1274628183b7064d240e533832512251fe634187f88cef193c4818325063a28ca2c7c20d0b1d13e617e882b0a06190417e882b10ae0bf4313882b035a32dc32e850306c219c43ce8a21068e1ff429e867703ae0c9c4fa8487074e05342a987870ece204427c84f70a162742510c57d035b24ac17e882b0a0606b4320c61f06b506b659b882b05fa215c41582fd06c2140c32e86b30b6a284438e850b029a1e7429580c3089a0e2c107820d026608b40eb8327034a06b424383a70c820a5c3f083df0f0e1d9c3b185b1144228d427b8cd6944328840da8f1489f3204427c8c0118360eb4515cc3b08f113e6408868109f119de51581b50ced2a3e3408aa48b1f0f8c2c74a2b94ca06d44ff49f59056140c1b08c2c8e3b140c38e47a5944e1e9246fc53d0b111e964818a650632290a27ccbab171a2f845bd851509f11e761b082c505da07fc14f401d86c220ac31385030cba19c42da82c506c20bb414f8a8d14ee20ac281879d0f4a007454747a5837e333c65f471d864e107c29c442d8f7a195217ec42d0c9e0d1c38e82cb058a182c15a842d0a7a2de434388d9196e237c3d2848b1622276c55f81b505f91e964fa8ac5170606d43d248df94b228cc529848b0c6628aa38ec42d0c9e0d1c2168687085a1c7433d8a008e3b237c2168b79173e20ac32783610ffa32f438e4b9f8d0e18a465b83610e3b193c33d88110e3a2e3a5bcc8cb08592c4629e8cba94530adc62f48df91b210b23c5c6870d0627f22d4c48b09122e7a24ec6830d0e2e62216c42d093a1e2c2d447cf876633423c5c60b196e0b2c16288df0ffa1e2c4088cb1036a1eac1d987f28f1728a460c8c5716222f641d9878a8b5310b4495849d90560d84281865d0d6632bc3058cb7052e182c65b82c50c260ad42c086fd0b62127424585a88f17239c3e7803c8b532de42d4878b0d0228b25bcc48b036a1eac1d7878b09472ffc3408b78893b127466b85a8893b06d424e83af0cea32ca24ecbf70d022dca216cc61093a10b42518cb193fe19de3408a2e894724ac41585ab196e197462c86770ffa06d42514c7f980227be3408b7a8f5732c401e442d885a0cc442245a993ea16a44f7442d905619741b0850318fe10b414b41d5908a0754229c535098110b666e882b151a190c422865d06c2140c31181d50f5e05dc26085231f6a1eac21683a7098a121c2294c67866e211224ec49d18c331841b0881710220d1c38e87f2985b30b420c44f9875a13e2630c82b06c2140c32e8caf0d65127624e834706c220ac32e8cdb125616ac62c86770106204442387fd0d0227fc5d581b50a2a31840a684f70ee618144144c619faa0834633424398c2090a66fc6370c722bd266dc82b0cba28bc49585ab18b22a9465ec1b50cee32dc251c177094519de2d584711f92028c224873a89470d843308d32893b19741b0882b0a0631fc14b8cdb0cba0d84415850318fe3374245849d0c8a19dc3c58cdf0d0212145bc449d99ba122c415865d06c2140c63f8623093a053465e878b19be1a045d48b790a2a0ebc25184f699bf12145ff478b8d1619f42428b7c8cef122c281836108da19dc28587af0a5605340bb844909ee10b43c58772997b140c23686770a5605dc2248cbd08a5337632e83611056140c63f86fc99b720ac1b085030cba31fc66cccd519af1a043458c5a99ab2ee45dac67d176933461d78be4908f122c2468c1c800f001c42346d58daa11e2659ccb305b932ee3198cba999f3ea4666c3b505dd33262ff84f6998b2f8418f897a99832edc1898af8951f06fc0e28329151d13e645e83e70f0e1d9c27c4cbf837e07140154cbd874e10b217ec3b305fa31f63f3803c8f3b071417643df8f3a31f2138c0d30bc609c41ef4cbb856e0c5c6534c838f12320c4144cb78b561d6265ac3e30e8d30ee61d88bc96c32d843894be387660ebc5f14cb3940e22f2658c7e7117932be2be85b48d4b1a943c34c9d84fa10fc28f4a8d86c200945464a1186c21eba4dec95d142226f45794c938ab61e3a641c1b105d931fe2d586b298fb14f42c54a218b822882634c1b5048205a41714c67836a0904630882898c706d4443824118c3171c3c84c5f836a292a4f2c4a70fce1f82206c3e7081926f618a845d836a26f2006c45d00191c761f383b3007a1c743ae814d09a627947ea449d8cba10647ea8025093930ee3b38786893b00a424e81aa986b0ecc01e8c2f8fce1552616c0150ad5303e5c28681181d30962be84fc97f318ec244840289d713ac5f54bdf81ee04925ebc4990c412f061f183a708552d863b384f6951f0d841628a7700562a3c05f838b01512d6e3ad803c96ab15ac024817e8f5f3f543d783548827040c2094b53891613da2b5c56b02fd021e08e8086969f122c23c4b4586422b02270c4e11601296e26f84e309ce252a51dca5b063628ea270c4e109ca2fe259ecc4b0916)) (q (ReplayFast.packedGroup 6 0x348c31386290c4623c447081f71219238669188f10c4e041c47089b291e3189c314862311ee23e4478867b0ebd34b6507854e83ef07dc695c6290c4624442bf8683121d349e311862909ce040c07f898297cf06d43e94a19830e2f9a1efc3df14322b9c1898b9a9a47348c311818d102a188c31386290ffa199608388168c0f181c3328b709a4b1a1c0ea4d238c46200a667c32f199d348631186291222139453649b38c46189c3148a7b12ae03f44d94d1f9366040c4c14cd1865e334268ec6811891292e31383670e110e8e15b8a4a811b0e8c0464bcf8c4e0c2c580838302451ade00a86b68e5f1cbc0154b2793f22f3c1088b2684fb01440298dbe84d70144067826b04f9006e0148021003600541b08ad49a0b34146784d1b89263466325811d09892fc6335866f04c51a961f386a494473f6c2448fe49047123441145458a8a2fc2348c23d0196288c38686909a2b141c17746e986521ba2381c4710e051cd62e6873499b301fc1448cd89a2719ec4a34a358c2228d2565cbd5164e0de45654d118a0a0c9a687c5ff0971343607285389a17008c1e141138d0625e2077c0ef022506ae0d5822a9a13156467c4d0780c2341667f829c81ef03dc0944d038026340a1a2c2bd068902c60cf82370161340e01383c29a03340478e82f91ecd340617b82f51e45094e1b385a70d6509261298249035d33f606e819894170104105487b820e21ea209c2b7062e104a504ca0b141133e602581ca99ef252c14f4cf586ba0bb245bc4ff116d282e33d8a0a99e73ea41774cef8e16173c15f4ced8cde0d6a675c04b0b912a7e7f484f681eb016454f80f50055034e06780d31b9933a60c484b517cd105e06d8443082e026c00b837e8ac30be47b441cf839e1582672c36106a9338e02d80590c3a183c1854ce1857210020a1c0d10285337e15a84008ea3169c3a841e3833a078c0be4bf18b422fc2301c0970c051f5e1b282828b5f16543eb43538b5e0d4a047c35f011d04be1ae812e83ef03fc0fb4c8980ea322266ec10703d5336e1b1867099b30394691476f891603fc252876f1fed2b363438acc99a301b4667c11d029532de0448e731bd604b4757494980f60204218472f92921cba633cc6715a60c5c5334a39947232dc52c4cc582360c2a65ec3090f1b07741c444c3823a130c30f878c996f0c5c5624a3986420c6c51c40f98c22184c07c4caf96322f841898aa4944f289c3fe4a3b8cf6240a513c67b0d0e0c5c56947a5937628ea33bc7a5144e19da633c31b064229121efc3df143131865ea854117b51c7638e867b0265315e24584a6922b0dc448a4c3b892e40025bccb7917c105860158161153d30b61658aac97af192c5eb45d5837617525b8c5d106f508fe108823e83ab075426684e316e1307633d8687128d2ffe4e8800497e719741b0829497e317341bd4bef9eca3dbc33c8f708b9302042e449d993b23cdc717823b1df927664ec8237047a38aa4ecce2104723bda0d2c37506e2276209cc1a5046104be162829e8113022409c812f1b891ce607a81208b930e74015445f8b92117c39c4be781d6044a143c28704651d4e3a98004973f048c1854b83851e177256ccad9145d2de65b6836d1631274638583ec91ff274473d44eb91fe13aa5b7cb2f04222f6a5a2cb9b06e22d02580c30b01ee188256ccc8b04222db2397c64b0e5d29861ab85d10455252e16382c90055252616682cf005513b67ff800489bf137c4a484ed17cd137e27384df129513ae596837915a113862708b0109d6308a448c89114c1126e325849b059e188256bc5071f520d6a556c64b1ff12a3604b8a1e94ef04741824a358c3e0c1a481ca35120633145524a35928e2f841918a6692070c844814a1186e20dd455649d193a23ad2501c36d125d27460968df2937b14344b0494d963a0de456048ff86ea0dc455c48fd976e143c5e146b38a061aca425c5a70cb619c23cec62d19bd180e284870e8bab18bc62144198b4e0d9c32d82958a0619c20afc361053d04ce0af813309ca132c4b0415f983e256426c8bec82672fcc2678950803b20ac2818361003a0b2c53b8a8d0f3a16ac2388cb70a72180c0c785d502ee3f5420c83550266089c00d86c102be0a542fa482196fa135c5d6479d803a2cdc495474d8e9a1a2c34089788e9b250c33e89468e3b212c3ce84e5099e2fc22b3c5671f910076415850306c200742d58471196e14e430587af02ee175621785678e760fd47e743df968a193c18b8a18876b0ed427184e711f90ed650184ef11fd07565b784d717210076495801d035b06b4340867d13f906b6516868b14010076415801d035a075442b829710560d84281865d0d660f7c30f82d105a6208417783b5083e3f4433043df8a7a20ac1b085030cba1acc4e88a770e3a14ac0c680c3089a075c193838b0c22186c24a83a7077a083c1178ad7041a0c442b3854f07be1e442e385cb0b6206d462f823f056e17544de8ad909b224820eac01d0e9a0a5c42283110b6206d462f88290bfe1e1c3b38cd9056a20ac2818a8d1422053427b850b03aa14e23a6c1ad0b0225322eac2990b7616e45ea401d835a00742ea874d1299253e4bd84e518012536415818d0dfa253c4a684cb12c21a0449b494d929a19f44a8494f89ca133c5f7867d17e5212e60e895709b22faa3cec94f0996) (ReplayFast.packedGroup 6 0x34c63af8c529a5f0d2c5264d2b8d0e347a629cc531fd934a66868192916b22d40f54d1f9a52347c07f80fd14f534a64ab88f9020e2442693c4771255348e07e891699df0dc41b6898c99d3266426e899e96cb2d946748983064a2602674cb6506460c7c4d34929820e24d2479c9291322040c4794929820e03f449449e184da067434881d093bf277c4f04ccd86e2040225bc48d0a2a12da57bc6330c5a2bda31fc79d0c7e2c62350c48d0a2a1a820f3c0e503cd074613b81d084d701dc1354cc18b4233ba00ec54d003907261b181c89603141466647038b561c0a129c65b04a52abe0988ce88bab193c2ea47358b421cd2530c4ff064d28e61688aae82c30d840b0443b859e2c02162c5a114c109c621d82708073032c01c415f858a057a2eac62d0ba9060651c8cc1150d03be0c080ee869f18441a74a139426348c1e883cd1bf5348e7c883d31bed284e5098f92910322047b94d2189fe14e2688c53b099a33d267dc5ad149533d66508fda99e30af417d4123824621f40944caf99421aaa07bc0f706b51db62d9876c8f6b189c3da4ca180e21d72559c53b0abd05d61d9848901fe05d2509cab31f3526de68684810a711be61df83c500923f22203c53b057219bc37e84070df21f4c0da835b0f0a0c9c24383a70a9e1e1c200863b136e0d9c50946f986220c7c37c440785721a2c07e866f080e07ac18886f9862a08bc3228ad2880f14ec38c85cb0956153c1d386f90f662eb4243840697bb316c0a989ca962b31740a989cc95432c545318aa10636290258acbdd159e0c8458a4bdd86260c5c5ee4c6798ce32ba064c07300a203246504cdb973a041c4d44ccb871e341265cc357057e326e14485da96cf2d9c64d8e0e996f08a40d74cad85160782654c15306da3fdc3aa8344849b093436ac613045d16261f386d50b111d662d287588f630af43d84ca5836a300e3c48715027b04f42a84be9973624d4199c33310892f8e5f18be9075a300a409c64f1025327e07e81031335101e29d863b080d0bf615c82fc96cf020c64d8e93047a3a8a5b1c0b70325027e06b809e9587012436249e586da0de45be40b1868202c24d9c44306fd1f261d989e48b170cd427f835b0c3e125424b89b2820b162c08283428c8f191c0ef8ff9023a1f22548ca1115851e963d289bb15212d76014822b04620a24073424384861542592c5a7044a0d7c13247ad8b563eaa366c65b0f5917462e886cc86570b0c19582ea8eff0b0c195877e95970b0c1958aac8dd30d8c0e086e88b5f16cc12e82670cde0d7c2d7842e913f020402d828d113d1126040844901892ad6013837e811332dc0448ab51ca204ec6dd4ab5826a04c46d743098c22187c1844ab3879e37f2546c5ad0b66120253ac62919b50ede1db8d1094b705341a442ed8b4e08941ab41c983920bb2501c42b0e1310c406d809883730d8432e86270e1104fe2d98a8c826f187430783068113022409b813f037122b64568a0306ea0de449341e381d60be40f14955814e176c22583568dbb0b1467a44e98ae224aa241c4810a02120a0e8c2f903a108b61198b67045913860678cf0811b112404641598d8214e208cc1190dba056226fc4e109be296c27784e912a9242e4858a7506460c7c5c64a7594a60c9453a481b8b5a0ab440d489d86fa2272361c6c3179527b65658b6306da2c3a4f0cb0b179a0db45ae49df93be2b241bc8b2493bf0dd41b88ab293b72b2c1ba8371156906960d289db13c20de450041a5834a277c1b689ec940722b45018946915b22b44924b7989d62de2563cac706f22c8a64dcc9b047608dc7084c9b9c1a08e474a49539736269c0838a64922f1d7c4ac490b92a6242c19089328d971b2c2df825691ef23dc1324915873a0f12456c915122d1d7e3af88ad13091dde245877709e92ac61b883751561325647a868111f5323e5748b4306da2e725a5cb4b15ee0db45d64b4594de1a0452849c382a63faa1a6c34d207926ce65f82ea9357005401483c492a3020403f86bc921b122426684a49213122c07f84a490830844040807b00fe01f40428e291c2e0f9c0a988408d9f01ec03f86ce91ef004401088f690df1a1c341886e91ef0ab40e548f18c360d5a471c23b04723982470c5b31f61065e03d807f032d0d6603f807d05960d62173c0bd0176020403f82e68f3321d434588e2877701fc03e835d0f310d4e28283bb19720d4a40dc3630382097a333c18d1029157606e89c2860319ec5d641f7862e0c84561411581d604520d1c19d03460b7209ec5fd05b9044e33d89b4818f031c691813d020607dc33d80c71a4604f408181f709c625442bf811283ef188c0bec97b0d02251209ec6230c5204f4690857f0ab904f631484e309ce34ac48440f1921e19f448940c79a46189c40d80c712b2188c313867b12ad031e0fb8d230c1619a43118627027a04c409d80f1187e031c0208ca9192a23c40bb830106aa2d1465640c78cce19a4311862902fe031c17888f681e3189c47040c78cce19a40bf80c70412325464781f303fe08140788c9f1936329465682770d2205f2063ccfb1952332c103820103ea356469480c71a7523de19e873919f523c63118629067a32a2470c4ef0cf62fb240dc57f0c46189c40d41f79a46188c31381f71a4e26cc27788e101fa26ac2bf881a91c318a431187fc83ef))))) (q (q (q (ReplayFast.packedGroup 6 0x54c2a18755200d00d61af850b06ce0d8c11a8333006a0c44032867b010f26a45978a671772336c02840659f7e269c5328bb712a601460a9816e806b0ccc1af80650322148c043811d066619b40ee82a702ca0c12018c35f046a043401a833300ca00c4058835f06ce043401a833300ca00c409583631a36050418880510cf62fa45328bb712a6314a043c0c5107621d2032c11d0c96016c05f84c50712187c0434031821a19bc01885390a46064401a833300ca0314340868711dd019601a810d00620ccc3368065048e0a240a84065821a00c401a833300ca0d7c1b3814103020344154892a81a309a405d866f029240bc08e82f1032204ac0c18159030a0dbc0cf80d3068239ac7528ddd01a23d1a069ce8f1b9e3b440698b38833f3b6c1a08f36830b3b9c7c58e7b1d6a03446f94183866619b40a840d181a20c320c0c66d051a09fc0a84165851e05462fa892a8283043401a835f022b0474325814b022a1314184828b069d04561c481f514ed0196086803506660d7c1b3836310ae3a0c0a889950cf629340838b40806b04343378031032214e4291850b06be0d9c817812b09660d8c11a8387006a019442281470292215c08a81411d061a040a8ca4f132e041c5a1414182821a040a7836d1f09053e522898d020e2ba20a0ce5d1cf605041b8836d02a62bea08ac11500a2053c4c38a33158a2b040838c52829f0de47c24115a05e2c744c7882d1062291c5908107018a39746da8e591d121ddc1348151029e20fa032c3870cde14e4285902f00ca1bfc058cfbf0cf62cba032c06501620db43438ee701df1a0458a40b180ca02c457d8a45131a054c773816f020e215c64740b18cf60dc44c58af902a63b9a032c06515a6029633d8ad080cb215c02883790cf6254c73d40519772299c5ce8cdb18a500d61b3836306be08d41888845030200d4028815300ca261c4c08317134d019602b86870626260a02bc97f0642262a028c05100ae28c41908ab880af1a1c1898a4c80a32a9c52383171f7d00d61af838706ce40bc773836306222114252403180ae00d41af8367021a40bc76d8031023a014418880b1014a0e3c77386d90992019455640b184d209bc1c48ee6814b047474782f1096608d405880a50196387412c8ecd02ca3972058c29d02561c3482f81151cb9018e02e814a80a30d7c1b3810d205e00d4018832f1dc100c6086835f06ce40bc01a8edb070e3b9c0288ee1096604ac0a381491cba3a3c6e78031204e2862028c35f06ce40bc76d8ee704de04ac1b1831101622114028818118ce3b9c1b382350db23f3477787371d1e397428c806305ea38740b282591d99018e03980cb053a1a74234405186be0d9c8178ee11db619bc3348663046a373c067805104d2018c0f68e1d0db61abc34e829d01630e3c1c38ee680c709a476d8dcf019e3b841058ecd051634141c78ee680a30d7c1b3902f1db6373c0678ee1046a01441c282591dce3b341378cca80a340bc1c28edb1dc238746e78ee7019600bc137838f1a0d00d6086812b06ce0d8c33785351a1a22fc01a805108a604740a38145108a018c02b8f631ea63d7c7a68de50316105c830818118ce38bc13486ac80c7043429a8453028e211408e803506c6015c7b186e51e99015e086866f0a6a114c0a38845023a0d7c0318d0d054e1b84235892a80a3043429a835f00a100d6086853506be00d4028c6c7098100d60868535025614b4259836706c608d401a8417049e09640c2818300a2015c0cf80b11e9203bc752419f9e323a64077c4f3087a32ac07740b1825612cc0cf82570df6279c82f84e101de3714763814909e6211426181811d5d015e7a18f171d86067c36580ee80a312cc08e8147028a21140288f7b1c063d0c78b838f019e02c2028c26f03061dbc02880cf04d63df47458f491e320e3c0cf805684d701d4279843d193906167c68f891e760614279843d0a3e1dec21f905f04d603bc6f98fcd1d6900d60868535029a08d401a84c11c7604ac0a2821b022237ca01ac10d0cde14d4686836309d600d23b7ce071bd61b96279818089d7043427580cb04de04ac11a8453028a3dd41c7829d0e1a279c36d8dfc8dc706f40e1802a8d5b146406444eb821a14d407dc147098100d6137812b0966393401a81470292382c70a8da901de033c7e98c890d5a10f422080fb1c96393c44f8e24806b393445f8845098638cc6338181071e19e42798e4f1c96336444f8e2b006a38920a0ccef028226a2252cc670cf613aa0a0c379130d043642b835f06ce04641af8367205e0d8c0a0810d0326035c10d8e83094a0dc437180fd12511b8e52c89070ede2952252c4a511e62412122c4090489129607e80ff149110de24987b282830d7c1b3902f028204341b18b6303260e2406b80e3118e2cbc49780fd0949091621b824482df05bc37286e30e2e1d9c66482de918f2d8c1c4902f118e2ee44a3815301fa3972463c8571a46129610d83931cd90506086836306be2a244898a4f0ede215c53e410d86ce0d8c463836706be043408cd03d032504361af8367205e0d8c4dc8c95096634c464f8993131e26444798119063e122c252810d028134c63378784932b19ec4ca4c9f8d0226744cd8815193e21141888c528233263c4798e591cf639741ba8118937332544dc899713520c7c69888571369) (q (ReplayFast.packedGroup 6 0x21ac00380c1017e016c02c88770716176c2de8d01147d0d3e00380bf00b60164182834f19c61c041c4436f8b5a29d21a5c34b0cf621da1a5c57d10e1001e003887686831a0c438430f84b23ad2003c67d10d60c44187857b000d0cce1ae87ac861f19ec438430d891a270a0d5c2bf06ae0a240d5430981fe243217fc6c108920afa17cc1d51756132c5cd42af90de1e62153cbcb0d1631da14ec3bb07110a061af820e84ff18c457b426b97ae1cba134c4b51eb909667c384b51f0905962468b92806f032c01b816484af1a1c3418b8a849f19ec4a9424797521a04623424585da112c3a8421788f617d20d0c1a104e6085a0e8c5a70a92088c1bd412d86be089434940c9825a032208bc18705f2045c0e841ed80fe175a0cfc6270d3d060e4718e0a82e71604495416f96c627120b2c0ed02da1afa0acc36303820a0a0a8c3290f81053e1d9888d1001051e25a8eb2811710bc045842a8283025c2d98432823b12340a98588821b034429d8a0e81a314ec57040878c7619b43c3878f08c6156c55988d307a900c61b38031021a05040a38897006204340a3814101a20d7c337814f16ae312c0a98087063e26ec4b38d1b18462cf4083811d0e521cb43ad851d0b36129c0b98743074e102c04183e30e1e303208ec153199a31aa043c66f023a021c625414f8d1a05020a3c03106ce146c0ca414181a2051c086803106ce19bc0a08baf133e2f0c5de8785172a122c083814f0af22eea0a7c53b0b022dd41d78ca1094d05061b380d1028e04343378141176e26745d987851726053c5d881510b022dca0a8c53b020e13741d78ca10951053e0a0810d0af22eda0a0c1410d1219bc0a787850afa2e620a7c0d1021a0d9c1af82350d12053c0a889a70afa26920a8c689020e3fb43b0859f1fee3efc2be8b2a829f1a24068803106ce0d7c26e814f108a0c440a88087163615ec595415199d215ec4d2414f81a204340188367046a3efc4d38153029e2d4c3bc859f0a850346018836301a21a5c1b180d100621a9a068c57d01a1053e47e8be0828f15c40a0c031100504763c28c22821b00c440540fb8b5e17d2068c03106c610e2066c729075e2d6a028c0111a1500d6066824480630d9c1b180350062014434380d081df112c1bf40d190ae1ff43408c3f020e2732028c051006a03441b682bd00620d9c1b180fb151e0c4c16f8713053603bc1a240fb8d0e00d2068c35f00620502028c03500a200c43408687163100c6028836706c60d7c0a88031157621141888afb131a29140a988b510ae053a018c151108a0c4401a803106ce0d8c33780fb067615c42be857901a2142c086811d11f6272c4e389c1080e160427289ae823b0db408e81eb0e260a6c1a2868b17b9047642b8d22821b244c4c28a89195203fc08640fb82a200d41af857d02b10296340868711d50146052856f014a051c325803506ce0d8c33786690cc619b40c1811d1a52148c25e885702de02dc23d82af0bea03ec2ee8051108a15ec2ba831105fe18842c985470df2284c3408bed135e29bc0438bf680a319bc1b38183023a00c4694836310ae051c01a868102ca01420b7c367030604740c9410d90ae04320b2c36306ce047442b866f1a52142c0b28146826b36c409a8e5282cb05940b74183814a192c26084c50a6a060a0c2c07b04b9060e30f835f0cda060418781f3061106061c4828110cd059648b875f021b059453e40a5814a0ccc49540a5814a24aa028c50b1206014447d89b509ce2732028c05112ca2564086891280a301442738c5d010e2a92028ca7d00a230820b7c03506ce0d8c69540a586ce19bc1b180d10a16051c01a81510d1625e45ee89cb1546029462d4165984226d40a980a4828f0d7c3378031028e0ccc3c2803502ca15ec340892f16861394599416586be00d40a881598d162daa0a8c6810069051e1af81418dfe00d207dc367189d01961a58d2f063e24b201ac85706ce19bc01a806501a3211426081471a51019640b80350cde0d9c694851b00c9021e0a98cdd143a150a032c35f06c60d9c0188035010e08d407d84c101a240bc08e86c700ca138c58d8a51157a27940a981071cb503ee01a80fa80cb01945f040fb8cde349c29c40878cde14e46948087176e138c6938b72810f03ec422403580620d9c1b1835f046a142c01a808712722ee45c984e709ca2edc5b9857b1769021e0438b1d14aa266c49a8153102e029607e8845062205ba043c08711ea139440a85811331021e04380a5124e139c2728fbf163615ec33e8b2a814b122c0a984f70ee61de438b859f014a19ec68f8ff6814b21141888cdd120e1394528857b0cfa298a043c48b128e1d7c5978a6709ce054c5f084f7108a197c3b94035806200d40438333014a2e745f084e31a4e2df2052c087066620440438333014a122c40b40a5810e0ccc40b80a5010e0ccc01a850b06ce0d8c40a867b1256054c4a9847708e213dc5bd8b8d0ee60eac35a40d1934e138c4cc40a5810e0ccc068408786be142c1b38363010e146c052410d82a6122c5b081ea81a7054c24580b0814b0d9c068881508fe029440840d1846a19ec7df40a58916054c27b87790bb2401c05240358a160d9c1b1835f006a0344043c0870622211463340d1806a0d9c1b182350cf6146c03240b1953e0d12032cfbf134e29945db8b9b15a2) (ReplayFast.packedGroup 6 0x18cc32781cd03aa167c32a87bd15ba205a0e6c4b90d06193c3fe853d039a1c042bf8ba8897729744d0887b172d12e640584ff0c66193c0eb8327090e0e9c25c84b10c8d12e615b87fc896314f46964413864a2e82203c00d06df0634405432589ae14c218ec64f144d0c263418aa0801b307400684ef05f720fc2cf427f8afe24aa006c6870d5a230c327892b0aee2364323800d0d0e18cc13f86550f7a1e2459882958afe167a142c67b171d00364658687001a09fe18e8d12801b003414286330caa1ef43c487e1074e10dc405424b8c261b020e7c2ad0b5a20e2006c1cf159a073c14a87690d4e073c13f86550f761d8c00688a90d0e2c4412542958d0e2e9a13fc31b063a25020e7c687039d08b61168218839f19ec5d681cf001a193c4958817091215dc2cf84850c8d073e3578683039e15fc19241cf8ae619ec5d68a850caa1eec3de82a30d06003432781cf102e12242bf8bd11286150418487b1165609fc36e8771038e2f2213fc36506ba263a0e7c683039a12240e7857f0825073e49f89cf120d07362bf8b98828718a414a400d8c9e0d1c00686af0cf61a1c18e8946801b003402fc64f007f15dc495400d8d5e1da435386550f7a1e2441f840700be167c32387e1074e1da435386550f761d8c38f87c309621ef43cd87890cf61a0c342868710521f844fa877d007e00345e8821306dd00363a4853d0286250c5d488690b86158c0e6800c82871d2429e8213028627cc5c0870306660f8c2c48b1e8287170c2b1855f00aa07342db800d103e24ca006c10f05f612e425d8491091a062c006852080bf1a9c32a87c50d461eec3b1871f0f8612c425687bd0f121a1c13f83a70fc22ddc49e8ba3178e217442d8a5d07aa043c2a081cf0b8618f417d856307ae12ec0a18491091e073402f818b140909fe3538655080e13fc3de87150d0e171429e827f0b1e297c4d187f7127d17165e385c514b909fe3538655080e13fc3de87150d0e14f413f858f14be11744fc458f8f8612c441688910abd09fe3c48829036214f43cd858f04fd101e3dd87630f7a1e2434286870c9e101c1be893b17421f844fa810f074e2e1425c8487009d20fe2bf88d88b8b150441645c38a82170c2af41cf8a8217140e7483b88d20884628483984be099c1018a0a905b1eec4e9863c903f0d2c23885ab0bea0104102888086df2e241998703164e32d2109c5ad03820ab41b182670c4e13fc3da8931070e00141b78212887b142421e463f8c6218fa25bc637096d1fde18a89e8869711c41a547cf892a2c02348c26d0d21078e02a81e28f33008451c40f5952603d227bca9309ed180e3438683179232943c5458f84ca163c301477d875214fc2a7477b8ade24aa3b8c53d0ee11dde3428bbe8ee3122466f8c828eb713bc3ad476f8b5a1ed23b4c56f11b11d7e30f8497092a1314175440b8816167a3aac3af075a2cd2205c64f0d0e19ec40b86470d5e251c5c784e30c660c74205427f8cf61d5413f864f0b3e1a1c3238347171e251c29e875115c11d5633d87548eb7135c49b47558b3e13bc26b89608ea30c7444c474788ee14e439fc2ff0a550c96192831b063a250a192cacf064a248214ec0bb05390bee0878d0f05f505960b28b9089d70cd427547378f621ef2397cba3121a2e5a209c41314c51c5e46d874911a9104e2098ba88e1f049424b81d68e1b0cd40974701899a122465d46e58b7631c2371c96f123e0dd449e46db93b627b2353c62f0d4d1b2e5698bad165e33c44a346c796de280235fc7d7038a1afa360c61f059213e235fc36509d5005e00b80988d6b1a1c18046af8d0e1ab633d8ad28d4f18c43198aee8d2f021434b469f820e1f7a0cfc5b3033d0dbe1b7881b205a001234ec31b063a24f234bc0ff1c151a4e3408bc88d1b0c5c18d8a5c8d131a1c595429586ca0a52334c68711121c4232fc4ff089a14e223aca7d06422e72233c47508ce0312323c68705090cce32e833289373f8424d408f855a023a2ebc3e717011746282835b0a0a11a41de8326885710ac561842e8b930cbc3234323a0261d4a130c26112860c8c5314261864a0982167c2cf198910ee21d8b9e8657071419545af98fe167e33d868716f910fe280843e8b3b0adc3e9417182e213ea2c5c46906b51626108874685ff02e40c9426586ce099206fc0df00dd001e00382fe8af7001c67941ed800e07b2135c00704d5150e00386e283cf001c0f3415d800e057228fc0070b15112600384488a3b001c2e84519800e33aa27bc00715a913ae0038cf682c3001c0b044e1800e172226ec00715ad1326003894a898b001c65f44c3800e2a2a25ec007107112a60038770894b001c39f447f800e1da2062c007018900ae003802a88d3001c7d443338c520cca229c1fb0be910fe2d98a74887b1db43ac801c885b18a41b286cc882f06c43c1440b8b3a10b2203c7f70d0e1a145ba43518116101c04c40d78a0211c42d587230ace035c1a8808b080f005c7e743bb82a624243be8344870b01241a842658b66025c132434f97d61f3c5fd41d3800e074a1a5c5ab1f850d0627380ff029d09661d7853b195d030630f81d6817f187c17740a586ce097a038c2591d6d016e1b380970b66099a02cc53b00e1001e02c80a5000d01662be80070d02001c34588e4800f0d2c43583410ae20d3c40f88610696))) (q (q (ReplayFast.packedGroup 6 0x5cc2be83b502e615dc27783bd0f9e0bbc017866f0cc619b4314880310ae213c238864d0ebe132431082eb034e152c22985930d3210ba277c1730afe0ed40b9802f0cde15dc02883bf08171d7c1ad43b582e615fc0b985770afa153c1778173005e0d741c3836306ca16bc40184ef076a11c40e043b58b5e13bc2b98cc30b5e0e1c100820708163e0471a8f051e9e08f41da45738b5e13bc1c383f48ad711c41e7440b8b5e102c12644ef89f2277c1d784ee8a9f00bc337832689df1b6c5bc88ad13be221455b84ef0ea21aba290c80f02e50bbe2b7817284630114037417382e608c205fc0bf05de06fc0e281ce89d30034517800d19162db45f088cd163108c611882978946091e33e868b16f908c6274802f06ba0e1c1b1854f037e071c0e2856b0b1e029c1188583108a14842c483c5073a0a5c12385728b1300bc1ae84e90a9e071c2b58583108a14841c385888b1f15ac017854f05ca07140e384e906ba0e1c1b186630c520a0c49588450a42162610083f59efe0fd47c242838d8a0a0c1df456b8a9e071c27484fd0b06285c0eb454f8ad624aa123c2470d1619f42a74247848e132c37e456b8daa0baa290c9df0db613e412c82a4817f02fc17543f587a237ba141c3c50c1e0fe2115c1cf05dd07c61e18d0309c2151c11541c19f0a3dfc1e68f8282bf019c105402f805e057c017882b0c520a0c1c381f103821eb442780050d7e0e741ef41f1850615fc017882b0a0618a414186cd001a21145bc8387031a07042d587ad109e11c400281f10d7e0fd4020873a838320ac2b5802f053e07140e08503059214822b5c7d7005d153e5d68bcd173a09645ea428382e60a0c36a829e850713a42c181c705051486800856a89eb030c1c544eb8a76157c3db855084a309443c087a287f32d741fc436d96b22f141b68b02845732e4061822a899b02dc05c85da8673151c16242a596962a441bc8a11163d094661e86f7187105665e98681190d034e33d89ee805f04bc017815901a5093612684cd185100be19c857d0aee0ce4415838701a613d4314802f109e1eb423882510b5613ac002800d07ea1cec5bc8cc303e100be19c857f005e028632386d6805f16bc069882b01820efc19c852109ea02842ef83870256153c1418817075e38d47b2820103d207ec6f68f211e9e00bc1ca82a48a9f16bc36d84f90a62153c1d78c7d102114862b7833889772b6440a868113fe02145c64251818213d42908251050613ac0df8547097515062a08c790b0f1a2c5e645418cfa1a4a19cc0d3125608bc30983388a632de427184f9991e25341b88375155513d60e282828977169437384bb057d13361d583af182509361d683af1809034e069824b8b0209fa0e7c61b05ce11a2069c541025e034a092c67d159d034e06981c1039e0932069c29f0c2608bc14f8283038a0b24309861f038e06fc298824b09ea003427c812516f20224069424b85060a7c29881c70b5e0e1c0928089115a092c38e8f811ed213340f483af05e6246a092c2c9049604922b9cf891e76161c7c7454f8a76153c06883af0eaa2b6c1b68b7e849b0934495453190560306060829e839f07042b781ce899b25b434e891e858b168416282be845708ac26643bb98ba2c641dd8c3e82eb312460d8c7b187e05d44e640d391f214c44b1892312ae034c49643bb939a0eec5b6456785ce09aa1fcc3f90dcd15862dc86e48a1b143460344df9fe2137c0fe43cf9efe37bc1e78f82876b0ed450684e51201157601383c48a83157414144a9895225aa298c95f12c614544bd452181020fe427544f5877e0f141ce85a501ce151c1ab8289025e08aa266c95506f512ee144822a89730dec174808103a50a9613682a485e712e417985611d5d0bce17b82f31d6912e63df8f24854b033c1528cff00c112c624687a8895319f44b7446d8cfa2492208c67d1615101e1d78c2f0d550f7e391907d0e050e8e23683e086fb1e243cd87e11782237a1a8c5bb0b822c32006c00d0d5d08fe1c7823e839b1414313876c801b230c343800c81af16ac1a8400d874600340e683df06fa101c405841111b2005e28086290b5611c439180d7070e064433885230ace005c3a9441187be202c1be833311b10e8e006815906fb23642bb83a307be16ac006841106fa0d4628084710e4606441a8856688230e8c006818d06f90e8e2bb81cd00620f7c2d5800d0c9e104440584710e46064429184a90bea07b412f81b10cf6191c3fe8c6707450f7e34383de882316b403f807b09610f7e327892b001a202c1ef8577031a19ec3278817179a1c445c7881111460ecc24583e70f0e1e3c3e487670aca10445a744b191ee098a1efc80b10ae07321eec38700090df6327868506fa10e44fb87a51451073634381cc82b30cd40ac4317862e138c26b8a78862f29ac2668a68861305742fa41cd91b215dc323864f125619ec0e68bad064a0a520e6c1cd119505962d48164839b07344058633001a13fc1ad8327090e0e9c1848317057a12c442f851e862f0c441ee88310a3d0c26323863309fe0c9c33d83a70c9e1f843c384ab0ece1f0c32a882112560edc27f835b090e22dc28588110612175c27a43099022208c5c741cd8c9e12e40e683170d1a0f7c52b832514a215fc18441cd8972101c0e68a5d13422e5c25d81070e36165c39741cd8972) (ReplayFast.packedGroup 6 0x7041158021004602f42a58323070508ae3e7822a8383014406c81370182236406681c10c9616ac161847104821c1c0a184531ffe420a120c84f0a0216ac2bf82408383014406c88d9026e16ac16180cd0c9e070459487070afe316410084de8383036446c81370b56030402880cd0afe0a740e08240853b19bc7f942418c960b0c3148ff30f0608ac1208663038a2d341cf87088483192c16186291fe608ac3318b4d085508ae3148ff30f06198c24d84c4838300440d540d991b204dc02880cd01b21f042d580c11016213c28f81c1032505be3af817481b3236409b85ab0182014406c816f038205440c9416f907e03040b740d991b204dc2d580c100a22ca4195880b0a0200de2bf80d9006e070615881c081b3026406c81c082df193c342868708c2149c44e84130b3d04de327813702de084e42b880282df030402880cd026e1f0446c864f02de200c323867b0d0e19a427f87470d8e31845c78a0116fa2b843c885c7082e09020b7c1370c9e200c467851e826f01440a88136820b19ec3438104826f014409b80c102de193c40a86470cf61a1c40b8c61171e0d044a3416f8efe1e3456541378182193c41f859f0c8e19ec3438817068e0c945d640c18c9e23640608333057a01440668137023f07a408f4137857a07140df8051019a0be406082bd00a2193c46c857f0c520714161865b05060f7c40140c1818223642d0865b00a2033409b87c102de0d743da819482df0af40df81c5026e014406688d9107e0bbc1154137819a04bc09b411f838a06fc32d82c30c52192c2b3830b060e151c08f829d098904de15e82e50182014446c81bf0afe07140ad82010426236406687c10b4205bc1bd87c1023204da115cff30cde08aa060c0cd0c9e0b24060880285930b2402882bd11b20334327830506670ccc4014305838a06fc175c1e9165216847f9866f0356069c08d82cf01f20c14307834d072214741bd42c980a20bac15e81c5037e033416482f9839e05d2177c3c31a06138419c42eb8efe2b2c0ee870d0711084e2f4821282b7056c1e3851906710b960f482bc8593236415e857f0362349433d864f0c8e1a1c4088817186a2e3a15ec051051b03343c142139426167a101c471100506ae011808101662524045846f0789069e0e983f9005505d66768ff2820b251c2738b9c8183030428f866d00fe020447881d681ff1a0c34440cd86520142057c47118c901460ba8577015e06ac00b833716f21a1c00b81ab015e0cdc5bc867b15a606ac5978173015e277c0ba81a7002e0cdc5bc856f0db614ec55b833506222ee45bc88ad019a205c42b8051054a19542468736819b139c2458ca6815f069c0d5838702ea005c19a8337019a041407f85ad042615fc05786810406253c61f40ff820a03340ba81a703560e1c00b8337051a2db463d8a2f01fe140c057842d0b5613a46458c1b0e56134c40e8c5c81ff005c19a833712f6273458c81ab16da0c444088ca902a603fc1a288170e52215c30a8cf1189102be0578142851b1a0406641058d0e03360d381ab02ea005c19a8337051a25145e58ad1165a0af4082881b042615fc1068bb7173616bc1a184e5019904160d38175020a196c2d081430591041600b8337051a2f2c4ff8ad103562cb415e8be102ea2f6429e8211020a17042b78bd285930a3400b8337134e2f2c0d58b2d15a20cd44a28175034e15bc5e9853b10220af45f086390622054c1a287290c2a1864678848b17560aae42b8816851b069c0d58175002e0cd419b8311001a196c2d081430cf62f3456989a9165e15bc5ea828d0e520d140a98810851b2b4c31989470dda181430a8655110a1b2c27383a7043710dc40b421786da2ac45634203877625ea0e0cb5f042d06ae00b81ff0db9069e00b8337100505d600b8337125505ce59782bd15a505761d987e9100101ae39c87ae80a32de445684db054900be4bd8175145d005e0b9857f02e615dc0178173034e1484336866f06ca0d8c028815d1986019c0358017006f11c47e189150115005e02883bf02ba081c10081a7005e0d8c1b28cc302e615f400b835d035604ac1c382d505d60b240b380370b5e09340e0868705f107061c3821b102905760b981a70a4215f4177802f0cde0d741b2836300a206ac2d783870cda0704238815d0ad6080c2fa8b5f01161c2c1ce85dd078a0a340e28894840700bc0b985210cde0d941b181c108e219b415582b10116112429c415d86c60d74331866d0c520f3c0ae81c505ca0a0a0e0c02f06ba0e1c0b980510afa06ac1014017805e0d941ae838706c619b40b981a70a42005c028857d0356080c10083bf0b5e0e1c0e082eb0c3e184c36c84be806f38d47828f4f1dc639d411e8036802f005c427830988e21c8c0c88523058f147418442038b5e0efc1fa41ab8b5e13e45bc853113be19ec1d786af0d0e15bc3198b2f0db60af429d8403091620420aec62905d6187c309861d058e0b241fc8951035600ac1fb806702ba082c1018b7103c101460d3817300a215f41c2c803109e147a028c1730aee00bc337832700a2102a0d3c1730afe05cc2be81a702e615dc27783b5005e0d8c1b2866d100611c41c28cc3008a24547e4438582e615dc277880308e2213c017836305de069c1da83650cda2d8c17f83851f920e741e28015038a07840ae820a834f)) (q (ReplayFast.packedGroup 6 0x8e03f8011004601ec0408bf1078a10c20c2c00f107e04fc0a0817b8c9e19ec343826b171d04fe3b4883f0c9e15342c185ad027e202c238829f0e46197c295413f8a9a193c41f8583055a16b400081bd03860804405813f0d0e194c0fe87b50cf6167c5ed8b8f175a2f544fa81f7010d04fe0e781d680d301fc0c2404d8126070c03483b90099041646c864f0406041446c8151001a0ab402d8aa90b4a04fc2ca8452820b236408284711015041646c880b001a169432d8151020a1ed40c7817a820b003c122864f02a20034405833d020a16940d28d7517e5069632788d9001e091419e857f070e09e432a87bd051a32940d28f66848b202c0c68150845301141e2417b8b4a05ec50f808107ee0b1a0f8c0e7106e08a40154161850605820a8c1510cf6067e327800f18cd05ce2d2830882a3003c46c864f100607c4122800d0b4a196c3278501051e0a7455b8151033e00c414f85b7102219ec3438bd502e62eb429d84b0853f11c4428429d88e216942e68850851f0d7c11289310c0e182c339428d8f7a0a8c14686f3007a2d12146ca890d022962141c22909ed09e631986ae83e319ec2b781f084c316dc1be4245801e091201ec3af00790916343831d0cf6108400081b10c9e1abc49582b70fa607562b78bd4811f1adc67c405f85a20752000c05f0c8e091433d8001011e098432886530c9e24ac2bf81f70c9e24ac343812b05e2167c2b78bd50a7603443c3878f08c6156c2b1855f07aa0f5c13c84570dd63c52135c81717aa14ec0d0814e84c319ec000864f001e240a120c3b3094d0006122800f0002193c33d81510c4e1ffc343892b10061c4427f8931140219a40fb888718c61e3c106856503ae22ac30d881107c61af41f3834683ef193c1d6827f0b3d054633d868702a1000634381f70ffe0904327867b165e2f6c15c8c5f140224ac40185ad0afe09842cf856f10ae00041d685d51042328a120c6870cf62cbc4d48b9d17b6228c5038cdc83ef1a1c32d81f70b4e0904130c67b0c9e24ac40187b50afe0ab4018856f0b3e20845d68bd5075a021c06842418cf605463278b9d125605442bf84e30b3d07de33d836903ee09843278a6705721dec12042618cb61a1407f8b230b421ed20fbc67b14ce28045ce81a107662282047c80b011e2362086c1f714ae0c6c51b408f8c9e003c513808f0219091633d89dc811f15bc33d800d011e003c0f8424197aa2f9c50041f18c9e1a1c35787fd17aa0714500410d8cf627742bf859f0ade003c3ff8ab703e21a1c15c8bd501a204343c884870b9607ac0eb8cda83e3193c0f4c6ff165d078e00787fe83ab152465b41d3896618fa0e3c03b03c5036627180d8838b06d42ce41c185da09141bf41bf940e221a0d7c6830d0e12747ed8ba88357003c0b741a7891a33820d0ccdb14cd05d6341826082df193c51d41518c9e1ff440b80d90e2105060ea8321062d04e61978c2d03ea333a097c507002620ca08fc14d16a9036608385f70faa1952066c1910a3900f6271803c81630de40a980b0817b18840d7846880a30fac4b881a0808f02141f388d6806f166c23c40178a120502007c00f0ae21dec007c051166e24ac0078333002e003c31480510dd20b0c49580bd006e03342bb82bd037e0714023805105860ca414f40478b56198c337849b0356011a066c051006e0ca408f8782806f033405e800f1256014437483291fe61e0c2bb81c5100619bc2d58036819b196c05e800f1256014416183290dd218a43c18577037e07142bf828305d60f7c0ca40bd817a01441948138817b24ac007838500a20af406683291fe607a400781bf017a1f3c2a58663058618a421d861102e9033602883290f0606fc0e282f8817b071c1a940478cde19b4135802b034e0e941d08a02801f003c00bc0cd02a2005a007c00f019a04ba007c00f0b0209fc007c0cd001e211406680170dd21e0c0078ff30cda03640ad80bd1256047c023415b8af200fa09cc49302e9036600780cd07ca084c00740bf8e7e3482007c0cd002e0cb400780cd002e1ba43c181c71fe619b405e892b017e15fc023c139008e0efc079880301b2106c1f6844b08a503ce126834e81b30d1c40887f307ce38fc25d8f3c817f033400b800f017a1ba4120816e805f17a4509400f851a15fc05e80cd002e1ba41618ff30f06071400780bf01b21c84023802f01e6183c0e9811b197a0b3a079c28d019a005c3c181bf1fe619b432d82c30dd218a416280f3118a0dfc4d985cf08a503ce06680170dd21e0c05e80d9017e011c1618ff3038a003c017861102b640bc079415b819a005c3748783037e0a3416282e7017a036405f82c31fe60714007866f098a0fec16283e302b6011c0178201029614ac18188030a72113c0ac87f318fe0fd41f481f0805f0704340802e851b033400b82c31fe61e0c0e2892b001f19b432281e9060e003c1c480c3051e12e455a82e8817f02fc06680170f0606fc0e28581039e075c40141f18d8631ea05fc0cd002e1ba406c8ff30f0619b433781bf038a02fc17781f0848323743f788431012224c42088ba838307044a2422b876628aa0e0c9ff134e2e3434b8b9a82bb14ec245815c826f0dec174854706fd02f605e86e900a102f602f80bc81b3071c14640c18306397a05ec8d90ade033409780c100a20b0c066813701b2) (ReplayFast.packedGroup 6 0x4c45b3409b837e117204cc099013600c4070427b84f6340a14ec2f505ee3e146568f2a852b28f40838988817f19b43318a4b032a19bc05f85351a510a4e6218681174902fe3368663149606543368663149600c405f428f8d6a135c17d428d83d614ba143c007070d0a0e41488b884f7009400f85d10335015e003805681270d9c04940af8b5602ba135c00718cd098e327826a83f718bc131412f865e04ba0cfc007033d035e0c680d6825b04b40fd8b2481b3036437a4279800e1e92079c35f055203ca0a7c103029d09ae122810481e303c4214857d122109a6280876c84cb0d1c3f983e71021098e31a863b189100be299802f0be909864f58a2f06e227fa12bc12b048908ee0078a4081b7036c11d4245801e07ba108c211124105762848367012e057413242438d162c5a11fcb17161e16e4589423b884a2a343d3421d86ce212a0bfc44d018905760bf820d14b503ce10e8262805f003c017829501e500be29c857f0a061c8c07980011a4200bc2ac83be805f1c8c29c850301e60004100802e81e715f40ae81b10afe14e42818d210e4608ec2a680f30ffa08fc44989b1181230142458107094e278c3b08c190b96033448582e2847f1ff469087230afe08ec2a680f302ba06c429c8503047e199440a423f847e090c12085fb111e154a121cbeb04861e442e582e305c2001c15b8ae6848722f40688c370b9a30c211fc75d0ec212ac2e5874a84771ff4690815d036215fc29c85030e4615dc07989bf189a30a42458107094e1d842e582e305c2001c15b8b0880e301c4187415d8aee17ac3918d210a72140c2bf866b0afa15bc0ae80f3077e19bc7aa8a131e12035410482671c7a39f47b5823d05b627520aeca6d17f62f944d68beb17ea2ff4083815c8423243c1898942821b001c0868a8315ea0c4c5d540a58b5a0292060c00f0ff9019603280c0840709ec2208b510cf2117a0d7c1af1eb507de1368c98810301ec040842e83df001c33b41ed88e214042d582610be9077e0da86de839f06d415c8211117a32cc3c387910536171c11f83428387305456f8375170d06be1348ea6835713340cc414792c219f44ae4071828e01c209ac8ff026a04ec0988dbc8337004c2ae4185915e3dd20bdcf4d1e0609b40bd4183888e176a0bdc691193105ce827903304c5001e0bd857702e6001c323417382e615dc0bdc311192224aa0b9c00702e615f436b4173800e0c4464882a682cb119c217413984763cca069c9c101a62a5a08ac5bd18e9034e0838c2a810f1384217406d8d023102032ce0b030608f4733402387723452003c0070c8a19d2003c023000e0194495856f0afe003c0b2890301a6066c1d787fd0d0222144a2878f09ca21fa032c80310ae0194011800f000e05cc40184ff0c4e240c31b813902ca24ac498817b00da04542e087fd036a13aa036c00f09fe189c49881730b421b345f98b6500da11c405f406d801e05940bd853b1206242c04380850ffa0a4c0364139800e0b2c32e83110c92077c5e7861b03ad019600380230ef6003c0b981650a760194481892b0272145424687fd0d0215fc15c8945033613642cc4087801e15fc0cd80d1075a1a0404384d9128905ee4ff841513a901960328b2c82e72a0c4af831f175505964b98bd3063e2a6a09cca8712c60c7c5db4115917225dc18f8bd881a7255c5cd831f14f5001e003802310fa1c82003c87d04fe034c09c800681a7034c43e827e81a7001c1888114800f008c43e8c7f0046001c0b2817b10fa003c1d781590ffa05d4069853b05ae132c5fc41658ade0592069c17502e6101c069417b90fa205a0bacd1d175505ce60084071891057e1438a76828314ec67a413f98360ecc61f406d836a090a003c141062205940c680070ba20054097813f00da075a003c311028205942bf84ff1a36001c2d682ad02de057c0ee817282df11ac32f85f482bf0ab42bf854d03ae125c0af4007828205940118311000e077c0ee887d03ea07bc0b741738a563434062416f89fe075c193814b090e186c1d381910dc21fcc0ac8811110a11ac66087870a720d1c3b38824800f153443e800f09fe075c19384870c36125451a83a7011e0f0c033820b112a17cc2f882b10ade14e428580070fe605641a388110d4a22120afc4ff03ae0c9c24a854302be0f0a0b2c87d125501b60de81db107601b20a0c87d100501b60ed8c51209e28d2011c8cf001e05bc0078653004601b44058d1b031a1724327892b02f605cc06b412f859a076c556406d801e194c0b2812f0046202c0a0859f00da15fc1d183a702e905060d587690d0e19ec1d78185028106ae33d816508e90696316888a82cb04bc011864f10160634495813f8b5614142388723032241f4045412f801e05940118653025e15fc24e8257076605d2097c1650b3e1da4343813f0cf6193c0978817030b34445d641758b461e2c0d787e7110d0596007883f0046202c0c6800109fe15340478326825f19ec0a04093812604ba011c023101605940d582ad0b5a00c40c8818d02ea000412f829f03da1c8a0bac201199d05962a6864f107e160c011800f0b9205d20a0ca9d06422f52011c00f0c9e008c51d413f875e0eb45bf402386de003c0b78769107e04fc327854d0b0616b415681850046202c14f80cd001e05043278687102e167c1a381650909)))) (q (q (ReplayFast.packedGroup 6 0xa8c41f8247015600f402d81e30e2a1e240a185b3003206c402181bd10520b040748b3e8033050c07d809702ce041417881a50f7a1c540f1883f048e016c020832f040e02ac02881a91e3a068c048828f00320b7c15d805480330cbc78e824705e23db477080ed003102460d4832f025e057a02acf6d003301541d483b1003209b47a64051820a20fc020832f0286024404b8095034a1ef412381e30e2a1e24178823501320a3c0fa8f1d00aa068c0288f391cd23cc476983a9076209b4076801880a30154028827307d61f84377877d076216fc0e4883d02ae3b8207dc1e305aa20fc12380fb0a12140428280d881f7050c41f805b0b6604140d287bd0546091c055803d0c9e10cc3e7881680b704140d287bd03c6016c0d88c0281d314144a4857a80b7193c02d892a80d316cc427827080b7050c2d982ad00d2016c138880a80b7050c156805b101611c407485b301f509561a5825503d9050e0a188d8834f18c40d34143860a22cc00783090286001c65287fe82870c24327800d1016063432d85a1048a050c3ff8ca511650c262a687bd034a15fc0684305860a078c0da88b2860b003c0a881a50f7a1c543c480070c9e15442fe82dd0ff904f609e8282858f19ec16381a50f7a0a8c34383051a36091c0558bcd060f00f412b430599a20b1e1b782c686070eac12343018a06094c49542fb8996091a0f7c2d5031a07ba17cc68104d509a6134880285c706d417142ef94260f841234087877e012c0cd85010b66021a176c2ef05da15f45d4415d858206c40ae42ef86022eaa176c67d1759031e0638418843b031c10e42eb818e179a174c0c7109502f606380bc816b031c05a42e7818e1d62172c0c70f590b8606386cc85af031c47042d1818e1a3a131c0c717e5094e0638930833f031c7dc4165818e19c206cc64f0872036422840d18d0e091c32380ab01a2095c271803d0b2e1f1433d819f15a618cc32a40d18c8e202c0a8818d001e031c12386471016054400684191016215c542864f048a1d6c32a87bd0e2a1e24131816501a2094c2b7897c82cb2afc529845d13e103ce2d6809701e614241ac8164859b031c21e42c3875a0b0a165c455048d0b261d7824681572044055857d19a909a6063826883e306d444d82c083a31524012801503a207c41b442c782a2191a162c3cd048d031e6c680c719cd0b0e2bf8246857f0a5457142a192f2040c61e417d983a05f214bc0e50979045608a85c10b7231e213ccc6d0ac231ba08ac11518e5091e2d782470afa128a138c0cd053d09664c38107146507de34281f68217111c05640a38216028a0b0c36102c1095e44186fc84a7180c2d141d58cf62d0a0d2c67b0d0e1a145e2800703aa1a1c0d2828f0ca90756343867b03aa215c1298b9c83ab2364003867b0d0e195431781d484a7138c17d401983920062039c07307fd071e03981c6800701cc001424f80e609c20e4c07307e5070603985ec834301cc1fe4179877a11a20b8c66d057d05a60e48468815720442be8cd6813b08e411e8ef480f3093c0d040778c361af203ac74f08f101ce039868700e619ec43c407380e602ac2be81c080e701cc03a868b100e15f405540738156027403c868b02e209e40398077083a05a4473417182e215f441341718afa21f43ec4079813a003c03c80ab00e601dc08780fd0d1631a413c409d801e0a5c0554079813a01e400787dc80f302743f1807900ea02743ed80ab00e601dc2bb856d0fd61d1420e81b50a760f6a03cc68b0fd901d604e807500f201cc0bc88c10fe2094c452848b02e1094e431817911a202743f888c100ea01e403984ff0f0a22c4246817082f3218c0bc868110b105e60bc85770d020706211886c82f3096412988630382095c340807500f201cc42e81790585095e055862300ea01e403982a10eea12bc12b884b09fe1a0442e87931099095e03a807905421de42ec836306be1a044068601105d07062d380ab013a095c03a80790d0221243fa835f00620704429872d0b360a82129c07500f2094c3d0859b04b21d0c15086810587213442b885284b31a0442a4253815601e403b825904a616342c887170ada1d1212cc57704b2219434588da84b301e403b85910aad094e34088648383027412b882f10922164300843f1019027604e80ab90e61a04476409d813a218c05541798e860ecc3cf40ab90b21a04468409d813a0d9c12980ab001e0702055c07900e601dc32e80ab02f2331c12c8cd282f3410c055409d80e601dc04e80ab07360fc204ec00f013a1acc311807500e61a3c0bc8e1a852f1a2c2be881884f315f42bc88d484b31fec8014257a06202aa0e0c09d0d65024e30d8497092a088c0e0809300550496327800f0d0a09e2087c2570afa043c092831506321a52087c12b0622049418a82570d72211418c80070afa16042bc82970586297452b84d9021e0b1412c8a54858b1c3c76042c3824a0c5412b85710632297a11dc411160d049612b823b024a0c7c0038ad2824b15f418f800702490af62d58d168477001c0958245146615f4345823a851b0a3435c42b18cba0f72111c0290b4e152411142a980fe03ba111c22301dd065642b8d1b1fe20652077c37b01de0d5a153c5a70cb6292a0fbc2dd0d71074e067826d1fae07da0dfc327008a162a070c79d03a63122032c06513b2) (q (ReplayFast.packedGroup 6 0x20d43b9860502ca16d407982c3117900360a185a50019054606881438602200a09fc489094d04f60da8a1505c5005e00e8107002d011e29e80d101e602dc023881482731a04176413785c6281c0ef412f8036058411085b4824b0f54123411b87b2091a08cc3d1048d04561d4824682271394123410588b2091a080c3d3048d03fe26c824681f70a2c1c54073800e03ea029c05300e503ee087821081af0634122409d8aee0282025c04b013a389c11b8e2c813b027409c40c7868e16cc06f8577053e02842db85eb156607b43ca40a5848e0a9427c825b13bd008e01189d703e22822051c3ad048d020e15c82b7003d012e77a8e1f04723bea018c0df0aee028412383e9089e2142000c92b1006020c1a380ab006202dc00082ab0146012c45e878f0aca1034227853d11ae165c3c3876710061bc462b80a50a1605b43cb403181060d1c05580a3009622f43c38767100609fc123854d0b56140423885390a16215c40b86f10f560f8c27287030df205f424c8d1901ae0ac401882e48107020c051c80304fe091c1d383af0435020e0418213102d020e05585a10096200c00787fd0106041c40a81ef04c615543c885cb05821bfc02e4083911e315c02cc5530ec217f4453404b900609fc123854d0096196c49580f301a200c442b80c705ca205c40a80ab014603040838c570ade1d7402c80de809724ac1a381b1100609fc12380f301a216b401880ab055a097c133820d0106012c05b82e5057a40b427640f9831a05f2079c1b5018103561f380aa814b122c115404b8a7a0f9c3f283ad079100be156802f070e0294017804b065e0462052c02f014a0d9c0cb81e701aa012c0a4802f0b5a02ac1b3904f202e05cc7da8aa9026e0fb40bb865905a1035601780a501ca066480980b4805f00bc401404b9006012c01780a58b5a0602017c65d005d012e025846b08e20a5c100825d014a0352025c57701e602d4017828701f211dc235847b08e20a5c29b8247071202ec0c283bf0d6e1cf412e804b0b1503e62d680f3030200be2d6835f04a6067c01740f38cba0a1c0fc40ef8e2a1c9c0ae40ed808619fc02d400180020992070c00101c103a6000826081bf00040ac40d9800204fa068c001196102f60008174816f00043f940a38002093204cc00116f1025e0008846812b00044774093800223a2048c00109e102060008b4880bb0004596405b80022f0a02ac001171901460008a4c809f0004521404d800227fa022c001145d010e0008be080830004646403d8002306a015c0011891008e0008b3a803f000455c401d80022a9200cc001134d005e00089cc801b000400e86250dad000646c85770001002608a8278800b0b8449540018c8e050c0008007024a007c00640018286193c0048017000a186c30f8495005606943de87890e2a006400081b10aaa15441d385fd0046169c11180ef00fe05a416e8a610871008e01581a50f7a1e240048019000206c42a885fd0e2a003c16e8282803300ac0d287bd0f12005c00280090286008c00c88290aaa0e9c01e40198286006402085ad10dd00660d88043005606943de879b0f12005c00280ab0c3e186c30b86110032050c29e89f50fca091c106804d08d2076c05e4043800a005c0a180410b5a002401187f88083050c00286171496005a01ec68714c21dda011c4950c36008a015c017000a125430d8009028600340a880238b4e0aa40494005800a00f40a180090056000400b854d01a20034011822309b9001600b800900560004283814306ce06943de878905d201042d682ad19f6274400284ed02a9010600b87f910260f2c3f0403d8286002401580010c9e1b3c157402b836200ac0a18017054e06c400b8151034a1ef43c48555074e1ecc0a881a50f7a1e242a885fd0e2a003c0fb402b801e00340d287bd0f121c5409e40178286005c006880b003f031c0a84017802e236200cc68700120a1200bc1a50f7a0a8c2bf8247060e02aa004c143020a078c16a883f048e016c004865d06be005c46c82e5014603cc06c401782860734004c05b03c604140d287bd0e4a1c9c38a87bb05e210140a180ab002e057400c81a7091a14f429f867b0d0e27240a98fe30692040427d8513031609d41c083ef00121cc200cc019020a065435a4019820a06943de871503c6005c0f5872702860574151883f048e02ac01e854d022603f433d8959058e307a00bc105034a1ef402d8789002e0e9c3f08040802f010c00c87cf0286041402d8017032a0a3c00f85050b66013c4a48433092e025401580410a7a187c30d8105028606540d287bd008a1a0c0ed8685168e09240f6852e808b121c0f182d5020a06943de87150f76050c318840105b21a14146860904aa03fa021c105034a1ef402d87891052010633d8b68803f07f416b4019820a06943de82a3107e091c055803d03a9005e02d883f028616cc2a68019004a004c013801f078a005c02080df00de10cc05b823317e1005e00f8105107e016c00c80270286153400983c5002e0cbc08d81f5059e40bc07c401f8032007c0128505037d006602e883f048e04140d287c3095a153400c83a7008a010c01483c5032a0a3c1eb4043820a06943de87890fc20a8c41f8247015600f402d8143115206943e184ad0b66065428287cf051e00ac1ec844f0101006608281a50f7a) (ReplayFast.packedGroup 6 0x2028c6430001013e2b48000809b1a04642400b9f163d847968e891c0a002c762404b8276370a020c4f50a55001e0008041000e003c7b983130afa16c2003c00100823dcc003804b0afa090a025c6810081011e0038b0506262a52020c0411f350116164825680872114000404184960004422800105da0bec12b800d045e18441ad403f847e0d44578403d8a36000201bc00905920942018c0050b6100be53982cb153100ae117800080470b240a04017802e26f44b440178a2a005a00fcf7f1bde04647c2401d854a13e417d8a22803300345ef835a802f143c4ad40118ae20002006c00109fe3092002c57d000300fc13f88030022001400b892b000200341b58099000e00642d6801f055a2ffc3b78393003a03647a5401f802e24ac00c84ff05c2000400680230b5a02641b582ad02de007400f817c8047004404a837113f5007e0c882ad019a03140ee8036803b04ac05f40198002003404c800705e20074008801f001e24ac2ef801709fe001405080e9036a00642c282e106d206340be80ff0ade037c02b8097004632943c880a30eca172c17e82dd040617e200cc001001a03a400883470d020004006801d00220014050803d03d2028c0e7400d801e1ff400c800d031a09140088005014202dc34080a3005601e417e402b9256006400280b7002e000427f85ad043a33ec1a380ab1af615bc1f39017170600c2006c00100190066000800f00221ff437f800f00220be4000800f1256005c27f8011000a028405b8681014600641b4804505c2073c1a34019802224ac34080930142001405b80a3002e288405e82b9003216142b780df037614ec17e88851a5a06cc0db87870f221244247829b0bca068435d86fb0f960e5a00cc92b0b5a028400280b7102a005c51080bd068e14f400c85b70ade03540184019823a02aa006c6ff0021000600787fd01420064000800d000a205405b8085014600ac1068c628033000406840119256003c008802f0142001402a8041000209fc051801900ba109c15c804302fa03f416f8719095615bc0414043808600bc000805d0572005c33f805b03ae010400c802f00020174021801714420bb405584970a2a054c0b3830d1dbe0cbc04c4011805e0104000800f0021010613f8017005e03b40c6817d000a01540218a2105da03fc4958367002e141c31b82e101561a841a3402f900600bc006800500aa028406b800f084e09fc0518050805f003c00280a100aa01342138019010a24ac161809f036a15fc70f808f1c7900ae050892b058600140158347008e02aa015c017058606d42a280df0a76235c1f1807703ad00160028802803f005c510802b06e20202002c00512550046027801e800b00141568017002206440028069109e16cc510816f057a03142e980df03f6031a008c005005e16cc00b85050f9e004415680af02de1d4c05f82ea8023091400b8d6f017e1dba002c00f01a20014010807f002201ec05980bb109e072c159804a800b005c02c80410a0a001449585ab08e21c8c0c8808b011a075a002c0170ba20104282809d03a2001204ec059019a24aa04bc0a1002e288406f81fb09d5020e44280de80b303443fe877b014209140be804101be14ec09e80fd10290106060880300b207bc0418097013a01e416087190956015c2b7868b008102763408058812f003437f80588107005c1db818d02fa288402c8681005603fc4958d8f016901660068017076e2884176804300ba200c0f78083031a03bc0be876501fe0162041c80303de003402e82b90086005c51082ed076e0284026818d036a05f416e80ff0e261d8c02cc4b70155015e02c80a080a3017402681b505f9007e0038051003e0172027c0171442003c086826b000e0cfc04c80ab009e145402b8083061901e602280a1036a055200ec00f003a109c1b88050809f123400e80511192013c28a80b080b31ee406f401792560164070800f0ffa205c34080790aee09ac3b080a10b96025c37f8001001a034400b82e2812f200c04e80bd18aa3374333817c80b3038400782570086109c02c805d013a02f424486370aee028403c87570ece338429d853d01be0d1c39a83e3106a02aa03cc803013a02f404b8fdb0152205202cc257000205441768489009a003c21380e10aee028400681b500f2223c02c84a681c3205c2bb80a10afe0b22054c4cf01f1025e083813e806f087c148401f8626007a000c0ab01c205340ab8347125600bc01f80a106be197408f80a9041a09a405b853d0fca200c00087a10ede025c01b411f81c2053401f80a102ae0d1c495814302b2047c134809d012e205c05b82411fce11e20acc92b06be19740ac411f80f21a0408f40e1925600bc1af8215041a0d5415a8c0b007e02840ab83470a7a1974401800104d21dbc0708097016e0f9c3684157925600bc0a1815682b31dbc4014157844a0a04169835f02c608520aac00f0039054604e892a823f005c268409d80020272079cda50202391202bc0190626015a006c00d10050366197817c801b0364281836104c6003400280f281b3003c131800d014200740f7892b02a206d401e850302860d841708347023e134406c85ef020603e208fc50305c20d1c1618cb3015617fc530811f145503ce05580b701e6028400080bc81e70d1c1f380a10286140c0a883610cba))) (q (q (ReplayFast.packedGroup 6 0xe1c01b4007800e08c202dcf1302023c5202cc0ff1bf900de125803f006d015e03f8011099a0a2464d81ab02fe060c38282fe80ab36dc6e381311c11006e00d813680a7006c04d404780360712022c01b0fbd010e00d869e800f0524003403f8412001a01ec1ff000d00ee6f18dd31be2375c6d389e11b8100ce78c8ec71ec63e3472689e11e5d008e0118f98805f0814003402b83e6001a014cdc51bca38240c3824e804f03cc72340259ba208f46f0401f981e143c286401d80b2001a00dc311000d004e0928c931109002633e8bd4800f0174415800909ea00a405c80c30496056c0088005008600ac3068013003a0bfc093801b03c2007c0038f6d077e08c416b84c714e1001e0048043005202e4125815b000a04cc012800702023dac1188de8804b0e342238465077e2fba00fc01d0026010c00484f50052092c002801f058a04cc003838d088e3ddc7bc86791ecd007e0098009018600441258029003a0bfc00d81e11e3a010c093802b0c2613d40ad84351ed23abc179807904ee061c67281771ce638cc0648deb040e08040bd401d8026002427a80290496056c007818d003e052c00e820103ea3c740128f691ce63abc78182f3038e095c08a8294804b092c162803b000d007e009824b02b601547ba401d831a04ac009800909ea00a4125814b040207d478e801d1eda3aac77f8f65033a016c08b401d802600ac31586130086002427a80290186092c0ad819b13560efc114850108ca14e40b18f670a16113400e80e70459004e015862b00860024014824b02b60014007805304ae016c00983a7077e140423285390a16288a009c02f031a003c002815b049600a4021805300b6095c00484f500260b24181801f040e07d40a282f3057e2b24736838f1cf5007e00484f50496056c177801f08ca070a009c02f031a003c002815b049600a4021805300b6095c015860f0c26002427a80c31f0200cc0a287c702520094009802705de029407a8447088605c411640339cfe003c0a58ebd040e0bd47ab838f04b100be00780050022092c014804300a6016c087800909ea030c17f812700e6006c0f082f308d90026004802980ca20aa011cf9f09e63bb200ac00d144203da004c009007a017c01f805d0012092c0ad8005001e011400a844f04ae008c11d82c9024a1d0401980aa80473b0417a82f71f0a03ec7954015801e0014008815b0496002402e803f00be011400a8ec1053a003c002815b0496017401f8029000e002402f8045004606340a58257040e3a0c7ad839504b1008e294802315e62c5c57f85111f3d008e08286f515d6008c57e4029800a13f40088293001e00140ad824b00ba00fc12b80470592002402f804500ae001c0a5820100520efc0178e7f05b63c3202bc009001e00440ad824b007e095c24480470592017c22781090e82018c08d4045828a04a413d82ef0f9a0e340c680ab1f26011412b82c900ad011e0238bc680af3e7c741851501a50116022805680bf00fc02e800904960014007805f05f6095c27e8065805618440eb405f807a014a02dc2fb04ad014e176868b00a5015e1768aed062629fa029c2ed00b62bca01fc0090496001401f87cd0077056c1258f7500aa00ac308852d000a0e340958ead1eee12d40c4814b0402019c0fa8f0103ae39c478e819d007603ac55780530da60e6422d83c5012212847b54055831a010c7e6806904f637a408c8f6a807f3dd4125800702b60b144158043005618447b581d7077e00a628086608013010c00480290a52092c67e805100ba049c0448017015500a600480290a061982014c011049600a40048077002a2d8c0f0815b001e064c25280e301ba082c17780871a1100a60148009849600140728483005618441ad824b000a02b40728011007e01540c9815b0022001400782cd05ce0024254810f1ef10156053818305ce2d8a01fc0050496039403b8127071a01541c3803e80ab01dc1c3824b02b608c405280711f0a04e4099403f801e022407888ad00e23d9c17683131239005602a8014806f3e0c7c281011bdd0056010801505de01bc100815b041207d401b805f070e015c02180a4806f0bbc1048007000a081c00780371f26029c7b58f551f2e178c12882fb007a00fc176805b86262a0201bc0a7058a00dc7d040579f0a3e0c1628f7e80ab056c4d540519f3a37fc0808f9e8043039405c8021144200a6415852b1a41008607280dd02b626ac177401b82b626ac00a802900a2015400d8387014a007c0c6818f00dd006e0ad89ab004a008400a801b031e11fc0c6806f05de001403d401b805201540288503004a030c113801b008200144db80570a7100a60ad89ab005200940108015005600140ff805900b6082410282ef00f6020413183610986036c035818f08fe02b45468227059a12a40328a1a810300ac104805b00b2056c4d58387003e13e4456807902263e4a02bc05700a2183c0ad808108e601ec01080c500d2076404182cd0f3208040c680890951020e028815b00ba26ac00a8387014a007c0c6806e8103056c3e6807b888a02e40618029004200544d5807b08fa063402e812100de0e2c260801f014a04bc131407b88ca13f203cc4f90592277a000c575000101de648800080d3048c000405d966e000202dc3310001016619d800080af195c00040558c8a) (ReplayFast.packedGroup 5 0x27f416b89a480170adc3408c790016040c00bc2c9008900560018031056e001c009800d000a092c0ad8015184e304408183030089005600180070026003400280310a76005412b814f171500560018031000a092c0098be3056e003400e8681187a0a840224007800a001a009c67d001a001412580310026056c2c340138006095c16488850f1e165c3e88006801b0014125800b0226001a005c00304ad001e00e874c8007092c02e8003017601fc03e800d000e0e2c320821880070034510832706b6000c05c80210b1605e4005852b1a19002e05580b9001a0d6c24a837f064e0124510801d00ba006401e802b005e001401f852508fa01440098805003e002c0198409004d004e002847d007e014400e8a21002d000e00e8199000e00541b081b902d600341ad84950c3e0c9c0558a21003a017400c803d005e00140ad803f0026008c690841f0902042c3d783c3086a13d40bb802d028e018c0d7802504de033c03080030d52145c0c385e11c92079474d40258e6637f40128e49096a368a012c27d035e374411e80cb081e079435881c106e60ddc49240239442003c00e80f1000e0d840b5800d06b6125430f832700ba006401e802b005e00140ad803f00820d54107817720fa015c1c68027006e1b8c16683c3005a00940118dfa804b016c0da8110804709f401d80250e66102401a893306e62462009c007002a0d840dc800d06b6187c510801d00ba006401f827d007a00ac01787af029a05dc01180131a42010483e852b089a04d4013800b0066011c02a802500521ccc26a85e300723742023c10100c900ce34d803a80173a0400581310095004e00683270156288400e805d003200f4015802f000a00fc227841f071a120427a8135002600cc17683750cfa2bca019c0ff0a2a00ca009c00d064e0e9c008815b1442011c6038c1700263052023c00d06b6121c19383a701560044510801d00ba0064017800502b6001c02c805f025a011c63c8a2d00a62c5a023c067008e1502033c293144a2f5414c81ae808f1a2c0d6804715a5017e6228c751902004e07f801280b301d42064023801e00c200ac01d0325001e02e80070a5a20aa003c24b00be085c0038535144213fc15280ab064e075c7d98c3b004603fc00e88ac800f017c10b8a21002a13fc29c83270a5602e4003801d054a22b407f805900cb325c741405f870e017c1258065093e13fc00a803701ca14d4055832703ae3ecc61d8069000e04d403340699f123e342798ee680cf02443b586c91f0e3acc5578e7680cb288402f806d05d9017e02f8a2100ca0e1c00e8019078201c2032c38700c714d400a807080bf)) (q (ReplayFast.packedGroup 2 0x2c4ba4003800630ca002c011000a001c0044005800e00140088bd08017040c08982b7002d001e001815b00ba00c41258005007e00bc015803d001a004c003800b160e2b9408182c9003639b47318db503a63992005c003000e004c01f800d03fa0014125815b00620adc00a800b04ae2f2416480530086) (ReplayFast.packedGroup 1 0x125800f000e000c000804f000a01345e840058006013c003868b0011000e0088005000e002c3408002801701740028681003a00c40038c71161e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26211 : (runProg 6 (evenMask 217) (s26211,get4 s26211 0) p26211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h35 h64 h74 h79 h80 h84 h96 h99 h108 h109 h116 h127
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26211 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4230,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5246 u96 96) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1922 u109 109),(R Z5707 u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6868 u35 35) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4486,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5387,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2079,(R Z5865 u127 127),Z2079,Z2079⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R (R Z7153 u35 35) u74 74) u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z454,Z4782,Z454,Z454⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨(R u126 Z2388 126),(R (R Z6208 u35 35) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3530,(R (R Z7524 u35 35) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R Z4939 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R Z5599 u96 96),Z1578,Z1578⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6592,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3756,(R Z7772 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4320 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z5304,Z1054,Z1054⟩,⟨Z1963,(R (R Z5767 u109 109) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2964 121),(R Z6955 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,Z4578,Z298,Z298⟩,⟨(R Z1205 u20 20),Z5415,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,⟨Z3333,Z7226,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u79 79),Z4810,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1407,(R (R Z5513 u96 96) u109 109),Z1407,Z1407⟩,⟨Z2425,Z6292,Z2425,Z2425⟩,⟨Z3575,Z7597,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R Z4985 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5618 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2800 126),Z6708,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3808,(R (R (R Z7829 u35 35) u99 99) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5324,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5801 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7015,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4647 u109 109) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),(R Z5433 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6040,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3388,(R (R (R Z7274 u35 35) u99 99) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z569 u16 16),(R Z4834 u96 96),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R (R Z6424 u35 35) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R (R (R Z7669 u35 35) u99 99) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u84 Z901 84),(R Z5046 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,(R Z5635 u96 96),Z1760,Z1760⟩,⟨Z2836,Z6758,Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4450 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1125,(R Z5348 u96 96),Z1125,Z1125⟩,⟨Z2055,(R Z5842 u127 127),Z2055,Z2055⟩,⟨(R u126 Z3198 126),(R Z7084 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4720 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5463 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2255,(R Z6128 u74 74),Z2255,Z2255⟩,⟨Z3449,(R Z7358 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z631,(R Z4875 u127 127),Z631,Z631⟩,⟨(R u126 Z1536 126),Z5578,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2635 u52 52),(R (R Z6508 u35 35) u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R Z7723 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z969,(R Z5222 u96 96),Z969,Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5652 u96 96) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u64 Z2887 64),(R (R Z6832 u35 35) u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5266,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1928,(R Z5730 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z6880 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,(R Z4510 u127 127),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5396 u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5870 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7163 u74 74) u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z461,Z4787,Z461,Z461⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u126 Z2394 126),Z6232,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R (R Z7539 u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5603 u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6632 u35 35) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,(R Z7783 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4368 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z5308,Z1067,Z1067⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4594,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1212,Z5420,Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),Z5990,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z7244 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z545 u79 79),Z4816,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1422 84),(R Z5517 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6362,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3593,(R (R Z7613 u35 35) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4990 u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R Z5622 u96 96),Z1715,Z1715⟩,⟨(R u126 Z2809 126),(R Z6727 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4427 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5330,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5816 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R (R Z7019 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z5437 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u99 99),Z6060,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3422,(R (R Z7313 u35 35) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z589 80),Z4839,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5557,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,(R Z7682 u108 108),Z3668,Z3668⟩⟩,⟨⟨Z907,(R Z5053 u127 127),Z907,Z907⟩,⟨Z1764,(R Z5640 u96 96),Z1764,Z1764⟩,⟨Z2849,Z6770,Z2849,Z2849⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4457 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1129,Z5353,Z1129,Z1129⟩,⟨Z2061,(R Z5851 u127 127),Z2061,Z2061⟩,⟨(R u126 Z3206 126),(R Z7108 u74 74),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4729 u127 127),Z387,Z387⟩,⟨(R Z1337 u74 74),(R Z5472 u127 127),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2259,(R (R (R Z6144 u35 35) u74 74) u99 99),Z2259,Z2259⟩,⟨Z3458,Z7367,Z3458,Z3458⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4888 u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1547 u96 96),(R Z5583 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u116 Z2694 116),Z6524,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3722,(R Z7737 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5231,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1885,Z5669,Z1885,Z1885⟩,⟨(R u116 Z2910 116),(R (R Z6841 u35 35) u99 99),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4275,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5282,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z5740,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6906,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,Z4543,Z289,Z289⟩,⟨Z1177,Z5401,Z1177,Z1177⟩,⟨(R u57 Z2099 57),Z5956,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨Z514,Z4797,Z514,Z514⟩,⟨Z1394,Z5504,Z1394,Z1394⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3551,Z7545,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z802 80),Z4969,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u64 Z1613 64),(R Z5608 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2745 u61 61),(R (R Z6644 u35 35) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3783,(R (R Z7798 u35 35) u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4372 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,Z5313,Z1074,Z1074⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R u57 Z3021 57),Z6992,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4619 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),Z5424,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6002 u35 35) u99 99),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3372,Z7256,Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z4826 u96 96),Z550,Z550⟩,⟨(R u84 Z1429 84),(R Z5524 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u64 Z2462 64),Z6380,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3608,Z7633,Z3608,Z3608⟩⟩,⟨⟨Z864,Z5010,Z864,Z864⟩,⟨Z1728,(R (R Z5626 u96 96) u109 109),Z1728,Z1728⟩,⟨(R u126 Z2816 126),(R Z6739 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4434 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5340 u96 96),Z1112,Z1112⟩,⟨Z2036,(R Z5829 u109 109),Z2036,Z2036⟩,⟨(R u64 Z3078 64),(R Z7043 u74 74),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4671 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5441 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R (R Z6076 u35 35) u99 99),Z2247,Z2247⟩,⟨Z3428,(R Z7328 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z606,(R Z4848 u127 127),Z606,Z606⟩,⟨Z1487,(R Z5562 u109 109),Z1487,Z1487⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6472,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R (R Z7698 u35 35) u99 99),Z3689,Z3689⟩⟩,⟨⟨(R Z938 u20 20),Z5201,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,(R Z5644 u96 96),Z1833,Z1833⟩,⟨Z2855,(R (R Z6799 u35 35) u99 99),Z2855,Z2855⟩,Z4002⟩⟩,⟨⟨⟨Z194,(R Z4462 u96 96),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5366,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z5856 u127 127),Z2070,Z2070⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R (R Z7130 u35 35) u74 74) u99 99),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4735,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,Z5477,Z1341,Z1341⟩,⟨Z2265,Z6172,Z2265,Z2265⟩,⟨Z3501,(R (R Z7494 u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4895,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1557,(R Z5589 u96 96),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6548,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3735,Z7747,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5236 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,Z5678,Z1895,Z1895⟩,⟨(R u116 Z2917 116),Z6850,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,(R Z5297 u127 127),Z1047,Z1047⟩,⟨Z1957,Z5748,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6923,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,Z4562,Z294,Z294⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z5968,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R Z7211 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z519,Z4802,Z519,Z519⟩,⟨Z1400,(R Z5508 u127 127),Z1400,Z1400⟩,⟨Z2415,(R (R Z6268 u35 35) u99 99),Z2415,Z2415⟩,⟨Z3568,(R Z7561 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),(R Z4979 u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨Z1659,(R Z5614 u96 96),Z1659,Z1659⟩,⟨Z2767,Z6672,Z2767,Z2767⟩,⟨Z3801,(R (R (R Z7819 u35 35) u99 99) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5319 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5785 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7003,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4643 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u35 35),(R Z6016 u108 108),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3382,Z7264,Z3382,Z3382⟩⟩,⟨⟨Z560,(R (R Z4830 u96 96) u109 109),Z560,Z560⟩,⟨Z1436,Z5538,Z1436,Z1436⟩,⟨(R (R Z2501 u108 108) u128 128),Z6408,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3612,Z7644,Z3612,Z3612⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5035 u109 109) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1753,(R (R (R Z5631 u96 96) u109 109) u127 127),Z1753,Z1753⟩,⟨Z2826,Z6753,Z2826,Z2826⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4443 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5344 u96 96) u109 109),Z1119,Z1119⟩,⟨Z2047,(R (R Z5834 u109 109) u127 127),Z2047,Z2047⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7049 u74 74) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1296,Z5451,Z1296,Z1296⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨Z3441,(R (R Z7346 u35 35) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z620,(R Z4867 u127 127),Z620,Z620⟩,⟨Z1498,(R Z5571 u127 127),Z1498,Z1498⟩,⟨(R u116 Z2602 116),Z6494,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3708,(R (R Z7713 u35 35) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z944 84),Z5208,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1844 u52 52),(R Z5648 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2875 u127 127),Z6818,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4467 u96 96) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z5861 u127 127),Z2074,Z2074⟩,⟨Z3231,(R Z7139 u74 74),Z3231,Z3231⟩⟩,⟨⟨(R Z436 u74 74),Z4749,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1358,(R Z5486 u109 109),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6192,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z7514,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z681 80),(R Z4902 u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1566,(R Z5595 u96 96),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6560,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3741,(R (R Z7753 u35 35) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5242 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1903,Z5691,Z1903,Z1903⟩,⟨(R u57 Z2941 57),(R (R Z6863 u35 35) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z5248,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1923 u109 109),Z5714,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2949 121),(R Z6870 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,Z4491,Z247,Z247⟩,⟨(R u71 Z1165 71),Z5388,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,Z5866,Z2081,Z2081⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R (R (R Z7154 u35 35) u74 74) u99 99) u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z456,Z4784,Z456,Z456⟩,⟨Z1386,(R Z5493 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z6212,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z7527 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R (R Z5600 u96 96) u109 109),Z1579,Z1579⟩,⟨(R u116 Z2713 116),Z6600,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3757,(R (R Z7777 u35 35) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,Z5305,Z1056,Z1056⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6964 u35 35) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4579,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1206,(R Z5416 u127 127),Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),Z5984,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z7227,Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),Z4811,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1410,(R Z5514 u96 96),Z1410,Z1410⟩,⟨Z2432,Z6352,Z2432,Z2432⟩,⟨Z3581,(R (R Z7598 u35 35) u99 99),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z825 1),(R Z4986 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5619 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2803 126),Z6714,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3809,(R (R Z7831 u35 35) u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4416,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5325,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5810 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3047 121),(R (R Z7016 u35 35) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z5434 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u108 108),Z6048,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3412,(R Z7279 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z571 u16 16),(R Z4835 u96 96),(R Z571 u16 16),(R Z571 u16 16)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6428,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3656,(R Z7674 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z902 84),Z5047,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z5636 u96 96),Z1761,Z1761⟩,⟨Z2837,Z6759,Z2837,Z2837⟩,Z3862⟩⟩,⟨⟨⟨Z163,(R Z4451 u96 96),Z163,Z163⟩,⟨Z1126,(R Z5349 u96 96),Z1126,Z1126⟩,⟨Z2056,Z5848,Z2056,Z2056⟩,⟨(R u126 Z3199 126),(R (R Z7091 u74 74) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4724,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5467,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2256,(R Z6132 u74 74),Z2256,Z2256⟩,⟨Z3451,Z7362,Z3451,Z3451⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4881 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u126 Z1544 126),(R Z5580 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6512,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3716,(R Z7727 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z997 84),Z5224,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨Z2888,Z6833,Z2888,Z2888⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4251 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),(R Z5267 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R (R Z5731 u109 109) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R (R (R Z6894 u35 35) u74 74) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,(R Z4523 u109 109),Z270,Z270⟩,⟨(R u71 Z1172 71),Z5397,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5871 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7167 u74 74) u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z462,Z4788,Z462,Z462⟩,⟨Z1391,(R Z5498 u127 127),Z1391,Z1391⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3546,Z7541,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),Z4964,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5605 u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6636 u35 35) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,(R Z7787 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4369 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5309 u127 127),Z1070,Z1070⟩,⟨Z1971,(R Z5778 u127 127),Z1971,Z1971⟩,⟨Z3018,(R Z6978 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),Z4607,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1215 84),Z5421,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2183 u108 108),Z5992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3353,Z7249,Z3353,Z3353⟩⟩,⟨⟨Z546,Z4822,Z546,Z546⟩,⟨Z1423,(R Z5518 u96 96),Z1423,Z1423⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6364,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3594,(R (R (R Z7614 u35 35) u99 99) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),Z4992,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5623 u96 96),Z1723,Z1723⟩,⟨(R u126 Z2812 126),(R Z6731 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4430 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5336,Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R Z5821 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),(R Z7023 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5438 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6062,Z2244,Z2244⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4842,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1475,(R Z5558 u127 127),Z1475,Z1475⟩,⟨Z2556,Z6452,Z2556,Z2556⟩,⟨Z3671,(R (R Z7690 u35 35) u99 99),Z3671,Z3671⟩⟩,⟨⟨Z915,(R Z5055 u127 127),Z915,Z915⟩,⟨Z1818,(R Z5641 u96 96),Z1818,Z1818⟩,⟨Z2850,(R (R Z6772 u35 35) u99 99),Z2850,Z2850⟩,Z3875⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4458 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1132 7),Z5354,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R Z5852 u127 127),Z2064,Z2064⟩,⟨(R u126 Z3207 126),(R (R Z7114 u74 74) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4730 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u74 74),Z5474,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2260,(R Z6148 u74 74),Z2260,Z2260⟩,⟨Z3489,(R (R Z7370 u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z652,Z4891,Z652,Z652⟩,⟨Z1553,(R Z5585 u127 127),Z1553,Z1553⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6532,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3725,(R (R Z7741 u35 35) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u84 Z1001 84),Z5233,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨(R u116 Z2911 116),(R Z6844 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4283 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R Z5284 u127 127),Z1041,Z1041⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R (R Z6910 u35 35) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,Z4548,Z290,Z290⟩,⟨Z1182,(R Z5402 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5960 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,Z7203,Z3320,Z3320⟩⟩,⟨⟨Z515,(R Z4798 u127 127),Z515,Z515⟩,⟨Z1395,(R Z5505 u127 127),Z1395,Z1395⟩,⟨Z2412,Z6256,Z2412,Z2412⟩,⟨Z3563,(R (R Z7547 u35 35) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),(R Z4971 u109 109),(R (R u80 (R Z805 u79 79) 80) u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨(R u64 Z1615 64),(R (R Z5609 u96 96) u109 109),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2757,(R (R Z6652 u35 35) u99 99),Z2757,Z2757⟩,⟨Z3784,(R (R (R Z7799 u35 35) u99 99) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z5314 u96 96),Z1075,Z1075⟩,⟨Z1976,(R Z5782 u127 127),Z1976,Z1976⟩,⟨(R u57 Z3022 57),(R Z6997 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4623 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u96 96),Z5425,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,(R (R Z6004 u35 35) u99 99),Z2189,Z2189⟩,⟨Z3373,(R (R Z7258 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z554,(R Z4827 u96 96),Z554,Z554⟩,⟨Z1430,(R Z5531 u127 127),Z1430,Z1430⟩,⟨(R u80 Z2484 80),(R Z6386 u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3609,(R (R Z7636 u35 35) u99 99),Z3609,Z3609⟩⟩,⟨⟨Z873,Z5019,Z873,Z873⟩,⟨Z1729,(R (R Z5627 u96 96) u109 109),Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R (R (R Z6741 u35 35) u74 74) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4435 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5341 u96 96),Z1114,Z1114⟩,⟨Z2041,(R (R Z5831 u109 109) u127 127),Z2041,Z2041⟩,⟨(R u64 Z3090 64),(R Z7044 u74 74),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4679,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z5442 u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6080,Z2248,Z2248⟩,⟨Z3430,Z7333,Z3430,Z3430⟩⟩,⟨⟨Z609,Z4857,Z609,Z609⟩,⟨Z1495,(R Z5563 u109 109),Z1495,Z1495⟩,⟨(R (R Z2585 u54 54) u58 58),Z6476,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7701 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z940 u20 20),Z5204,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,(R Z5645 u96 96),Z1836,Z1836⟩,⟨Z2858,Z6800,Z2858,Z2858⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4463 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5857,Z2071,Z2071⟩,⟨(R u64 Z3219 64),(R (R Z7133 u74 74) u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4737,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1346,Z5478,Z1346,Z1346⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3503,Z7504,Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4896,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,(R (R Z5590 u96 96) u109 109),Z1559,Z1559⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6552,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3737,(R (R Z7749 u35 35) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5238 u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1897,(R Z5679 u127 127),Z1897,Z1897⟩,⟨(R u116 Z2923 116),(R Z6852 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4311 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5300,Z1049,Z1049⟩,⟨Z1959,(R Z5752 u127 127),Z1959,Z1959⟩,⟨(R u121 Z2961 121),(R (R Z6925 u35 35) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,Z4563,Z295,Z295⟩,⟨Z1198,Z5410,Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z7212,Z3325,Z3325⟩⟩,⟨⟨Z522,Z4803,Z522,Z522⟩,⟨Z1401,(R Z5509 u96 96),Z1401,Z1401⟩,⟨Z2417,Z6272,Z2417,Z2417⟩,⟨Z3569,(R (R Z7581 u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4981 u96 96),Z811,Z811⟩,⟨(R u1 Z1666 1),(R Z5615 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2769,Z6680,Z2769,Z2769⟩,⟨Z3803,(R (R (R Z7823 u35 35) u99 99) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4396,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5320,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R Z7005 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4644 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5430 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2214 u35 35),Z6020,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3384,(R (R Z7265 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z561,(R Z4831 u96 96),Z561,Z561⟩,⟨(R u84 Z1440 84),Z5540,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),Z6410,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7656 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z887 u20 20),Z5040,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z5632 u96 96),Z1755,Z1755⟩,⟨Z2827,Z6754,Z2827,Z2827⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4445 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5345 u96 96),Z1121,Z1121⟩,⟨Z2052,(R (R Z5836 u109 109) u127 127),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7059 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4711,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1302,Z5454,Z1302,Z1302⟩,⟨Z2252,(R Z6108 u74 74),Z2252,Z2252⟩,⟨Z3443,(R Z7349 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z621,Z4869,Z621,Z621⟩,⟨Z1499,Z5575,Z1499,Z1499⟩,⟨Z2611,Z6496,Z2611,Z2611⟩,⟨Z3710,(R (R (R Z7714 u35 35) u99 99) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z945 84),(R Z5209 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,(R (R Z5649 u96 96) u127 127),Z1857,Z1857⟩,⟨(R Z2876 u127 127),(R (R Z6822 u35 35) u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4468 u96 96) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5380,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5862 u127 127),Z2076,Z2076⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7141 u74 74) u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z443,(R Z4750 u127 127),Z443,Z443⟩,⟨Z1364,(R (R Z5487 u109 109) u127 127),Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),Z6194,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R (R Z7515 u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z692 80),(R Z4903 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1569,(R Z5596 u96 96),Z1569,Z1569⟩,⟨(R u116 Z2709 116),(R (R Z6576 u35 35) u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3753,(R Z7755 u108 108),Z3753,Z3753⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5243 u96 96),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1909,Z5696,Z1909,Z1909⟩,⟨(R u57 Z2945 57),(R (R Z6864 u35 35) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4240,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5253,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6874 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5392 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2082,(R Z5867 u127 127),Z2082,Z2082⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R (R Z7155 u35 35) u74 74) u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z458,Z4785,Z458,Z458⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨(R u126 Z2391 126),(R Z6220 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,Z7531,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),(R Z4951 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5601 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2719,(R (R Z6602 u35 35) u99 99),Z2719,Z2719⟩,⟨Z3763,(R (R (R Z7778 u35 35) u99 99) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4332,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R Z5306 u127 127),Z1058,Z1058⟩,⟨Z1966,(R Z5773 u127 127),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6967 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4587 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R Z5417 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5986,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3341,(R Z7234 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z543,(R Z4812 u127 127),Z543,Z543⟩,⟨Z1413,(R Z5515 u96 96),Z1413,Z1413⟩,⟨(R (R Z2449 u79 79) u109 109),Z6356,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3589,(R Z7601 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R Z4988 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5620 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2806 126),(R (R Z6724 u35 35) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4420 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5326 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5813 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R (R Z7017 u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4651,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5435 u96 96) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6052,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3413,(R Z7283 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z577 80),(R Z4836 u96 96),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5551 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6432,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,Z7675,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z904 84),Z5048,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,(R (R Z5637 u96 96) u127 127),Z1762,Z1762⟩,⟨Z2838,(R Z6760 u108 108),Z2838,Z2838⟩,Z3863⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4455 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R Z5350 u96 96),Z1127,Z1127⟩,⟨Z2058,(R Z5849 u127 127),Z2058,Z2058⟩,⟨(R u126 Z3204 126),(R (R Z7103 u74 74) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4726 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1319,Z5470,Z1319,Z1319⟩,⟨Z2257,(R Z6136 u74 74),Z2257,Z2257⟩,⟨Z3454,Z7364,Z3454,Z3454⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4882 u109 109) u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u126 Z1545 126),Z5581,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2646 116),Z6516,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3718,Z7733,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z998 84),(R Z5227 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨(R u64 Z2898 64),(R Z6835 u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4263 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),Z5736,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6903,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,Z4531,Z271,Z271⟩,⟨(R u71 Z1174 71),Z5398,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5872 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7179,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z493,Z4789,Z493,Z493⟩,⟨Z1392,Z5500,Z1392,Z1392⟩,⟨Z2402,Z6244,Z2402,Z2402⟩,⟨Z3547,(R Z7542 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z797 80),(R Z4965 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5606 u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z6638 u35 35) u99 99) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3780,(R Z7791 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4370 u96 96),Z35,Z35⟩,⟨Z1072,(R Z5311 u127 127),Z1072,Z1072⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨(R u57 Z3019 57),(R (R Z6985 u35 35) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4610,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1221 84),Z5422,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5994,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3355,(R (R Z7250 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z548,Z4824,Z548,Z548⟩,⟨Z1424,(R Z5519 u96 96),Z1424,Z1424⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3595,(R Z7623 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R (R Z5624 u96 96) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2813 126),(R Z6737 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3830⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4431 u96 96),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5826 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u127 127),(R Z7031 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5439 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6064,Z2245,Z2245⟩,⟨Z3425,(R Z7316 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z599,Z4846,Z599,Z599⟩,⟨Z1476,(R Z5559 u109 109),Z1476,Z1476⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3675,(R Z7693 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z932,(R Z5056 u127 127),Z932,Z932⟩,⟨Z1829,(R (R Z5642 u96 96) u127 127),Z1829,Z1829⟩,⟨Z2852,Z6774,Z2852,Z2852⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4459 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z5853,Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R (R Z7124 u74 74) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4731 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u74 74),Z5475,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2261,(R Z6160 u74 74),Z2261,Z2261⟩,⟨Z3498,(R (R (R Z7379 u35 35) u99 99) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z657,Z4892,Z657,Z657⟩,⟨Z1554,(R Z5586 u127 127),Z1554,Z1554⟩,⟨(R u116 Z2697 116),Z6536,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3732,(R Z7744 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5234 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R Z5671 u127 127),Z1893,Z1893⟩,⟨Z2914,Z6848,Z2914,Z2914⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5287 u109 109),Z1044,Z1044⟩,⟨Z1952,(R Z5742 u127 127),Z1952,Z1952⟩,⟨(R u121 Z2958 121),(R Z6913 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4551 u127 127),Z292,Z292⟩,⟨Z1184,Z5403,Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z5962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z7204,Z3321,Z3321⟩⟩,⟨⟨Z517,Z4799,Z517,Z517⟩,⟨Z1397,Z5506,Z1397,Z1397⟩,⟨Z2413,Z6260,Z2413,Z2413⟩,⟨Z3564,(R (R (R Z7548 u35 35) u99 99) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),Z4977,(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨(R u64 Z1624 64),(R Z5610 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2761,Z6656,Z2761,Z2761⟩,⟨Z3786,(R (R Z7800 u35 35) u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4386,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5317,Z1076,Z1076⟩,⟨Z1977,Z5783,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7001,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4635 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨Z3375,(R Z7261 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z555,(R Z4828 u96 96),Z555,Z555⟩,⟨(R u84 Z1434 84),Z5532,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2489 80),Z6400,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3610,Z7637,Z3610,Z3610⟩⟩,⟨⟨Z882,(R Z5020 u127 127),Z882,Z882⟩,⟨Z1743,(R (R Z5629 u96 96) u109 109),Z1743,Z1743⟩,⟨Z2821,(R (R Z6744 u74 74) u108 108),Z2821,Z2821⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4439 u96 96) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5342 u96 96),Z1116,Z1116⟩,⟨Z2042,(R Z5832 u109 109),Z2042,Z2042⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R (R Z7046 u35 35) u74 74) u99 99),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4683,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5445,Z1288,Z1288⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨Z3437,Z7334,Z3437,Z3437⟩⟩,⟨⟨Z615,Z4861,Z615,Z615⟩,⟨Z1496,(R (R Z5565 u109 109) u127 127),Z1496,Z1496⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6484,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R (R Z7705 u35 35) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R Z942 u20 20),Z5206,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z5646 u96 96) u127 127),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R Z2872 u127 127),(R (R Z6811 u35 35) u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4464 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,(R Z5859 u127 127),Z2072,Z2072⟩,⟨(R u64 Z3220 64),(R Z7137 u74 74),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4738 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u61 61),Z6184,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3505,(R (R Z7505 u35 35) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4897 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1560,(R Z5591 u96 96),Z1560,Z1560⟩,⟨(R u116 Z2703 116),(R Z6554 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3738,(R (R (R Z7750 u35 35) u99 99) u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5239 u96 96) u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1898,(R Z5685 u109 109),Z1898,Z1898⟩,⟨(R Z2928 u128 128),Z6855,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z5302 u127 127),Z1051,Z1051⟩,⟨Z1961,Z5759,Z1961,Z1961⟩,⟨(R u121 Z2962 121),(R Z6928 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4567,Z296,Z296⟩,⟨(R Z1203 u20 20),(R Z5411 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u109 109),Z5976,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3326,(R (R Z7220 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z529,Z4804,Z529,Z529⟩,⟨Z1404,(R Z5511 u96 96),Z1404,Z1404⟩,⟨Z2418,Z6276,Z2418,Z2418⟩,⟨Z3570,(R (R Z7590 u35 35) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4983 u96 96) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5616 u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2770,Z6688,Z2770,Z2770⟩,⟨Z3805,(R (R Z7824 u35 35) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4405,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5787 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R (R Z7009 u35 35) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4645 u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5431 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z6028,Z2228,Z2228⟩,⟨Z3385,(R Z7268 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z562,(R Z4832 u96 96),Z562,Z562⟩,⟨(R Z1443 u96 96),(R Z5543 u109 109),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u57 Z2512 57),Z6412,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7661,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z891 84),(R Z5041 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z5633 u96 96),Z1756,Z1756⟩,⟨Z2830,Z6755,Z2830,Z2830⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4447 u96 96),Z141,Z141⟩,⟨Z1123,(R Z5346 u96 96),Z1123,Z1123⟩,⟨Z2053,(R (R Z5837 u109 109) u127 127),Z2053,Z2053⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7064 u74 74) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4716,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5456 u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2253,(R Z6120 u74 74),Z2253,Z2253⟩,⟨Z3445,Z7353,Z3445,Z3445⟩⟩,⟨⟨Z623,Z4873,Z623,Z623⟩,⟨(R u126 Z1533 126),(R Z5576 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,⟨Z3712,(R (R Z7715 u35 35) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u84 Z948 84),Z5218,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1860 116),(R Z5650 u96 96),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2877 u127 127),(R Z6825 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4474,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5381 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2077,Z5863,Z2077,Z2077⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R (R Z7145 u35 35) u74 74) u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z452,Z4772,Z452,Z452⟩,⟨Z1367,Z5488,Z1367,Z1367⟩,⟨(R Z2321 u61 61),Z6196,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,(R Z7518 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z693 80),Z4932,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1574,(R (R Z5597 u96 96) u127 127),Z1574,Z1574⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6580,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3754,(R Z7763 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5244 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u109 109),Z5700,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),(R (R (R Z6865 u35 35) u99 99) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4243,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5260 u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1925,(R Z5724 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6878 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,Z4502,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5395 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5868 u127 127),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7159 u74 74) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z459,(R Z4786 u96 96),Z459,Z459⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6224,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R (R Z7532 u35 35) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R Z4953 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5602 u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2735,(R (R Z6604 u35 35) u99 99),Z2735,Z2735⟩,⟨Z3775,(R (R Z7779 u35 35) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5307,Z1060,Z1060⟩,⟨Z1968,Z5776,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6975 u35 35) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4590 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1209 84),(R Z5418 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5988,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R (R Z7241 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z544 u79 79),(R Z4813 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1415 u20 20),(R Z5516 u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6360,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3591,(R (R Z7605 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R Z4989 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5621 u96 96),Z1712,Z1712⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4422 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R Z5327 u96 96),Z1104,Z1104⟩,⟨(R u71 Z2013 71),(R Z5815 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R (R (R Z7018 u35 35) u99 99) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5436 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6056,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3415,(R Z7287 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4837 u96 96) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5556,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6440,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7678 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z905 84),(R Z5050 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R Z5638 u96 96),Z1763,Z1763⟩,⟨Z2839,Z6763,Z2839,Z2839⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4456 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1128,(R (R Z5351 u96 96) u127 127),Z1128,Z1128⟩,⟨Z2059,Z5850,Z2059,Z2059⟩,⟨(R u126 Z3205 126),(R Z7107 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4727 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1336,Z5471,Z1336,Z1336⟩,⟨Z2258,(R (R (R Z6142 u35 35) u74 74) u99 99),Z2258,Z2258⟩,⟨Z3456,(R Z7366 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z650 u109 109),Z4887,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1546 126),Z5582,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2665 u99 99),(R Z6520 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,(R (R Z7734 u35 35) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z999 84),Z5230,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u116 Z2905 116),Z6838,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4271,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z5280,Z1028,Z1028⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5737 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6905,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z272,Z4539,Z272,Z272⟩,⟨(R u71 Z1175 71),Z5400,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,(R Z7184 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z503,Z4796,Z503,Z503⟩,⟨Z1393,(R Z5502 u127 127),Z1393,Z1393⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3550,Z7543,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z799 80),(R Z4966 u96 96),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1611,(R (R Z5607 u96 96) u127 127),Z1611,Z1611⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z6640 u35 35) u99 99) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3782,(R Z7793 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4371 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R Z5312 u127 127),Z1073,Z1073⟩,⟨Z1974,Z5780,Z1974,Z1974⟩,⟨(R u57 Z3020 57),(R Z6988 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,(R Z5423 u109 109),Z1224,Z1224⟩,⟨(R Z2187 u74 74),Z5996,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3357,(R Z7253 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z549,(R Z4825 u127 127),Z549,Z549⟩,⟨(R u84 Z1428 84),(R (R Z5520 u96 96) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,(R (R Z6376 u35 35) u99 99),Z2459,Z2459⟩,⟨Z3596,(R Z7627 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z5001 u127 127),Z859,Z859⟩,⟨Z1726,(R (R Z5625 u96 96) u109 109),Z1726,Z1726⟩,⟨(R u126 Z2815 126),(R Z6738 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩⟩,⟨⟨⟨Z88,(R Z4432 u96 96),Z88,Z88⟩,⟨Z1110,(R Z5339 u127 127),Z1110,Z1110⟩,⟨Z2030,(R Z5828 u109 109),Z2030,Z2030⟩,⟨Z3071,(R Z7033 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4668,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5440 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨Z3427,Z7323,Z3427,Z3427⟩⟩,⟨⟨Z603,Z4847,Z603,Z603⟩,⟨Z1481,(R Z5561 u109 109),Z1481,Z1481⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6468 u35 35) u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3677,Z7697,Z3677,Z3677⟩⟩,⟨⟨Z935,Z5193,Z935,Z935⟩,⟨Z1831,(R Z5643 u96 96),Z1831,Z1831⟩,⟨Z2854,(R Z6775 u108 108),Z2854,Z2854⟩,(R Z3922 u96 96)⟩⟩,⟨⟨⟨Z189,(R Z4460 u96 96),Z189,Z189⟩,⟨(R u7 Z1137 7),(R Z5362 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2068,Z5854,Z2068,Z2068⟩,⟨(R u126 Z3209 126),(R Z7128 u74 74),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4732 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u74 74),Z5476,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2262,(R Z6168 u74 74),Z2262,Z2262⟩,⟨Z3500,(R Z7392 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4893 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1556,(R Z5588 u96 96),Z1556,Z1556⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6544 u35 35) u99 99),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3733,Z7745,Z3733,Z3733⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5235 u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1894,Z5677,Z1894,Z1894⟩,⟨(R u116 Z2916 116),(R (R Z6849 u35 35) u99 99),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5291 u109 109) u127 127),Z1046,Z1046⟩,⟨Z1954,(R Z5746 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6920,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R Z4558 u109 109),Z293,Z293⟩,⟨Z1196,(R Z5407 u127 127),Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z5964,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R (R Z7208 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z518,(R Z4800 u96 96),Z518,Z518⟩,⟨Z1398,(R Z5507 u127 127),Z1398,Z1398⟩,⟨Z2414,Z6264,Z2414,Z2414⟩,⟨Z3566,(R Z7553 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R Z4978 u127 127),(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5611 u96 96),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2766,Z6664,Z2766,Z2766⟩,⟨Z3789,(R (R Z7802 u35 35) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4390 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5318,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5784,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R (R Z7002 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4639 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5427,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u35 35),Z6012,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨Z556,(R Z4829 u96 96),Z556,Z556⟩,⟨(R u84 Z1435 84),(R Z5534 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u80 Z2495 80),Z6404,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3611,(R Z7639 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z884,(R Z5028 u127 127),Z884,Z884⟩,⟨Z1749,(R (R Z5630 u96 96) u109 109),Z1749,Z1749⟩,⟨Z2825,(R Z6747 u74 74),Z2825,Z2825⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4440 u96 96) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R Z5343 u96 96),Z1118,Z1118⟩,⟨Z2043,(R Z5833 u109 109),Z2043,Z2043⟩,⟨(R u116 Z3106 116),(R Z7047 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4691 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1290,Z5447,Z1290,Z1290⟩,⟨Z2250,(R Z6088 u108 108),Z2250,Z2250⟩,⟨Z3439,Z7337,Z3439,Z3439⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨Z1497,Z5570,Z1497,Z1497⟩,⟨(R u116 Z2598 116),Z6492,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3707,(R Z7708 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z943,(R Z5207 u127 127),Z943,Z943⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5647 u96 96),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R Z2873 u127 127),Z6812,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4466 u96 96) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5372 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2073,Z5860,Z2073,Z2073⟩,⟨(R u64 Z3221 64),(R (R (R Z7138 u35 35) u74 74) u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4741,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5480 u127 127),Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u61 61),Z6188,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z7508 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z680 80),Z4899,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1563,(R Z5592 u96 96),Z1563,Z1563⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6556 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3739,(R (R Z7751 u35 35) u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5240 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1900,(R (R Z5686 u109 109) u127 127),Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R (R Z6856 u35 35) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4318 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z5303,Z1053,Z1053⟩,⟨Z1962,(R Z5760 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2963 121),(R (R Z6952 u35 35) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,Z4575,Z297,Z297⟩,⟨(R Z1204 u20 20),(R Z5414 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3327,(R Z7223 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z535,Z4807,Z535,Z535⟩,⟨Z1406,(R Z5512 u96 96),Z1406,Z1406⟩,⟨Z2423,Z6284,Z2423,Z2423⟩,⟨Z3572,(R Z7593 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4984 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R (R Z5617 u96 96) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2771,(R Z6692 u108 108),Z2771,Z2771⟩,⟨Z3806,(R (R (R Z7827 u35 35) u99 99) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4407,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5323,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5788 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7010,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4646 u109 109) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R Z5432 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6036,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3386,(R (R Z7273 u35 35) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z566,(R Z4833 u96 96),Z566,Z566⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨(R u57 Z2515 57),Z6416,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,Z7666,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z892 84),Z5045,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,(R Z5634 u96 96),Z1759,Z1759⟩,⟨Z2833,(R (R Z6757 u35 35) u99 99),Z2833,Z2833⟩,Z3860⟩⟩,⟨⟨⟨Z156,(R Z4448 u96 96),Z156,Z156⟩,⟨Z1124,(R Z5347 u96 96),Z1124,Z1124⟩,⟨Z2054,Z5841,Z2054,Z2054⟩,⟨(R u126 Z3197 126),(R Z7083 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4719 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5458,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2254,(R Z6124 u74 74),Z2254,Z2254⟩,⟨Z3447,(R (R Z7355 u35 35) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z625,Z4874,Z625,Z625⟩,⟨(R u126 Z1535 126),Z5577,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6504,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3713,(R Z7719 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z952 84),(R Z5221 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1863 116),(R (R Z5651 u96 96) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2878,Z6830,Z2878,Z2878⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5384,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z5864,Z2078,Z2078⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7148 u74 74) u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z453,Z4774,Z453,Z453⟩,⟨Z1370,Z5491,Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z6200,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z7523,Z3527,Z3527⟩⟩,⟨⟨(R Z703 u74 74),Z4937,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1577,(R Z5598 u96 96),Z1577,Z1577⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6584,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3755,(R (R Z7769 u35 35) u99 99),Z3755,Z3755⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5245 u96 96),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1921 u109 109),(R Z5706 u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z2947 57),(R (R Z6866 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26211 ok26211)
