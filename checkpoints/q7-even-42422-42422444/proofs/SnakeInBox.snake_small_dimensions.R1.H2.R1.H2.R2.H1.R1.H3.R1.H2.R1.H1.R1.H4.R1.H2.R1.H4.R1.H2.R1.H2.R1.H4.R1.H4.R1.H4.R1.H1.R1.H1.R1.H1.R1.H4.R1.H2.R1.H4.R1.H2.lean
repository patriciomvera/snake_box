import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856968712216) (lf 57349) (lf 57349)) (node (lf 96768634421388) (lf 131956697071716) (lf 96768634421388) (lf 96768634421388)) (node (lf 1843413) (lf 855785095410728998) (lf 1843413) (lf 1843413)) (lf 3449251)) (node (node (lf 94568470126724) (lf 1144026466008154188) (lf 94568470126724) (lf 94568470126724)) (node (lf 104466155454618) (lf 9371900864724097204300) (lf 104466155454618) (lf 104466155454618)) (lf 15772475619) (lf 3211583)) (node (node (lf 13745439023113) (lf 1035945568885194792) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736546106338197510) (lf 9150621013826612281444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61030076604459) (lf 3457387)) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 62127843434573) (lf 999900282278887444) (lf 62127843434573) (lf 62127843434573)) (lf 1859763) (lf 17046683659))) (node (node (node (lf 1089541) (lf 8265105198911463276568) (lf 1089541) (lf 1089541)) (node (lf 16107577516) (lf 1026922981836488758) (lf 16107577516) (lf 16107577516)) (node (lf 122610245066955) (lf 8560289142783976652842) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 1543675923) (lf 1409064) (lf 1543675923) (lf 1543675923)) (node (lf 175926021586976) (lf 9150666036628746534988) (lf 175926021586976) (lf 175926021586976)) (lf 1044961022799544484) (lf 3195211)) (node (node (lf 10805780617) (lf 1053968763756265512) (lf 10805780617) (lf 10805780617)) (node (lf 1613961) (lf 6493974564656153624584) (lf 1613961) (lf 1613961)) (lf 62129856929839) (lf 3408249)) (node (node (lf 94569074278532) (lf 15302344804) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 828753601236353050) (lf 6107603027) (lf 6107603027)) (lf 16712130775) (lf 1026937269984591883))) (node (node (node (lf 11074117765) (lf 11544002600) (lf 11074117765) (lf 11074117765)) (node (lf 11437260579116744491030) (lf 8412724203990356328502) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451407) (lf 909834889216999492) (lf 69825364451407) (lf 69825364451407)) (lf 3326231)) (node (node (lf 1243006692703223812) (lf 16643981352) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8338874188302428700867) (lf 9371999948313946046548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941383) (lf 3490133)) (node (node (lf 14698373275) (lf 15436447846) (lf 14698373275) (lf 14698373275)) (node (lf 128657491853515) (lf 8560081958509419560968) (lf 128657491853515) (lf 128657491853515)) (lf 131957436268774) (lf 10200743947)) (node (node (lf 15436529831) (lf 117661971955796) (lf 15436529831) (lf 15436529831)) (node (lf 1744981) (lf 828753601639006240) (lf 1744981) (lf 1744981)) (lf 16712016057) (lf 1144039658134208523))) (node (node (node (lf 9740061028098951421958) (lf 14228357204) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 9076653869361651925142) (lf 981902378993926230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1071978769453793374) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 47832446984211) (lf 139650460008488) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907840311491) (lf 9371981935014948159574) (lf 125907840311491) (lf 125907840311491)) (lf 66527500754985) (lf 3473761)) (node (node (lf 1564827) (lf 1080980470345105492) (lf 1564827) (lf 1564827)) (node (lf 114362968260804) (lf 828755799320117260) (lf 114362968260804) (lf 114362968260804)) (lf 16175194289) (lf 12214255627)) (node (node (lf 10994736874783047434250) (lf 139652339056726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104419007622332438) (lf 828753601907441700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1148553160883421374) (lf 10200875032)))) (node (node (node (node (lf 548869) (lf 128653061865496) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 16711852185) (lf 936849888703545382) (lf 16711852185) (lf 16711852185)) (lf 3383707)) (node (node (lf 9961593105863934033926) (lf 1008923974744932438) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228309039) (lf 8855401037858544992332) (lf 4228309039) (lf 4228309039)) (lf 15772442787) (lf 3547567)) (node (node (lf 1261025489527685128) (lf 1026940568519524392) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 127008023044291) (lf 9150639029324633423974) (lf 127008023044291) (lf 127008023044291)) (lf 1630361895557480490) (lf 3342703)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 62127843418129) (lf 828753600967917590) (lf 62127843418129) (lf 62127843418129)) (lf 8523817079) (lf 1008906378532012043))) (node (node (node (lf 4630585349) (lf 8855401009271242670104) (lf 4630585349) (lf 4630585349)) (node (lf 3691405347) (lf 8043699250522946633782) (lf 3691405347) (lf 3691405347)) (node (lf 122060489244874) (lf 936849889374634032) (lf 122060489244874) (lf 122060489244874)) (lf 3260687)) (node (node (lf 10134659219) (lf 136350985551912) (lf 10134659219) (lf 10134659219)) (node (lf 5570601027) (lf 8486466160781729382484) (lf 5570601027) (lf 5570601027)) (lf 61029942616135) (lf 3391821)) (node (node (lf 1269787) (lf 1080992560946429992) (lf 1269787) (lf 1269787)) (node (lf 1908873) (lf 6493992579054663139336) (lf 1908873) (lf 1908873)) (lf 69826572574799) (lf 3506553)) (node (node (lf 125355869642884) (lf 16644522104) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151123) (lf 8560054946807259938842) (lf 5839151123) (lf 5839151123)) (lf 17114783927) (lf 1026938369496236043))) (node (node (node (lf 13221798021) (lf 117658213859368) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503480342) (lf 8855464076158700388406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195735) (lf 1071964475802632260) (lf 123710025195735) (lf 123710025195735)) (lf 3195163)) (node (node (lf 86321931657349) (lf 963870381587218472) (lf 86321931657349) (lf 86321931657349)) (node (lf 55531042021443) (lf 8486484176279750525014) (lf 55531042021443) (lf 55531042021443)) (lf 9076870068535266394310) (lf 3424599)) (node (node (lf 86322065875085) (lf 17047060606) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921925) (lf 909828288926007304) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 116558702215179)) (node (node (lf 57727112241189) (lf 126458065109076) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531270608053633044) (lf 7305703374689027883040) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983) (lf 10470227992))) (node (node (node (lf 221195) (lf 15302099044) (lf 221195) (lf 221195)) (node (lf 136901614297241) (lf 1080983769819512922) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843361) (lf 8781650087062056714310) (lf 1843361) (lf 1843361)) (lf 3457321)) (node (node (lf 10268893331) (lf 1053954470104891432) (lf 10268893331) (lf 10268893331)) (node (lf 13758931077) (lf 9150593986731289870426) (lf 13758931077) (lf 13758931077)) (lf 66528037642281) (lf 3391845)) (node (node (lf 1827007) (lf 1080981569856733270) (lf 1827007) (lf 1827007)) (node (lf 114362968211596) (lf 909828289194442764) (lf 114362968211596) (lf 114362968211596)) (lf 16174948529) (lf 14227767307)) (node (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430036119) (lf 7305703376888051138596) (lf 14430036119) (lf 14430036119)) (lf 2040049) (lf 981868287690604568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769596450029592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867253227672) (lf 8560145025396877279270) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3260681)) (node (node (lf 5435957261) (lf 1026943870812586080) (lf 5435957261) (lf 5435957261)) (node (lf 140200551866551) (lf 8486529206778466173004) (lf 140200551866551) (lf 140200551866551)) (lf 57731139018789) (lf 3342661)) (node (node (lf 10268893333) (lf 1026943867054456872) (lf 10268893333) (lf 10268893333)) (node (lf 15637995717) (lf 9372063010803357253738) (lf 15637995717) (lf 15637995717)) (lf 129207851638955) (lf 3457393)) (node (node (lf 15235113123) (lf 131953610063926) (lf 15235113123) (lf 15235113123)) (node (lf 12396716473473078771728) (lf 855785094336987158) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800679) (lf 112162668904459))) (node (node (node (lf 2483200005) (lf 8634058094784834912280) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 8560145030894435418160) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 8265123246295321624660) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3211601)) (node (node (lf 10537361555) (lf 12215222326) (lf 10537361555) (lf 10537361555)) (node (lf 99739700883462732043010058) (lf 6494001586253917896712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438291503) (lf 3416479)) (node (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916739) (lf 936849887898239002) (lf 14295916739) (lf 14295916739)) (lf 9372063017957162926262) (lf 1053962166686400523))) (node (node (node (lf 319495) (lf 136349911810088) (lf 319495) (lf 319495)) (node (lf 101717107859607) (lf 9150666024534118629430) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587355) (lf 1071965575314260038) (lf 17114587355) (lf 17114587355)) (lf 3326235)) (node (node (lf 7822122132367603810436) (lf 1035927976698888232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11953868503918561476612) (lf 8412724221582542372950) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9076870068535266164902) (lf 3440987)) (node (node (lf 87971467575436) (lf 1053942379906416694) (lf 87971467575436) (lf 87971467575436)) (node (lf 1495239061920104516) (lf 1071957875511640072) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129454063665) (lf 100059182333963)) (node (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295802005) (lf 891813892027105312) (lf 14295802005) (lf 14295802005)) (lf 1720444884026638398) (lf 981870490875019288))) (node (node (node (lf 1206973497100812292) (lf 16644276344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136351858475160) (lf 1144039662160953444) (lf 136351858475160) (lf 136351858475160)) (lf 7181475939) (lf 3326251)) (node (node (lf 118209782161559) (lf 981901273039798312) (lf 118209782161559) (lf 118209782161559)) (node (lf 125908377247941) (lf 9371981937213971415130) (lf 125908377247941) (lf 125908377247941)) (lf 136904835916005) (lf 3359079)) (node (node (lf 6509830161) (lf 1080983768879988826) (lf 6509830161) (lf 6509830161)) (node (lf 7449747535) (lf 828744804740546580) (lf 7449747535) (lf 7449747535)) (lf 974899) (lf 15301640203)) (node (node (lf 128655344099490) (lf 125359358771296) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101255893) (lf 936849888569327652) (lf 15101255893) (lf 15101255893)) (lf 3162371) (lf 1116976278524985368)))) (node (node (node (node (lf 1335443) (lf 8855355973274968883224) (lf 1335443) (lf 1335443)) (node (lf 7583703087) (lf 139654620758136) (lf 7583703087) (lf 7583703087)) (node (lf 1558297154224275482) (lf 8781695105466144456742) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195149)) (node (node (lf 3288604689) (lf 1144037461124431968) (lf 3288604689) (lf 3288604689)) (node (lf 516145) (lf 8855473095452583051340) (lf 516145) (lf 516145)) (lf 1603338648727093284) (lf 3260743)) (node (node (lf 88520954912905) (lf 1035953265466703912) (lf 88520954912905) (lf 88520954912905)) (node (lf 1908935) (lf 828744803935240200) (lf 1908935) (lf 1908935)) (lf 129207784521898) (lf 3424627)) (node (node (lf 10773348921001831055364) (lf 14228602964) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079633) (lf 999900282413105174) (lf 16175079633) (lf 16175079633)) (lf 7986798647) (lf 131953878499339))) (node (node (node (lf 10000343173) (lf 9371954879332323426328) (lf 10000343173) (lf 10000343173)) (node (lf 837769598262853778) (lf 9371909859828724056118) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825498701915) (lf 936853188446388286) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 14161240211) (lf 15301640232) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 3375445)) (node (node (lf 120407060603027) (lf 14362706006) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314784459) (lf 8781397851398063046664) (lf 129207314784459) (lf 129207314784459)) (lf 140203907735787) (lf 3441023)) (node (node (lf 127005875298467) (lf 128656551526476) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 8560226083593100328986) (lf 14430134419) (lf 14430134419)) (lf 25233924214) (lf 1080987063388209163))) (node (node (node (lf 79790579942186610048679940) (lf 136350985846904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617327796375) (lf 1144026468021420108) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818512) (lf 999913478834339920) (lf 193520556818512) (lf 193520556818512)) (lf 3277089)) (node (node (lf 954848893111279748) (lf 117660227125288) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 13758931139) (lf 8486529212276024311894) (lf 13758931139) (lf 13758931139)) (lf 66527500755045) (lf 3318163)) (node (node (lf 1319063) (lf 136351925502072) (lf 1319063) (lf 1319063)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792259289136) (lf 1409035)) (node (node (lf 10920940892388331929636) (lf 126458199326806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 52232641372183) (lf 1044936279357980704) (lf 52232641372183) (lf 52232641372183)) (lf 17114718431) (lf 1053928084913078296))) (node (node (node (lf 95118293049477) (lf 125356809093220) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015911276699) (lf 8486457149184428113996) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 3359031)) (node (node (lf 14429905047) (lf 1144030862041055272) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172895966150788) (lf 9150621011627589025888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175145189) (lf 3342697)) (node (node (lf 123156108116120) (lf 1080992564973011050) (lf 123156108116120) (lf 123156108116120)) (node (lf 6375989319) (lf 828755799856988180) (lf 6375989319) (lf 6375989319)) (lf 2023651) (lf 16107044871)) (node (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843415) (lf 828755801064947750) (lf 1843415) (lf 1843415)) (lf 3260675) (lf 12483493912))))) (node (node (node (node (node (lf 90117) (lf 123155503644696) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 15101239449) (lf 882806693175001126) (lf 15101239449) (lf 15101239449)) (lf 3482023)) (node (node (lf 112160656171140) (lf 963886878959517780) (lf 112160656171140) (lf 112160656171140)) (node (lf 104466155389082) (lf 8265105227498765598796) (lf 104466155389082) (lf 104466155389082)) (lf 15504007363) (lf 3277119)) (node (node (lf 18143619768329) (lf 1117010363385823272) (lf 18143619768329) (lf 18143619768329)) (node (lf 14430036163) (lf 9371981942711529554020) (lf 14430036163) (lf 14430036163)) (lf 1630363545429098570) (lf 3506539)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192783) (lf 1044936278552674324) (lf 62128917192783) (lf 62128917192783)) (lf 1728691) (lf 918834384642424839))) (node (node (node (lf 872488965) (lf 8412679151501408124952) (lf 872488965) (lf 872488965)) (node (lf 1966257) (lf 1035930181091246134) (lf 1966257) (lf 1966257)) (node (lf 122610245066907) (lf 855785096081817648) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 1812111379) (lf 12483657768) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 9372026965513663807564) (lf 1597507) (lf 1597507)) (lf 125909249589412) (lf 3244363)) (node (node (lf 12416458905) (lf 1080990361923141672) (lf 12416458905) (lf 12416458905)) (node (lf 15637979273) (lf 828750301493461000) (lf 15637979273) (lf 15637979273)) (lf 69826572574823) (lf 3424633)) (node (node (lf 125355869642914) (lf 15436562534) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933443) (lf 828755800259641370) (lf 5704933443) (lf 5704933443)) (lf 16712130743) (lf 1080980466318344203))) (node (node (node (lf 13221601413) (lf 1277992) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 936856486981271620) (lf 69825364418639) (lf 69825364418639)) (lf 3490073)) (node (node (lf 10182981044251920580612) (lf 17046683688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 3539285)) (node (node (lf 120409073868947) (lf 15704883306) (lf 120409073868947) (lf 120409073868947)) (node (lf 1053962173263995074) (lf 855785093397463048) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 139654084813034) (lf 10469310471)) (node (node (lf 126456052375714) (lf 119860995244116) (lf 126456052375714) (lf 126456052375714)) (node (lf 46734814781461) (lf 8560036935707285307424) (lf 46734814781461) (lf 46734814781461)) (lf 2039993) (lf 1080992560946429963))) (node (node (node (lf 10268778629) (lf 14362574934) (lf 10268778629) (lf 10268778629)) (node (lf 9076626847213796245654) (lf 1008923976758198358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321377) (lf 1071984267011932264) (lf 15101321377) (lf 15101321377)) (lf 3227943)) (node (node (lf 10256632912558071889926) (lf 954875276826345512) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182403) (lf 9372062999808240975958) (lf 125908377182403) (lf 125908377182403)) (lf 66528037642341) (lf 3490145)) (node (node (lf 1826971) (lf 1144030865128407124) (lf 1826971) (lf 1826971)) (node (lf 936861435992506508) (lf 7674638245168773726220) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507191877809) (lf 1523723)) (node (node (lf 102815948431523) (lf 123159932829786) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134423) (lf 8560036937906308562980) (lf 14430134423) (lf 14430134423)) (lf 2089209) (lf 918817891967893528)))) (node (node (node (node (lf 286731) (lf 131951596797976) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (node (lf 2040033) (lf 999900283486847014) (lf 2040033) (lf 2040033)) (lf 3178761)) (node (node (lf 1140957193) (lf 1144031963566293078) (lf 1140957193) (lf 1140957193)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 3178821)) (node (node (lf 1261025489527668744) (lf 1035947767908483112) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 126458200121538) (lf 9150666050922397696102) (lf 126458200121538) (lf 126458200121538)) (lf 13355938164155175485482) (lf 3375473)) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192721) (lf 828755799991205910) (lf 62128917192721) (lf 62128917192721)) (lf 8121147495) (lf 1053942375476805643))) (node (node (node (lf 1409392645) (lf 9150548914451132366872) (lf 1409392645) (lf 1409392645)) (node (lf 3691405331) (lf 8486421108292781178934) (lf 3691405331) (lf 3691405331)) (node (lf 122060489244826) (lf 999900284157935664) (lf 122060489244826) (lf 122060489244826)) (lf 3293455)) (node (node (lf 10403094675) (lf 12214255656) (lf 10403094675) (lf 10403094675)) (node (lf 6644342851) (lf 8634040113371674230868) (lf 6644342851) (lf 6644342851)) (lf 61029942616103) (lf 3457357)) (node (node (lf 155032951603210) (lf 1117021358502264872) (lf 155032951603210) (lf 155032951603210)) (node (lf 1044949476048404616) (lf 828752500516749320) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 69826572574767) (lf 3539321)) (node (node (lf 1368103) (lf 17047175294) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 828759098794573850) (lf 6107586579) (lf 6107586579)) (lf 16577781975) (lf 1080981565829988363))) (node (node (node (lf 7231862348606289805445) (lf 123155772080168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091763) (lf 9371972910223507357750) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321435) (lf 936857586492899398) (lf 15101321435) (lf 15101321435)) (lf 3244315)) (node (node (lf 117108525703317) (lf 981884780365135912) (lf 117108525703317) (lf 117108525703317)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394278) (lf 3490135)) (node (node (lf 88521223348365) (lf 102266796605494) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535388921869) (lf 936849886690279432) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913489) (lf 125354795368459)) (node (node (lf 26940786663433) (lf 128657088397396) (lf 26940786663433) (lf 26940786663433)) (node (lf 186922681532436) (lf 8560081971703559094304) (lf 186922681532436) (lf 186922681532436)) (lf 1720444884563640414) (lf 918820096091717656))) (node (node (node (lf 352267) (lf 15436316774) (lf 352267) (lf 352267)) (node (lf 12416630936) (lf 1144034164602814554) (lf 12416630936) (lf 12416630936)) (node (lf 15101206689) (lf 8560289160376162697290) (lf 15101206689) (lf 15101206689)) (lf 3195179)) (node (node (lf 100615582834835) (lf 1117004865827602472) (lf 100615582834835) (lf 100615582834835)) (node (lf 15369674949) (lf 8486529214475047567450) (lf 15369674949) (lf 15369674949)) (lf 13282160193960349040680) (lf 3424613)) (node (node (lf 999903581619568790) (lf 1144031964640034902) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436465227) (lf 936849886958714892) (lf 5436465227) (lf 5436465227)) (lf 1085498367650955440) (lf 14362001419)) (node (node (lf 102266125508770) (lf 131956025983066) (lf 102266125508770) (lf 102266125508770)) (node (lf 16577650839) (lf 8560081973902582349860) (lf 16577650839) (lf 16577650839)) (lf 2040033) (lf 1008889885857480728)))) (node (node (node (node (lf 1204357) (lf 1144016570135068696) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 8191246172719034187814) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 2214731785) (lf 1035951070067343456) (lf 2214731785) (lf 2214731785)) (node (lf 17114325179) (lf 8855464088253328293964) (lf 17114325179) (lf 17114325179)) (lf 1603338648727339076) (lf 3162439)) (node (node (lf 101715094462601) (lf 1035951066443415592) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277897) (lf 9372063014101892137072) (lf 13356277897) (lf 13356277897)) (lf 130857656139978) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206733) (lf 882806692101259286) (lf 15101206733) (lf 15101206733)) (lf 8523800663) (lf 116560715481099))) (node (node (node (lf 4630683653) (lf 8855419023669752184856) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 882809992917844030) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 12013723795) (lf 14362001448) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 12550643867) (lf 1523884) (lf 12550643867) (lf 12550643867)) (node (lf 99740291179273090748661770) (lf 828753600028393480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110620845065368920025317422) (lf 3359103)) (node (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 1044936278955327514) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 1080983764853276683))) (node (node (node (lf 581639) (lf 139648446742568) (lf 581639) (lf 581639)) (node (lf 135802102669479) (lf 9372062982216054931510) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144037465621479638) (lf 936859785516154954) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178785)) (node (node (lf 954848893111279762) (lf 1116992771199516712) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11953940561512599404548) (lf 8486511197877514797142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870067985174806694) (lf 3473755)) (node (node (lf 86321998758028) (lf 112162669690956) (lf 86321998758028) (lf 86321998758028)) (node (lf 1495239061920104460) (lf 8560145008904202862600) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1657386792662138960) (lf 112155286634503)) (node (node (lf 57727649128485) (lf 119861129461846) (lf 57727649128485) (lf 57727649128485)) (node (lf 117112082825364) (lf 909828290536620064) (lf 117112082825364) (lf 117112082825364)) (lf 17114783983) (lf 1008892088639291416))) (node (node (node (lf 9887797105876965343236) (lf 17046929534) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136351858475160) (lf 1144040761672581222) (lf 136351858475160) (lf 136351858475160)) (lf 6778806307) (lf 3178801)) (node (node (lf 12282159251) (lf 1008922871206674472) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 9372063002007264231514) (lf 117111747289221) (lf 117111747289221)) (lf 15638257893) (lf 3408231)) (node (node (lf 1297089471455625232) (lf 1026943871886327904) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302214727) (lf 828750302298767380) (lf 5302214727) (lf 5302214727)) (lf 811091) (lf 15435874315)) (node (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761493) (lf 999900283352629284) (lf 1761493) (lf 1761493)) (lf 3187075) (lf 1143997876691861528)))) (node (node (node (node (lf 1597587) (lf 9150503878454858579992) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 918836590779400246) (lf 7583703081) (lf 7583703081)) (node (lf 1558297154224209946) (lf 855785095679164458) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244301)) (node (node (lf 5436088337) (lf 1035953269090599012) (lf 5436088337) (lf 5436088337)) (node (lf 516129) (lf 9150621000632472748108) (lf 516129) (lf 516129)) (lf 128108474179749) (lf 3293511)) (node (node (lf 10805780629) (lf 1080989262411497512) (lf 10805780629) (lf 10805780629)) (node (lf 1630345) (lf 828747002958528520) (lf 1630345) (lf 1630345)) (lf 1957999) (lf 3506547)) (node (node (lf 1315106069256880132) (lf 14362820694) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131956429430988) (lf 1044936278686892054) (lf 131956429430988) (lf 131956429430988)) (lf 7986667575) (lf 981896874993221643))) (node (node (node (lf 11074084997) (lf 8486529178191163850776) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 999903583229689918) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 15435874344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3391829)) (node (node (lf 120409073885339) (lf 14631141466) (lf 120409073885339) (lf 120409073885339)) (node (lf 129207314768067) (lf 828755799051681800) (lf 129207314768067) (lf 129207314768067)) (lf 140203907735783) (lf 3473791)) (node (node (lf 12215181474) (lf 131955086458956) (lf 12215181474) (lf 12215181474)) (node (lf 14698569923) (lf 8781587012478017601562) (lf 14698569923) (lf 14698569923)) (lf 25233924200) (lf 1144037459110920203))) (node (node (node (lf 9739988966106397196292) (lf 12215091254) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015642742935) (lf 981901279482298452) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818464) (lf 1044949475108126800) (lf 193520556818464) (lf 193520556818464)) (lf 3326241)) (node (node (lf 1237015) (lf 119859250413608) (lf 1237015) (lf 1237015)) (node (lf 14295802051) (lf 8634103164865969160278) (lf 14295802051) (lf 14295802051)) (lf 57731273498665) (lf 3375457)) (node (node (lf 1564833) (lf 981896880496263244) (lf 1564833) (lf 1564833)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (lf 16175194345) (lf 100067101294603)) (node (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 1071957877122252832) (lf 65426780905495) (lf 65426780905495)) (lf 17114587327) (lf 1080949682677350424))) (node (node (node (lf 112710479093893) (lf 136351925371000) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911211163) (lf 8634031101774372962380) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 3408183)) (node (node (lf 963870386017198226) (lf 981902372551442472) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630279) (lf 9371981940512506298464) (lf 1630279) (lf 1630279)) (lf 16712016101) (lf 3359083)) (node (node (lf 1335331) (lf 1117021361992040554) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 828759098391920660) (lf 7449731143) (lf 7449731143)) (lf 2023635) (lf 16107044875)) (node (node (lf 96768634470564) (lf 139653010145376) (lf 96768634470564) (lf 96768634470564)) (node (lf 16711950551) (lf 828759099599880230) (lf 16711950551) (lf 16711950551)) (lf 3293443) (lf 112160387203096))))) (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (node (lf 2040021) (lf 891813892429758502) (lf 2040021) (lf 2040021)) (lf 3514795)) (node (node (lf 112161729912964) (lf 981901277469032532) (lf 112161729912964) (lf 112161729912964)) (node (lf 102816283967642) (lf 8412679180088710447180) (lf 102816283967642) (lf 102816283967642)) (lf 15504007331) (lf 3350935)) (node (node (lf 18143619751945) (lf 1144031961552699432) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503777987) (lf 9150666049822886068324) (lf 15503777987) (lf 15503777987)) (lf 1630363545429098538) (lf 3285391)) (node (node (lf 12013838499) (lf 117659958689846) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192781) (lf 828750302432985110) (lf 62128917192781) (lf 62128917192781)) (lf 135255098540210) (lf 918834384642424843))) (node (node (node (lf 1409359877) (lf 8486466127796380549144) (lf 1409359877) (lf 1409359877)) (node (lf 16107577516) (lf 1116994974384062518) (lf 16107577516) (lf 16107577516)) (node (lf 122610245001371) (lf 882806693846089776) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 1812127763) (lf 117659287601192) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 8043744303011894837332) (lf 4765294659) (lf 4765294659)) (lf 127558718357668) (lf 3342667)) (node (node (lf 12416393353) (lf 1117019159478976552) (lf 12416393353) (lf 12416393353)) (node (lf 1908945) (lf 8560009900915381501960) (lf 1908945) (lf 1908945)) (lf 62129856897103) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 15704997994) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933395) (lf 7674611231267590848538) (lf 5704933395) (lf 5704933395)) (lf 17114783975) (lf 1144030862041055239))) (node (node (node (lf 11074183301) (lf 112160655638568) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 9150593966940080570422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756520526) (lf 999906881764573252) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522841)) (node (node (lf 86321931657363) (lf 102266795638824) (lf 86321931657363) (lf 86321931657363)) (node (lf 46734412128323) (lf 8265123247394833252438) (lf 46734412128323) (lf 46734412128323)) (lf 131407143297191) (lf 3359063)) (node (node (lf 981886983818403986) (lf 16107536496) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 128657491845314) (lf 882806691161735176) (lf 128657491845314) (lf 128657491845314)) (lf 139654084813030) (lf 1277959)) (node (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (node (lf 186922681647172) (lf 828755800662294560) (lf 186922681647172) (lf 186922681647172)) (lf 16712016057) (lf 1144046255204073483))) (node (node (node (lf 10201669764) (lf 14631010394) (lf 10201669764) (lf 10201669764)) (node (lf 9076653869361651826838) (lf 1026938375267713110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843409) (lf 7453367415764194721854) (lf 1843409) (lf 1843409)) (lf 3309863)) (node (node (lf 10256777027746147745798) (lf 963882476215304232) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14295867589) (lf 8412724223781565628506) (lf 14295867589) (lf 14295867589)) (lf 62129454227497) (lf 3514795)) (node (node (lf 1564823) (lf 981902378054402134) (lf 1564823) (lf 1564823)) (node (lf 114362968260748) (lf 855785093665898508) (lf 114362968260748) (lf 114362968260748)) (lf 16175145169) (lf 13690830855)) (node (node (lf 129204227498147) (lf 125358956118106) (lf 129204227498147) (lf 129204227498147)) (node (lf 14967038151) (lf 8781397866791225835556) (lf 14967038151) (lf 14967038151)) (lf 2089201) (lf 954846689523728408)))) (node (node (node (node (lf 548883) (lf 136349643374616) (lf 548883) (lf 548883)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (node (lf 1843353) (lf 1044936279760633894) (lf 1843353) (lf 1843353)) (lf 3211529)) (node (node (lf 2214731789) (lf 1008926173768187994) (lf 2214731789) (lf 2214731789)) (node (lf 1432213954964668462) (lf 8634085144969901506636) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 57731139264581) (lf 3195205)) (node (node (lf 88520954929301) (lf 1117012562409111592) (lf 88520954929301) (lf 88520954929301)) (node (lf 14027382981) (lf 9372063008604333998182) (lf 14027382981) (lf 14027382981)) (lf 131407411962059) (lf 3408241)) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502292496) (lf 828759098526138390) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147479) (lf 1080963973643681803))) (node (node (node (lf 2483134469) (lf 9371909843336049639448) (lf 2483134469) (lf 2483134469)) (node (lf 1378131176212152338) (lf 8486457137089800208438) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 122060489179290) (lf 1044936280431722544) (lf 122060489179290) (lf 122060489179290)) (lf 3326223)) (node (node (lf 12013707411) (lf 1523752) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 8855401042256591503444) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3490125)) (node (node (lf 155037179535370) (lf 1117024657037197352) (lf 155037179535370) (lf 155037179535370)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (lf 69826438324327) (lf 3187075)) (node (node (lf 56628540153895) (lf 116561923440716) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 7674638252865355120666) (lf 14430150867) (lf 14430150867)) (lf 16577781943) (lf 1144031961552699403))) (node (node (node (lf 73735) (lf 125354795368488) (lf 73735) (lf 73735)) (node (lf 105015777091751) (lf 9371981917422762115126) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612375) (lf 999907981276201030) (lf 140202699612375) (lf 140202699612375)) (lf 3277083)) (node (node (lf 117108525670533) (lf 1008906378532012072) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505150469) (lf 9150566962934502342742) (lf 55530505150469) (lf 55530505150469)) (lf 8781695141208057757862) (lf 3359067)) (node (node (lf 720662262378037388) (lf 918834391085056054) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 42336231399437) (lf 999900281473581064) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913457) (lf 128653330300939)) (node (node (lf 57727649128487) (lf 131955623329876) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916693) (lf 855785095008075808) (lf 14295916693) (lf 14295916693)) (lf 1720444884563640382) (lf 954848893110747160))) (node (node (node (lf 614411) (lf 15704752234) (lf 614411) (lf 614411)) (node (lf 16644513974) (lf 1035953271103864932) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 8781695136252470034526) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 118207768879251) (lf 1144026463994478632) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295801989) (lf 8634103167064992415834) (lf 14295801989) (lf 14295801989)) (lf 13282196226605860028456) (lf 3457381)) (node (node (lf 1318945) (lf 1026940573351444570) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 1044936278015803404) (lf 5436465223) (lf 5436465223)) (lf 974947) (lf 14630469643)) (node (node (lf 128654404575394) (lf 136354072559706) (lf 128654404575394) (lf 128654404575394)) (node (lf 118211661586583) (lf 855785095276511268) (lf 118211661586583) (lf 118211661586583)) (lf 1974497) (lf 1026904284635398168)))) (node (node (node (node (lf 1335429) (lf 8412634115505134338072) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8560289140584953397286) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 3288473609) (lf 1080987066341130336) (lf 3288473609) (lf 3288473609)) (node (lf 17114325175) (lf 9150611993433217990732) (lf 17114325175) (lf 17114325175)) (lf 1603338648727339044) (lf 3211591)) (node (node (lf 10268893321) (lf 1117015860944044072) (lf 10268893321) (lf 10268893321)) (node (lf 1712327) (lf 828739306377019400) (lf 1712327) (lf 1712327)) (lf 130857656139946) (lf 3359091)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (node (lf 16174948557) (lf 891813891356016662) (lf 16174948557) (lf 16174948557)) (lf 8523800631) (lf 119859250413579))) (node (node (node (lf 4630814725) (lf 9371927857734559154200) (lf 4630814725) (lf 4630814725)) (node (lf 12550824099) (lf 8855401025763917086774) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 891817192172601406) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 14161207443) (lf 14630469672) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 8634103163766457532500) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3260753)) (node (node (lf 14698127515) (lf 13691617356) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221763) (lf 7010510420318724866056) (lf 120410282221763) (lf 120410282221763)) (lf 110621361578709332299202606) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 125358016593996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 7674755346455666966554) (lf 14698602707) (lf 14698602707)) (lf 206716307161192) (lf 1144034160575987723))) (node (node (node (lf 1122313) (lf 1409180) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 954875283671515212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 999910180299456586) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 954846693886673028) (lf 112162668904488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940565910645915652) (lf 8634085150467459645526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1908841) (lf 3490139)) (node (node (lf 87971467526284) (lf 119859251085402) (lf 87971467526284) (lf 87971467526284)) (node (lf 1495237412451287052) (lf 8781695088973470040072) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1657386792662138928) (lf 116553870016519)) (node (node (lf 57727112224777) (lf 123159664394326) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 936849888300892192) (lf 1761367) (lf 1761367)) (lf 17114783967) (lf 1026906487148806168))) (node (node (node (lf 9887797105876965343236) (lf 1026920781068402742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16644513944) (lf 1144050657277231224) (lf 16644513944) (lf 16644513944)) (lf 7181492323) (lf 3244337)) (node (node (lf 14429642899) (lf 1035944469373550632) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311429) (lf 8486529217773582450784) (lf 125907840311429) (lf 125907840311429)) (lf 16175145191) (lf 3424615)) (node (node (lf 10805813401) (lf 1144039661221429348) (lf 10805813401) (lf 10805813401)) (node (lf 6375989323) (lf 828752501322055700) (lf 6375989323) (lf 6375989323)) (lf 679987) (lf 15704342535)) (node (node (lf 97318390292621) (lf 128657893703776) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711868629) (lf 1044936279626416164) (lf 16711868629) (lf 16711868629)) (lf 3195139) (lf 11543969816)))) (node (node (node (node (lf 1597603) (lf 8855392002071987912728) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795094032) (lf 954865387798429750) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558295504352788506) (lf 1044936280029069354) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260685)) (node (node (lf 5436219409) (lf 1144039660147687524) (lf 5436219409) (lf 5436219409)) (node (lf 4228259873) (lf 9371981929517390020684) (lf 4228259873) (lf 4228259873)) (lf 127558718603460) (lf 3342663)) (node (node (lf 10268876937) (lf 1117018059967332392) (lf 10268876937) (lf 10268876937)) (node (lf 1712325) (lf 6051252706886319079432) (lf 1712325) (lf 1712325)) (lf 62129856929895) (lf 3252619)) (node (node (lf 125905692565667) (lf 14631256154) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 1071957876451164182) (lf 1728595) (lf 1728595)) (lf 17114800375) (lf 1053954470104891403))) (node (node (node (lf 13221568645) (lf 9371999915328597213208) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680279) (lf 8486484158687564480566) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909938767) (lf 1044939579503476798) (lf 52232909938767) (lf 52232909938767)) (lf 3227927)) (node (node (lf 1220629) (lf 15704342568) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 9371981933915436531796) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3424597)) (node (node (lf 12550627475) (lf 15033794656) (lf 12550627475) (lf 12550627475)) (node (lf 119860459299010) (lf 828759097586614280) (lf 119860459299010) (lf 119860459299010)) (lf 140203773485287) (lf 3506559)) (node (node (lf 15436406946) (lf 136353133035596) (lf 15436406946) (lf 15436406946)) (node (lf 14698569875) (lf 828752502127362080) (lf 14698569875) (lf 14698569875)) (lf 2040055) (lf 1053967664244621323))) (node (node (node (lf 9740061023700435124228) (lf 1523868) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7010591510958326464662) (lf 1080980471284629588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556703776) (lf 1071971072872398928) (lf 193520556703776) (lf 193520556703776)) (lf 3309861)) (node (node (lf 47830433718291) (lf 125356808634408) (lf 47830433718291) (lf 47830433718291)) (node (lf 15369543875) (lf 9371972927815693402198) (lf 15369543875) (lf 15369543875)) (lf 66528037642343) (lf 3408225)) (node (node (lf 1826977) (lf 1144026467081896012) (lf 1826977) (lf 1826977)) (node (lf 112713566560397) (lf 828750301761896460) (lf 112713566560397) (lf 112713566560397)) (lf 132507192074417) (lf 116559775957003)) (node (node (lf 1342097980609806346) (lf 131955757547606) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12618104422856248672326) (lf 8781695102167609573408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310388959) (lf 1116978479696379928))) (node (node (node (lf 112711552835717) (lf 1053954473460580428) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816351084699) (lf 8855392030659290234956) (lf 102816351084699) (lf 102816351084699)) (lf 15369789635) (lf 3424567)) (node (node (lf 1253401) (lf 1008923970718318632) (lf 1253401) (lf 1253401)) (node (lf 56630687883331) (lf 9372063005305799114848) (lf 56630687883331) (lf 56630687883331)) (lf 1117024664621465828) (lf 3391851)) (node (node (lf 2617548835) (lf 1117024660526923888) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 8560081965106489327636) (lf 7449862223) (lf 7449862223)) (lf 2023603) (lf 16643981319)) (node (node (lf 96768634470540) (lf 126459138850916) (lf 96768634470540) (lf 96768634470540)) (node (lf 2040023) (lf 7010555472807673069606) (lf 2040023) (lf 2040023)) (lf 3318163) (lf 116558433779736))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (node (lf 1745049) (lf 909828290939273254) (lf 1745049) (lf 1745049)) (lf 3547567)) (node (node (lf 385041) (lf 981902376980660310) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 8634040108973627719756) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3522881)) (node (node (lf 1261025489527685140) (lf 1008926169741606952) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15503909063) (lf 9372026978707803340900) (lf 15503909063) (lf 15503909063)) (lf 1630363545428901930) (lf 3309935)) (node (node (lf 15235063971) (lf 119858981978166) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395921) (lf 828752501456273430) (lf 53331750395921) (lf 53331750395921)) (lf 2023543) (lf 963870381587218443))) (node (node (node (lf 2483101701) (lf 8634040080386325397528) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 891813893100847152) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 3422773267) (lf 119858310889512) (lf 3422773267) (lf 3422773267)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 3375437)) (node (node (lf 6789122479188201341064) (lf 1144040757645852712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1712265) (lf 6125057697579801018376) (lf 1712265) (lf 1712265)) (lf 62129856897071) (lf 3473785)) (node (node (lf 125355399856260) (lf 16107651184) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 8191120065332397817882) (lf 6107619411) (lf 6107619411)) (lf 17114783959) (lf 1144030862041055243))) (node (node (node (lf 13221666949) (lf 116558702215208) (lf 13221666949) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577635406) (lf 1044942878038360132) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3162395)) (node (node (lf 117108525670547) (lf 954863182198259752) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505150531) (lf 8412697199984778100822) (lf 55530505150531) (lf 55530505150531)) (lf 135805189808295) (lf 3408215)) (node (node (lf 88521223397525) (lf 16644407416) (lf 88521223397525) (lf 88521223397525)) (node (lf 1679437) (lf 891813890416492552) (lf 1679437) (lf 1679437)) (lf 139654017663206) (lf 1277963)) (node (node (lf 22542605918217) (lf 125358553464916) (lf 22542605918217) (lf 22542605918217)) (node (lf 186922681647124) (lf 828759099197227040) (lf 186922681647124) (lf 186922681647124)) (lf 2089087) (lf 85772107841560))) (node (node (node (lf 106507) (lf 15033663584) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 1144031965579558998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 8560289158177139441734) (lf 15101206689) (lf 15101206689)) (lf 3326247)) (node (node (lf 10256777044238822162438) (lf 1035940071326973992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15369609413) (lf 8486511200076538052698) (lf 15369609413) (lf 15369609413)) (lf 66527500738601) (lf 3375461)) (node (node (lf 1826967) (lf 1035945573582946390) (lf 1826967) (lf 1826967)) (node (lf 112713499443340) (lf 882806691430170636) (lf 112713499443340) (lf 112713499443340)) (lf 16175145137) (lf 13690830859)) (node (node (lf 129205167038635) (lf 126458467762266) (lf 129205167038635) (lf 129205167038635)) (node (lf 14967038103) (lf 828759099465662500) (lf 14967038103) (lf 14967038103)) (lf 2089185) (lf 963853888912687128)))) (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (node (lf 2039961) (lf 1071957877524906022) (lf 2039961) (lf 2039961)) (lf 3227913)) (node (node (lf 3288473613) (lf 1144034162589548634) (lf 3288473613) (lf 3288473613)) (node (lf 12819325111) (lf 8855446073854818779212) (lf 12819325111) (lf 12819325111)) (lf 55531981545509) (lf 3227973)) (node (node (lf 84122774184073) (lf 1144034160575987752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630405) (lf 9150666053121420951658) (lf 1630405) (lf 1630405)) (lf 131407411765419) (lf 3441009)) (node (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 12396716465226540220432) (lf 8560081966206000955414) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147447) (lf 1144014369366392843))) (node (node (node (lf 4630618117) (lf 8265123213309972791320) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 9371900852629469298742) (lf 12550856883) (lf 12550856883)) (node (lf 120410617757850) (lf 1071957878195994672) (lf 120410617757850) (lf 120410617757850)) (lf 3178773)) (node (node (lf 14161191059) (lf 13690830888) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 3178833)) (node (node (lf 1270064574753816586) (lf 1144046255204073512) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 58829979623499) (lf 8781388844198808289288) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833839) (lf 3219847)) (node (node (lf 56628540137507) (lf 117661435084876) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698586323) (lf 855785094605422618) (lf 14698586323) (lf 14698586323)) (lf 16577650871) (lf 1026940568519524363))) (node (node (node (lf 188423) (lf 126454307012648) (lf 188423) (lf 188423)) (node (lf 105015777091735) (lf 9150639002936354357302) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070935) (lf 1044943977549987910) (lf 14967070935) (lf 14967070935)) (lf 3293467)) (node (node (lf 702645114753925252) (lf 1026920777309929512) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 55531042021381) (lf 9371927891819419615318) (lf 55531042021381) (lf 55531042021381)) (lf 9076843046387410583718) (lf 3391835)) (node (node (lf 87971467575444) (lf 954863188104085558) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535388872717) (lf 1044936277747367944) (lf 44535388872717) (lf 44535388872717)) (lf 62129856716849) (lf 131951865233419)) (node (node (lf 57727112241161) (lf 136353669906516) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 882806692772347936) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563509310) (lf 963856092365504536))) (node (node (node (lf 1155085) (lf 16107405424) (lf 1155085) (lf 1155085)) (node (lf 136351858475160) (lf 1080989267377651812) (lf 136351858475160) (lf 136351858475160)) (lf 6913040483) (lf 3309867)) (node (node (lf 12282175639) (lf 963886874261880872) (lf 12282175639) (lf 12282175639)) (node (lf 15369543813) (lf 9371972930014716657754) (lf 15369543813) (lf 15369543813)) (lf 132506789404901) (lf 3506533)) (node (node (lf 6509830169) (lf 1053962171115716698) (lf 6509830169) (lf 6509830169)) (node (lf 6376005711) (lf 8560199054298754662412) (lf 6376005711) (lf 6376005711)) (lf 974931) (lf 15033171975)) (node (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9076798001593970114710) (lf 882806693040783396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139654621692128) (lf 1035911484024356888)))) (node (node (node (node (lf 1597573) (lf 8486421091800106762264) (lf 1597573) (lf 1597573)) (node (lf 62125695688745) (lf 139654083887216) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 8781650069469870669862) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178765)) (node (node (lf 5435957257) (lf 1117015863360159840) (lf 5435957257) (lf 5435957257)) (node (lf 139650796044470) (lf 9371972922318135263308) (lf 139650796044470) (lf 139650796044470)) (lf 1603336999258325028) (lf 3227975)) (node (node (lf 12416393367) (lf 1144037459110920232) (lf 12416393367) (lf 12416393367)) (node (lf 14027382921) (lf 828743704423596040) (lf 14027382921) (lf 14027382921)) (lf 130857655943338) (lf 3391859)) (node (node (lf 55528088969251) (lf 13691732044) (lf 55528088969251) (lf 55528088969251)) (node (lf 132506252353741) (lf 936849887629803542) (lf 132506252353741) (lf 132506252353741)) (lf 7986798679) (lf 125356808634379))) (node (node (node (lf 9463472261) (lf 8486511163792654336024) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 9150548930943806783542) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 909831590682116158) (lf 53332690034767) (lf 53332690034767)) (lf 3293461)) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 9371972926716181774420) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3342673)) (node (node (lf 102814874558611) (lf 14228488276) (lf 102814874558611) (lf 102814874558611)) (node (lf 129206375243971) (lf 8560036922513145774088) (lf 129206375243971) (lf 129206375243971)) (lf 132507192090855) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134467) (lf 8560199061995336056858) (lf 14430134467) (lf 14430134467)) (lf 206716307161192) (lf 1053965465221333003))) (node (node (node (lf 22541666230281) (lf 131952939335792) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015642841239) (lf 981896881435787340) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 1044946176573243466) (lf 53332689952801) (lf 53332689952801)) (lf 3244321)) (node (node (lf 954848892909928580) (lf 116560715481128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953940565911115702276) (lf 9150593984532266614870) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129454243941) (lf 3277151)) (node (node (lf 1319067) (lf 131953878990960) (lf 1319067) (lf 1319067)) (node (lf 1495239061920055308) (lf 828744804203675660) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1657386792661942320) (lf 1409031)) (node (node (lf 57727649128457) (lf 125358687682646) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834326425623) (lf 999900283084193824) (lf 47834326425623) (lf 47834326425623)) (lf 17114783935) (lf 1035913686403563544))) (node (node (node (lf 1207006482650996746) (lf 119859250954330) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015911276715) (lf 8412670172889455689804) (lf 105015911276715) (lf 105015911276715)) (lf 6913024035) (lf 3309875)) (node (node (lf 118209782145171) (lf 1053958868151468072) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182341) (lf 9371972933313251541088) (lf 125908377182341) (lf 125908377182341)) (lf 16712016103) (lf 3457383)) (node (node (lf 123705863938201) (lf 1053968768185483366) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449731147) (lf 828753600833699860) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770) (lf 15704342539)) (node (node (lf 95119232770189) (lf 131956428636256) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150809) (lf 8781695104366632828964) (lf 14430150809) (lf 14430150809)) (lf 3227907) (lf 100065759117336)))) (node (node (node (node (lf 106663500726404) (lf 8043744270026546003992) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450156) (lf 963872587053187126) (lf 1450156) (lf 1450156)) (node (lf 12765570287405265141786) (lf 8560199070791429079082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293453)) (node (node (lf 1204243) (lf 1117019161895043174) (lf 1204243) (lf 1204243)) (node (lf 401441) (lf 9371999943915899535436) (lf 401441) (lf 401441)) (lf 127558718603428) (lf 3162443)) (node (node (lf 12416393365) (lf 1144039658134208552) (lf 12416393365) (lf 12416393365)) (node (lf 1908933) (lf 6125039683181291503624) (lf 1908933) (lf 1908933)) (lf 69826572574827) (lf 3375481)) (node (node (lf 125905692565637) (lf 15033909344) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 6272613645666841002010) (lf 5839167571) (lf 5839167571)) (lf 16712130791) (lf 1144026463994478603))) (node (node (node (lf 10000375941) (lf 9150666008041444212760) (lf 10000375941) (lf 10000375941)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1071961177267748926) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 46730922074131) (lf 16107044904) (lf 46730922074131) (lf 46730922074131)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 3473749)) (node (node (lf 14698111123) (lf 15302230116) (lf 14698111123) (lf 14698111123)) (node (lf 128656552321218) (lf 7010555456314998652936) (lf 128656552321218) (lf 128656552321218)) (lf 1144046262788374758) (lf 10200743943)) (node (node (lf 126456052375714) (lf 139651667968076) (lf 126456052375714) (lf 126456052375714)) (node (lf 8043744303020015894674) (lf 6494001599448057430048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040041) (lf 1080989262411497483))) (node (node (node (lf 9740061028098481635332) (lf 13691486284) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361651925158) (lf 1144030866067931220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321425) (lf 1044957171689521246) (lf 15101321425) (lf 15101321425)) (lf 3162407)) (node (node (lf 47832447000599) (lf 131953878499368) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747289283) (lf 9150621006130030886998) (lf 117111747289283) (lf 117111747289283)) (lf 62129454243881) (lf 3440993)) (node (node (lf 1269911) (lf 963886880033259604) (lf 1269911) (lf 1269911)) (node (lf 114912724033677) (lf 828753600296828940) (lf 114912724033677) (lf 114912724033677)) (lf 16175194321) (lf 128654404042763)) (node (node (lf 10994736874783047434250) (lf 136353804124246) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 6494001601647080685604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204310388927) (lf 1144000077460652056))) (node (node (node (lf 112711552966797) (lf 1080976071224852556) (lf 112711552966797) (lf 112711552966797)) (node (lf 104466155454634) (lf 9150539935839179931724) (lf 104466155454634) (lf 104466155454634)) (lf 15369789603) (lf 3522871)) (node (node (lf 18143619768341) (lf 1026938369496236072) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027664488512300269574) (lf 8855473108646722584676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1925227) (lf 3441003)) (node (node (lf 2885984291) (lf 12483739702) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 936849887495585812) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 16643981323)) (node (node (lf 95119165653132) (lf 128658162139236) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761433) (lf 8560081975002093977638) (lf 1761433) (lf 1761433)) (lf 3350935) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p29994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34e6497805a806f00dc0414d27876a10a2224c3b5089210a239ac091005e1cd2235c14b08d512ee2448d268577006c05680af061612ec260858485730aec15c858499bb01ac1058cdc99b333640da446b88d605e269bc6f50da2105a69ac3a1082d01660be805919b206ca699c36f0d3d34c6011834f1a5f016c68dcd0700e5345623d849c9a13104c0974cf1854a0bfa66dc47b0a31326667881728e6b0d3c0394731803a069a339c67303691cbe34f8cda8d5f1a7c357472d95360682392c63500211c76157830a8e37183c02e4719854a0c022bbc3dd0d9615da38acd1b00b90ad615a82b30b09046608c8ce88e271b8c22c4265820634ba12ec25d0afa09922f9c0530be51c2604b838c8c4b028c312470780ce3422382c045193101d6033807480bb013402e405f809a017a02dc04d00b501860268060825701a409541b380a206ca097c069025d0c06029830080e3019c038433380da0cca17fc05305fd04b6034812c836f01440db41b580a206d2073c04f01cd039602780e4866301b4198407380ce01ca03bc06700ed1c061c2835083c301ac0f046f58e4a1c62375c7250de91b2639286c88cfb1c9433e46e58e4a1baa354c7310d5117de38e85f68c671c74319469f8e5a34522f8c72d0be11a26396869e8d0f1a2434346458d121912371c6e50dc51b5637286d48d971b9436546c18dca1b02356c6e50d591bee38987008def1c4c37b46ab8e261aaa376c7130dd917e639a85f88df31cd437d46f18e6a1bc2342c6850e111b6634286f88d6f1a1435b46918d0a1a42116c6d904591b5e36c87068cbb1b6432e468d8e0a1b5a32cc7050cb117d639785f48cef1cbc34645778e3615da2fcc7150aed08b633b822c802317e400845f78bee00422fac5f5002117c62f880109a5f0294071c04f01c534b601b80649a5711f41604d2980d2028c0954d27890e007a341c03719c910f621f843d0d060a32692c3b5085d348e21d89648d4b1a143524d2180760192087c039021d347e1ca83608ccb185c323c72d0c8d17ee00885fb0cc918a605080ff01c502263148088821f043c0324d1d818218d63828634925f1a4c30546a18e2e1bca311c72f0d4106a602680890c461cb4305805d000e06a2494c923125214b44974075804601d268dc60f0cd9189e31380888d5f1abc1c746278c4e183c02e462d8c5a022268cc04d0206039268bc60f0d6534563118088835306a40da46838d06022238bc7310e2e15da02cc04d038e009c02c46758c1e19d2689c04d0052016a341c6290e0a1a0a347c71d0d1d34460d38d0f830607f234ec6850d39197e32f80889a1b01040fb8d0b8306068266ec08919ba04aa312c025009a024c02d86250181338e0c08ce29a130134045807100b6341e307861a9a0b0e9c21a84189a0710d457b4d0187420f120eec06b03b933fe0ec86690e4d19be35b86850c41187e33786d90c3d33f60fc821e99cf07e467345fb8db217ea334c7130cd1331e1d08cc68c0b18143604cfb993a116a67cc5890b6d33de39b86cf8e621b3a67ac45b193a16e2391c7250e4518ae315808899e71b2c372873c8d771cc435d47338b2610ec2e7466b89b2323a318c7350e663302312c6310e5e18320efc1df0112189433546638e3a198a678c6570c1f1c7430746198e5e1862677cc7f0dcd339e02080808d371cbc335465f8c461cb430b45ff806e02022fec69d011217fc31645f38cbe19942f985fd0c161a6c6734ced8c4e0222673cce700b933ae04483010c4e1a5e38e869699d300e4032463d8e3a18f2673c009060118e6396863899cb03f40324ce3849a06ea326c7050c99336666c865e99c31cb432f46498e5e192266fc18303e11a4e396869299bb1924312c72f0c49336e329817299b31cb43054cd78e5e18c266ac7370dfb1cc437e41a98cca02242fe862a8347068c00a81a899a700fc0404cd1830206ea667c18103791c4639d85550c07180c3884ccd990216d2665c017199300740d04c8586fe0d8233fc5891909181e303867e831b062c0c68584998f0f1c662c6c10b72181630287288c1318243994cc381e2098a660c5890b9d1826304871f0b7132fe2c485b8997b061c00f46df88b60e7c36f86bd078d06960c18041034932ee2ca85ce8cf31cd433c4cb988b21aec39886dc996f05b4065814e996b0e9c20c4cb387420f1a658c0df04891c6638c85768d7b1c9435e46438c0a190a657c6b90d9b1cd43664cad8d9a1cd438f46018c0219f41224cab8aee1b4439287188d8b1cd43624ca985020a0c11a81ec994f166c652c0df07bd328e1788360994316d464fc459193b1c8c39286de99371654145824295430e7c1e24a9b830a060c1424a99850a2a560c181ec95270adc19e4a91856e0d1253fca7f1522135c2718a9a95232a8426c8a9894ff2a5454984dd1521238e4718a7f09ce29da64cc0cf0032069a000c007000208140da8673843a197c3968672992f1a6431fc7050c7d061e0c281870b09325605783be821b043405480d099270ac41ac833c992306240f54c8f8b6e1254646c7210dd31cc43744c8b8b0615ec0af816104c13226197841c990f02bc05c814e990b16dc641c5cd19031c7c63fc7350e6531f62c685b898f715fc2bd8c798376133a63bc58f0b7131d61d883b3003d31ce21a8c71874e105a637c1ad03b1) (ReplayFast.packedGroup 6 0x35f2775c1a704013ba60b787c89dcb0c947724ee7831207c2772c31509993b8e504852d142d3b864378d7d10e53b7e2c4858f132939ee6a985089c7b136471e4e598b2239ea727c0971cb12f0e1538e4e977f2efc5e14e1b89c2386a6f8c0511be136ce2c98db2851b082c1464eab8b1a3aaa76ec02d00e5305e0828c168adf147c2b74d99874e3662698c0911a613b6e10581dc8c4b0414312470780461c1a74fc36b1d3d3b6626b8dae9daf0a2c65d4629809e18a203ac08b00e93b5676680849da70d0419f83af1da30ac41e94ecf86820cfc00e82bd1ae607ba766c01503d93b2e23a85089d9304ec2164ec782763b16215858305093b0e1c284588c0b181463e4ec182763a8a75fc22f04bd3af600c8013034d3aee0c081be9d730cf466d4eb79aa616e275ac581099d3ace2ac8dd70b7506d62878540800f001c0da4eb1889a036206bc04501ad3abe62b8c630a023072756c2cb1bb53aae1cf83e09d53165c2c68593161908860fc82209d4f16b423c84c89d4b126470e85549d470ebc2154ea1890a007a666c589199a172a74fc2a706920cc274ec18903d93a6e01a849105a53a6624383370a253a5e0f381fa9d2b1a5c17f4e3d8b1611bc71e85b68cc318242e541b38cc206ca749cdd90b693a4629b84cc9d1f06842514e8d87b203926b7c39f0d9716341ee86cb1add3a2e2d782669d1318cc3254e87893a3a162bf83d29d070bc4740c479093939fe39385ba9cfb05f40d94e7b8a4612c273cc523051637aa02cc1c700b139de6f38cf89ceb04ec7294e6588f2127a59bce65166d13462ad8544899b13442bc84cc9ce72e4c0818bce9ce318145504e6f8b12172a736c3390a25373603f83689a831b8c22d400f9b9a016a003c00f000e3502735c02900b639a61698e678cee183269dc60b0d260bfa33ac2a51a75087633a821c98d319dc1684c6781fe2c625b8cc67020604145b84c6796e6305e0808b84982b040c5eb4b81969a2e640808b809827319c60a8c130952305a633ce6718ce12ac6344e67895a12bc6364db19b621b6a389c5cb0e261cf2732c1c516812c8609d814e963f2c7c0e68b20977f073c0eb8bbe9cc707cc10f4e618396071c5f34e5f8512090a72ec479099d396e36286da9cb3184434c82ff0012016a2f9c50f0a2213220dac5f30369395e05b80ad029d39560f88e53845e0a02728c17d042206d238dc71b0d65393e1b5834906620b44351c68f0d452f0e5e581cb178539361ae8e4b85620cf2724c18d0375391e20a812e9c8b0afc2c24e438a1a390615f833e9c7f1bec3694e3d8e421ba42494e3b8b1616d271cc3ad1c6f16bc2c24e3388e2124a2b7c4391c6615cc2b78e358a0633542e54e33887236ec7144e318ae60f0c24b4e2f86720d9a70cc4791c3138b623283689c57147c6d0c4711b42140a714c439082d389e28e84750a05389603f81fc9c470b74177801e9c4308542aa4e1f832a125270ec6e50e1d386e0d68c0c99b3336402e4e1989e6127270bc0df1731385636083c49c270cbc63946d78a361732315c4e7191d14d629a86d70c55384623884949c1f13a42db4e0d865e105a658c59b1961382e19785089c130ebc21746078dda124a122c58f048918063008738848b09142dc86070e55381e360872918ed381621c84189a5f008c6974e038c0a0f1a700c6f50e7137fe2fe82fe9bfb06240de4dfb808602126fcc18f032216126fbc58503220a126facc73086a1b3c36e845a9be7075c6064df1841e33b26f7c03f1bdb07d40424deb8b2217326f4c1f3030607aa6f3c6310e3d37962388c8e9bc70e8420c4de189c612646efcc8d0b6d37761da8d729bb711c424b4dd98aaa375e30187269a731af437f45719a720bfa124ccf708310906120857104913756011834b00e5374e20a83308ce31a143384dd1808a03526e7c0a50255341e68380709b9b17d430646658cca01c26e5c049003d37262418dc78b5a16126e2c20302fe07826e1c37b09520c026e0c5051b7f0a1c6dec1db04fd36ee36a873d0da61bec28f85030ada172a6dcc22f04fd36de03f81549b6b36d46db88c109ca280a6dbc4e909c622e26daca15117e139c5004db39b5a10ec35c8db198fe172a6d7c46f092936b61cf83c69b571ba424a4da988761ccc22d8da78dc61cf26d2c4e70b6903661da842a81a7036400980d29b47147c2e64da189261b9437f4d9f8872116a6cec6bb0dd2124c2b983c49b370b2c1aa4d99887e107a6cbc39f1b2b1aec1e24d93875e0f4a6c8c4f90939363e03f8d8d8276054a6c5c5af07dd36262d782609aef35dc6be4d878876116a6c2c6fb0a11360e2198cc09b030bc42514d7f83ce0a126bec51f0a0d35ee23d85129af30ce42144d778df21a9a6bac6dd08b135ce09d842a9ae310e420d4d6f8e5216e26b6c7210b7135ae0b7845c9ad303341e94d6788fe11f400f4d65878e0f1405e82c302aa0da40b6837f08b9358e1d784289ac301b403585069abf079c28a4d5d88f6127a6adc1e704fd356635586d29aaf01b403383529aab01b40358d4c9aa71c8c37f4353870a0d4a6a8cd051a9f1b4439185b89a9b11c42844d4b874210726a4c5a70bc1351e00981a08d431a842594d458086020a6a1c045034d2d8e04b808b012a2d8a6a0c301125e017269fc029012a075c02e4d3d8902144a69dc0290602)) (q (ReplayFast.packedGroup 6 0x3b1c655ccab1dff3bfc1a282bf05623642655c5ed195621827d0c15702b60a0a7cfc3a1073e2b1a6d2c22f051e09fa655ceff0bca17a406c832d19560a3c433887310e221946d2885a995717942f4832d04fe089c117886d10ce3e7c238887110ca21cc2c483a119563ce27cfc9e5140628146d2898a9f3b0a147cdc16104fd3cae1ad856903f93bfe06c81411d893bde39086cf18e539562d584d284ef3bdc7c981e31e5601fc7cb8dcd068a0afc13b8325093909de77b8f2b1f26078c03f8f971b9a0dfc71681db065a0fcc1ca8405026605440b6815b0bde0a0472a82270afa178428d82771dfe141c37f87030e461b8c63b845d13113bfe50189df13da264c2838471074e166c77f4f99818e007a775c07f03c63e4c7cb8dcd0ad23baa7cbc2b107a2007c09b81529e573bdc7958f991f2e21b4196887110de3d8c75b886a9f33078c7c98c7508123b4400d83449f2f0bc41ca84f906d207dc2524f2b88023caa7cac43f082d3cae43683f31dee076c196886710d2353443287031e56218a768c01f019e3b427c9c01706893e4622d8c9d0b693e3e21d8ac69def0ebc21581351ded3e361798d689def0ebc77b842a8dcb1bfc3728e329f1702ac06741b585ca0f4c20380ce81b303640da850a9f1316cc2f74d758d9e35d26a4c2871a913e1e00d801701a93e162f58a109f070e847c0c07f1eff35942dd4f7d8a5a2baa7bace3b141906d60da80d91ee93dee1738dcc9ef3373410a837f1d653dde1d084391c521b4436786bd0dba116c1e3816d017a36da7bac07f068a006c00b81331e3d3dce37c870a9ee3165414585cc9e3f054c78f81509edf01fc792849d1edb0afc1a24f6985223da26b2c7210e521aec3718d649ed70e8479c86d10d9e1af436e8d64836b06d442e4f698b521782360c6c10ddd3d4e2d284d29e7b0afc158849c832306440c1849e8a1707c4122c01d068906d606c81db065a091479e8f53036a2184285886e9d6f162c75b8e269ecf16247b0cd4f1e71142e438886d10e635f42c486ff0e461af443283a10a1621ac23c8f609ecb1374780cf471e021ce27a7c4dd1c75142e2c8852d0a163d3c785c6fb050e3c2a7a7c3a108ea164428586ff0e061bd436a82271e9e352a7b1c2e71c313d862da83c509aa0b0c24e4f5f82be09827aec28b131d32be6398caf1b5906d643688710bce078c196886f10ca219c0da85a70b52218c42d8c731eb732b463b41b59522076c19681b50bc20a4442d8c770e421bf471385091eb621aa0dac1db065a146c0da8507068a11e437f82bd0e46161463b822f10b53d6e23685a509a6178414881ba9ea73cf412280d903b60cb47a9886d10de21cc6be851f0df61bf439d870d10e216242e6829910d23d6627185549ea7076c7a94f578dfe1c8c2dd4f558e4216ea7a9c32d10da3d4c437887110d211c427185090dfe1c8c2da8c770b0e216c14885e09a7334e41e34f53865a146c2e98507068a1bfc15e82bf0e461614117887118ee216a79ec24501b23cf27a8c2871e9f04a41404f3d8bd6178c1968f3d10d93d362788e809e971bf47a4c70d0aa53d1e2c885230b953cfe76c8555038a12ca55fcf3f157d3d162df849c9e7b219c79e88729e870a3c1304f418b3e132279fc52315713cf6432856f10dd2aee28f852d15752a9621c843b15493cee28f852d14113ce61d08e289e6f007c11b8f3587721612798c3a11e62352a799cc7f0e653cc665783c495a710fc5694f2f9b3a1c82796c4391ced3ba677488669e571b546394d858656103c032424581b20d1415882bf048a127425181f71e49091619680d915220d1415e82bf1b0a17a42f682449e5331fc76b4da5874231dc6568e28848b09140b6815b02b20a042be83ef10ce21946fa886284ef27a44fa8df513b50916122816b050e09dc1498da49e4f02743574da583b63c9c2c2858710d211c428486ff10e2210c3918da49e4f27a44fa88bd13fe2844509843909ce39da122c1e301b605941408e550bca089c439887110b60a2c1224d8581b20d146c281f505623c8e1ca83689b0b03641a282b1057e078c6c282011e461274792c56506d13c8e1a28f21802e069a6c2c0d9068a04a415882bf065a07dc2518d849e371b346a54d8583b621b4430886510d2352c2388d850da5036606c81351e3601fc0a98151085602bc78f801503e13c7e0ba80d49e3b117464e85ba9e3701fc78cc13b02a210ac2c18f1782b60a0278ac51d1579379e6f385b881b33bdc06c450b88ea14b42854f138306128a06cc0d910b93c4663f8efc9e1f0b9c2514f098a3e19fa770c04906d139ee17483688c131624304873281b310ac2c18281050e078c1de857f01b20cd40ed832d1e1239ec77085eb10da21cc4378d7d0a3e1bec39d85cd0b12164c4ef4ee1866a39ec143832d10da21cc4338ee110c61bec39d87329e1b35f428f86fb1e171cec2e64e7b865a178c148886d003e3c1c434887110b611c473d8c769e1310ac2c18281050e03642f685e50bd20a3c439886710e2218c42d8733190231da783c2f51e0b067c2514f03872a13e4173832a9e031c8c67c4eff8dea1bfa77ec5231bd53bee17a83689df3162429684751d6e142a77bc14110b93bd66a98e3a9de716246474ef18b7a1612777c7210b6935b66b686bb0dfa0f142b98508824f0c840934eed9aa6) (ReplayFast.packedGroup 6 0x384c5074ff3865e3fca814c27504ba16c2813cc7d13b940962748c7d1165408e140902182b6053a80fc4e909c2282280ec5ef09f2406e24e90198afe11fc23e83d3018e033400f4f7599f23dd280bc6cf128624d4644893aa02b40441405013a022007c09b8fdca02308d411b801e80b3083c02c4cc987a60334664500f870a0cbc6f5500d868a0d9a805c1331fc54026160801ea00f160c2bf8d8102c62a62664ccc919460d9c19281491e6533267b68d8119920d12802c23508fe1612801c32f0add37ae21a8d7518e51c4e2c987129b8311d42968dc11bd540062c48439193f327c2dc4fff8afe11fc23e8f9907a53ff60948c889e67127479984a49ff713547404ff9887e39ba6eccdd919f13fde29184dd0aa53fd60b48ca89fe70e9c21f8dbb082d3fc61758e189fdf10fc2e54fed825210727cac3a71f293fae1178fe982660a027f3c16d029d3f960948fe3845e0a441404fdf845e0a4413f4fd98b92155a7cbc2bf09393e4e7638fbf1d9d3e3e36886c9194d3d46158834284ef135424e425b8bda06d412d85e91421096e0da82771ea227d44f4834305620af406c825b1edf1794509425b8b1210e443683d30196096c4044277836a03644a1827710da03640da8fd912853cae6e6886c836b17a40da4f0b88723e3a775c28b0e6506d62f68f51068217940da8f5113da27e406c8a91065a286421c8eeb1f2609dc795887100fe38946e681ff0ac2159c7cb818119aa13345054eeb836a251a76ac4391dad32762d684850b092b5e21f843915ad06d67a881b50681096e0b78cf4848b327465f41b58bca3d4412280d91ea2096c7c981b500fe3dbc7cb83691dd63caa0dac0d91ea23e4c63a8345003606d212dc0d91ea2215476a8fdf072a24fc4a48fe118ea0cb412d858908e23e344a08f0b06ba3e5a785cf8d15220cb41b483d3018e052400f82bf1fc6146c2818f0b19513f8e7ee857d1eed3f7e11783951fba04dc7ef8c751fc301ec17983689fbf3e3400f82b106d205241e94fdd83da0a127edcc0903962d2a7eccf2b1faf0b946e64f6f85e23dba71cc22f1c713f5621f8ad09fa7160413f4fd189ce214a7e7c47909de12727b0c5ab0b093d4606c83af028210aa789c3af1dff012402283d29deb10e436887391ae238567a88cc081b338544e585e901b13b3611785a30b09377e78981ec9957327c67c462b9bbe38ca12dcecd09b23bd206cc5e504b603641a08eff1da9036670a89d1139e16244e384711ec224dc70a8cab01b201fc0ff88b1032a18aa7b0c25b068133567668cd51f7538562f28f608ddf38cc70a86ee9f9b0b2c7984ef79dee16d27bbc1bb09a53d862f485ed1ec13c4e23f8f129ec3096c7b0832d142627a45088f6713e93d862f485ed04b63d847bb8ed59daa0d127e5c2871b713ef649d893d1e7210e47b386d514161cf47ddc52d0b22172a7bbcf611dfe096c1a1801d00363eea7b5c2cb1b39243e273890e9ec33d8412d832d129224ec49e8f67128d241e27389069ec33f3412d832d1ec232ac7b589ed1eee27e27b5c58904b60cb465580d900fe07fc0ca8fcb1ed627c47de88b69f97279445a8fbd88e218aa7b0c32d1ec2280c4de8fcb13d93d867b089f113663f2c4f14f618b123f3c2388f6113620b2c7de84e711693f3e2c48f6113c93f2e1d08fca9f9b096c1968873140a27bc50c89fb07423f2c4df807f1186139c7bf4fcb85960f1435f86ed0d561bec75683551a9a065403781db03fd3f263668f389f8f089c1424fc583b635327e0c43b0b95096e2f2825a92f71bc438f466b88de162c33543c98b16263212dc25b079225ec42a8fbf827610ac2bf858315320a04251835d1f73056c0a84f338b022a6278fc4270b0925ee2f68f1f04b63ccc2f4897a9e673c7c12d832d1e66215409d8ddd1d8e17a421581db0b06353414086fb050e1cec4fc89df0e662862799c5e914053c7e12d8fb90bda252442a89311e3e24f46ee828b0e3e3ccc49c4fb9845e215409d828f05013c7e63b89308793096c1e48ec710a9391615e8e449dab007400b8fb89d9b11d4296850287930f2412d8fc11d9a3b54430813b1e3d0f2612d8fbf1daa076c1968943127e24d442a82cb1a9a04ec0a986ff085602f435e839d07913f0e09d84d30af610aa7e0c01903d93efe766833f003a3ee615f82b11d1d3eae27c849e9f470104041425b8bd2096c7d18fb89f4b08540fd425b8bca096a6b6c4d91c75096e12d8fa31f4a17b4433425b9f463e944368d6d1f463e947d58fa910e221cc2c485b90e3e31fc12d885b05163dc4399851b0a5a218c435847909de3eb212dc22f050a09fc21382870e661734431851b0a5a096c4354fab9f463e944368fa31f4a21c47d18fa510d221cc42f847105963eac7dec493191a33e212dc5ad07de096c27a84cc9adb17942f48d6c9f733e944304d6d9f4635b47dc4fbb89f2388c24e84a5057e067c00f4fb99f4a21b27dbc2b1067d3be623c84ef093d35b66b68fa31f4a078c0ed832d1f6621cc4388ef910d611e42778fb59c4612727d9c3bd028610aa718ce31078935b62f28d6c9f6310ec36f4d6d8bd235b27d7c2cb154135b61968fa31f4a076c430887110da21cc2c4885f10d20b2c6b64fad8b5613227aecf5d14253eae27388429f530adc19f4fa78b060a027d2c13b08560af419f4fa381b2))) (q (q (ReplayFast.packedGroup 6 0x341449d49659c2e376c49d8931127231dc21a89650e421ca405e86cf0dc6341474ecfc908b5376e4a1813b1fc6385c2388931127231dc1cf871f0bf2089c6ed4df784d2251a6edc13b05260a02646cc8d1c2125962dc87210d7636b41e383a112c934e68328dda888b022434684449993164c1d3843f0492173a4a8c43f1505174603d815484d309a449e45a18252053a204c7330536116a134c4a1127e41644a190891fd610e420485a108e2147c74e83a112a237dc2e886cf0dfa3814282812903b609a41428931044e165438b45d18e1a1cdc2aa82990ba1254628f8471087233243fa893102de08bc22d89510dba04a469c4e9d87ea24da134c5a1045e09a46618e9d05093fae83d893a9953086c6544df789ca2282664c3a1078210e42ca90450e6e1b3c38b8e05044e04a46644d398d9e378a654c4e50aa9254665482851bee02f40ed839d1a72420a204c409025217a483d9089128a348c49d89390b26341436a873d1dae1ccc2e582870a3e3fac4a84fc78b26147c6d8cdb108b5102683685e320f6421420490889a4710e469144099f8e08bc2d1840920c53f1e81785e9128611c449d8931128a24e42ca8ed70a3e0e9c39b86fd0e2e3f1c8415085a10a08dc843481f887210ec40f50898bc62522654cca9029d421e202905f1953056c6545085a10a16f46fb5085a0f6408c7ee801d00320f341df508388e21412840cf3b20ff14745064df79bee3f7283dd07d0b060ebc207907aa0fb04ec7fa8d72a0f704ec6645079866a404283bc4750b32147483ac1ad096533266648fdca0e7005400c80d4a0e339141a2506f9c7e140a836c4a1127d382609d8e08a0d70cbc1a850698276408a833c0bd07953e3e1d38f8ea0c73f74142801920c53e3e21a8f8f1a09419636686e685730ae41855063803a0efc6fc50618586364282fc14f02a2417601f80d49f2712746a8c04903411286250813b1fea3e4a641cc830b711af62c68d508943128435e505b89d2086c759504d816a03ea801c305099132161968c8486070edc18182c08d7b250c35e893a9d1f1554386904d0e151af649e900305ce40ac35e84fb1d1e1272801c6bd200641662f48944a0af0edc2c250558a3e3762829c32d1a95414619682c306c1413e0949034a09b1bf463f8dc0997332e4680504b88763d1a250c5e30941229e10d88a69d173a2c824c04302a5411e1d38435194d41061618d00a02f0b9c24e50058a3e3dc2799ced7144d3b3e126827e9bbf0cbc7134cc9802a006479946f18de21c2a54cc181099d12864a38cc90d7a04ec6ef8a99200a24f48208eb11fc6385c49b8ecf0866251449a8385202e116426a89390dba0e7c35d83c7078a02f41618e8b02a601042504ecf82763b14767842ca08b147c2ca85caa08713cc2654a9982762a62820c6bd0276377c2f78a99a00a13e46c88a9905ba160c807c33f085d3e4e09d8f9308593ef62198ddc8d7b1af449d4eb78e4e1bdc25946bd928e377c7de893d1992250c49b8935065e179480786d10d7a34044a282c31d6e38644a0500f865e17946a58c73025240147f1900f128a3adc4a085a512720c1c2678e9d206f0a4c141500f89aa13cc4a2900f1d6e163c4c64fe788f240f27e4c1291fcd1c9611582290e4a03027decddf199224f44a189371f7a16044a48fc90586364481b4fc99a0224d435c832f1f913ef66648ddf126e3ef481bc9452007252480189349f7b13e454c8129206e1b4435e8d01129224d4161832f1f9e3ef2336c17f0bee19b40ee503f8be21a2c169503d860e3eb27e3c1db1f8d40ee35586bea073163c6628d00a06f38146a589bf065e284a745c08502a503c60788e8aa06b0e846445013870a147c2a94a99a00a2a6424f4dc788f2371a7dfc32f1ecd38161d08e049d1f11fc23e90129bbf3efc6ef8e8f206311346ee4e8f85ce3a3c8159031094604cc396503188fe404a77dc07b1df540ae00b807b05ea4032813c23504fd377e2f782e71bbd40162c0847f1fb93cce06a90229e4b13844a04ddf82663ccc792807b1bbe40ac1424fbfa00a40c47df8ec8a00b0b9c802501da02209fa802ccc91d1e4074802857d0bae377c13f501d9992114c81385eea00b403480e807b200a404a813c0d91a3d40962c4858f0b16293280ec57f0b060efc251813715313a3e00e801708fa3a3a664c2eb203a178c6644d759a0a10d46ba4cc9a03a33242288ec0a02f16d439486e308b20e144a24cc987e63322807c5b50e4e1ca430186e3126a3d6e1c28559053e1172664ccc9203a179480b893d201e40742f2900b1c2e3d6c1e980cd018e409426a84dd1ffe250425085a5030e007c1828341058140962da872112861b3c49c893b18e60cbc49a5017a03a1794664900b127a405c807ca1113da28544de900f13bd405e2c1857f073a385c81a84d509422a6409490170e42409481350358b6a1c844a289430dfa405c0948a99050a12840ed84f31282401e23a851d0a09385e2c7858d130933261f98cc9203a402c203826f073a15fc1d99007093a03ec26a832506c20cb449e9035206e20344c98e1713bd40de49c858d0b6a1c8438f86cf0d8a31cc1ef898701be200281ac939086a24ea819cec1206304ec7fa501d880a4072817d02d13de10d44f0502d887610e44e9502b8b0208d47474f5b93223d6c4ee89bb13d6) (ReplayFast.packedGroup 6 0x43e66af81e71fa543de2b082009dbb13140de4e4f86da393a68cc0ff21a515c603f8366811f023c76e40058206393c31f8d19001a00142b850f5807632f265dc439197542e660890b8a1e715ec2be80ba81db404400f80c5026e0ee407642e388fa0b8c24e50f18c921832261c4c30b0943be2d684cea047404481150ed837a0972811d023003d43ae23f819d093d2ba60c881f095af05540a880ab1ba12a9656b8aa515d143a60ad814ca1cf11fc7d550a1803e04dc80a40ed81da02ea82bc5af20ad3aa675490a098cf271468089e296e307c40ff4b1796e22c8c6338b16a1cb0bc41b450e385c60ec41e94f358a6e1452624c5ab1e6931166198c450b923122870c1690501437e6088e36a1bb15a41b250a38272428a71bc3b51c6d429e23d849f214e436e024849c83df060c0f74f938b0206147c94d478032351a86cc6cd1ae1435e158801ea1ab0d0c23e82b10945434e05080e4a1a30af419e50cf84c6059412f449b88f6126a866c51b0a29432e12f811704cd43260de8cc2a18f04c40a781590175431619a8360a01f0ef409c900ea1870cfc21450c1889e42fe09a842aa047031c09b9022a17b04cc147817501de05aa730c5ad18221612462c28b1189320e6418b2b1cc22f8285dc263016a161285cc5af1e69429e23d85191a16127a608c2311821320e85c90a68937126c28a4c118466007a5a9cc3116a6072c6084acd8b12320a330c5890cc12a9621d8acc90432a9441050b983a2071459950b7969e30b40e58c0ca16b04c40628175029942ce2d783b904661612858c17502a942be2198ccca15b05d40b54cc38b5e330a855c07f06c942a62c1825e943f0a2c50f4835900210fc3ff482f843622da410caa7087e2ac240fc81f105e10fc410482d906a10d441650a797f6398459e50a5808e035284dc28b1449362e07c8d8aa12f02b40578584946f162451b50298172054a72bd09b17f6073c59e44d182ba053a24dc47b0a32126c24e849f056201240ce84d10a6e06f42f49097067a007c09c83bd0856113c0b4816702ba395c0a78585018a40a284bc5611c4915760d68c9a89a311ec24d849f033a127402485190562429426890970bde151423d859f0b0a007c72b80b702ba10aa268c2b1213e0cf224dc49b03f6157484e449ba14a126c2688f4d1f9e17ba2e2c5c518852be648a81ad15f1429623d85190bda42740ce819f213e429c24e82b1214a0cf2853c5ed213a126c70c8544a14b04d4225801f21470ef421550a18b162b8284fc2231c49427611181faa13707340eb8b32a12f0ef400f508b835a25fa762c1e7211604ec762909382d20a0a845d09308f6079c28a8519067a0ac424e855b03ce422c84b5099851617da84bd09708f6079c28c9093067a0ac424e85bf0bdd425e23d81e70a2a1464849833d056212742ad85e709e6151284aca1504362302849c47b03ce145471290918ac2088a20ec3a70839423e0f38da4a11b177c2c2508b852642260998282a0b335cc7648f0987760cfa1e3c0d90bda0f1a6fbd0591b450f1e4a18df7128a0f1c7845087850e368a842c4e3051619fa83cc5831f1a04ec83c507d89b2138c504507b83b641ea69cc13b085d322669c8c88a0f70cb428450798b0641e4217506d84ea098a832c4710a05329621f8ca495970e841cf8acaa0c717b406c50599b7e420a784c4e312923c2414c9054a08b16b42654ca5874e32927a4c1db0dc93b563748f489bef2abc4a34ca78b2633cc2e54a378b26165451b46238c461ac2557c5eb01b109262c9843f074e09242e5475787420e9c55743c78bce036683680d912790b3e63f8ed481b303641f982ce81b303641178ca6859f0f1c3ab8df701b208bc49b82cf12911d5e3ab80d8a06716ac7fac5851d43120c7504d1f85ca347a7eec13b05013f2621f8cc881b3036449e491789ce245a70ac2df07a5379e2c980df1dae33ce67983de9a9f0e84664c7210e3e1b3c63f8e15083108b635e89dc81b3250c11683f301b237dc7e48589087224dc3278287050204a46a7464f8b12379a116c0d91bee329c1168fe302521af449c422d847611c4209902f1292162449c9033074e332439981290e6e1ce47ee87170d9205ec05383df045a193c6e74ca781b237dc6538ff4a0670a1c1408cb782521af2653c939126210d41d38c770d7a1c7c39481290d8a1b8c653845b196e1fd27fac0d9082637dc7e48937059f0b3c14589309bc7378c24a4269889e377206cd033208a171c49d826902763fd421680d90bdd41167e49033a06624ea7f5c32f1de93f261e3894899ef01bc1aa47578b0641f2337c3b71b9117de21c8e0519ee32ea1e3d06d078e24f2250c66f07190f1e2509031126e37dc1e385a71276250c1d085f712623f8c7ef812903b63f2439085bb09c617944a245f788e2163c63b87210e2e089c140827f0252076c7e443c7850e0a44167c93b12861d643ab8931074211c42c78c770e421ca439586bb0e2e1b8c3438d01078e08a411582cb05920b3c2fb80110d6618d4060816f0542116c22e8437013a0e3c10c8cec9d5b0b2c75686c11a0139fe34486169bc71bb473f4d4f9a9e378a372c6e52105323664685ba9f931b3c37e84192106376e219851b0bc1259626c84e71225128649e89371bee376c13484a112ca3f8c2f281291b6a16ec39086cf1272)) (q (ReplayFast.packedGroup 6 0x39340ff4afd954a2bf26d9c44b217d350600e81ea9833122440945fda16e0dec2fe4bf78b263f046538db30e7a03fc6a04be583ce07fa5aac3850aa52ce615f834295db2bbc7be8aec9097212c60c8bf7038e2d52425c84b167207545f251b3a29e3cd454985f299ff13a4707821b19fd3d0e077822f1e8546c629b9112a35f0b2c24951ad8bce16244f751ab8b76041c3218728a3530c1c72e51a78036005c06751a5972e2dfc0808b4a95cf2b2421d8ae6a34715ec2c182609c3b135c2378e1ca343281c26e8a0ea33f08bc8cb4fc9874e3f228cec33b0a25466e161832d0ae1388683a81fb0a3638828ccc2c31ce1465e8708d72922f245c57b519583ce1462409c3390a31204604083668d4b01ec17983668ca316042bc825e8c3b03f40698b1686632044145881280130dbc048834b082a04bc328864d0d4a1874198800900e543a60b090e89a67026c69951938086435a87fc09321fd184e0c0867083c314040f04199838e05f4013805d0332197430951918e3200a434e861500b906360c681bc807b00f4032471986da1c628c7c47b0945463628781f0a31702dc05c84c6843b087469f4e478c9a391a8c4c28103e1131e25f84c70b09130e25e84c2a2f70dc41098cec8007073c1088002a25737e40f84d099a120d1288dc4b90379189e04b836f0c4d426e2538dfc9e4f0dac15383329b97154472b4cd9854e446a2a7c54f1e4d2b7e035820b19d919c615a8dca80bb025c02e41e1841a0784338853280170d647db400389562b7c001800b19b106a6036836b035128861458a2094470a2c5114a75a13629d2893c3ff04e941be1d3906e9ce739cc5a2471b812e1c6c72b50b7854a370a76ecedd098a00741854d2f811634ba72bc34922552b7e10881cf0351240656f84e712012efe29b91269663003417f4b2f965e2fd460681c7169d2cbe59781cf03922caa597cbe103aa2cca596c1c122763cd2592ce57216d2c7e5df8b1f16492c9e7c981a2909707240e78b2e8f8f1f1c0b7884a83a72cb40e9917b164e2cb40e9917b1651074e59681d303aa07245984b27839a2c9a8c3c3ad1ec146161c2845ca30709d4130506f865e41bc20b5181870a116436e86bb22ff2a848bec2c31c311b662be8581099113b601184ed16021b6430a4b91979a040c5c8517b839e075c0ea8bde9d6b15f475a51578b4a12048ab5179876a10c2742c2f11d0a36028bbc1f502c20a12715c36906ca0b0c1968e2aa2eb45d40f1901ca2eb007c0a19014a2e7006c0f3823719b60a140a1833c9e0b0bdc782517183ce020c0ff516f88fe06746c0516d85e201fc6e6916d201a0c94171516d80fe3b0409d916b82ba05428b4c2cb1c65459e4e782cb1379459604b8674a2c70d746a2492f925e446241cc92f00bd0d7e1af8d44905b025c689481f903e20b441c51618b5a099a72ac3071ca941d624085148b33166483a515f9e7a0cfa11fcc0d173608fc61e51298a3a44a4713515d890214f428a4fa583b63e92376c2150dd9456e15e842106893bbe6ce8eee84ab1614269818d04a945660f18284a2af14f4264425584aa06ea85cd0b9003d43860b190e097c7169429e84ca966f0ed48684b2d97c62cdc5964be397c6072c0e38bea97c72f8c0e88bfea2ab005480e5153887239ba650c58d086a3282679c39f0b261ccc21d8cf28d470a9c19986a305a538361d38e0c9e3f3c7c14251518b1e383a79ac4811e690e5e1cb8360a29f14dc69e50a9986a12b46004e69866a0b026ebc57b21512ea6035806917512c1601482a7069a39a4580c08b00b918b604d862c95ff24945fa8c2d038a3032492c92503a607245fd492597ce07345f049238aea0f8248ec9191602247449684d71249246e6eb855892332bfc491891b09ba2462491c4d909c6248a57fc4e109ce13a457f4b01a29e2c1426f8b00a29f136c2728b0aa29b009c02d4253838206f4129818ca297006406740e5814a03928a4c1871a85451e052812ea28b104c7254007839e12b40035143855a0dcc18051418046016a348c6910c41224e01d849d034d1f5e449816f0fad44fe40187ff0876203a89ec47909e2127a89dc189037544e60ac814e807300e406a4667856e0c2a275c4ab1ca2199c36c84eaa26f148c77e84df0e23086c388513586fa0dc422c4247809e01441235133867210ba898c0a901f544be04a821d00b944b621a845a8c0b1814550512b86d60e3a720c57f1c8210ba700ce010b9d38762a98e1d092544a61a48552a24f1204265444388860222892c6f70e753cfe19d84289db33bf46778ed88ddb11c437686fb1e7e12527a5cf4b0a05448e02490d6a2430d6c1cd503b8e0240ec55040b1a02a02c400f511f882a2e82257c4af0956313a008c2a7006a0042313c04d0c4d44760c681bea1e300940518093025e43c402d511b86923a6a88cc373055a0bfa88bc50f0a85445623d85148a7314e428a51138902357a300c5930c021cca888c13b1f4d443e1b881710d5d305605083a907bd06c60d884b297332e6460a8b4ca21b0cb4289510b8a1e0cfa884c39f07b9441e28d8660a20b0bac6c851038872353a880c4e31eb2375e6eb85b68213025c04d81089c07380c2da50ff87b2001287ec22f1ab53cfe841819503b607ea738ce71197d1bae23787370e721cec37486eb0c063cfa87dce850945) (ReplayFast.packedGroup 6 0x3d8c4ff852b02e33cbc2dd40e7961627d4223816d096218f40b880e68c7b14cc5088b131c761c9c301852689632c2c4fa853314221b844e58b13088e18f44dc886d1c761ca437187270dee162c1c1852508b2250c1bc807f096215cc6b244478a6628445898b0b13ea1b844e58e3b0e521b8c39091851372111c16182e71b3a27fa31ece3b0e4e180c1c28fb081cf1dd43bb80890d1a33b431e80e70a6628445898b0b13ea1b844e58e3b0e421aec1ff89db035e36b45508435017a0b0c4f484471fb22692223cb0b13ea14cc5088b131c761ca43719185137211741bf8f2b1285039e2998a1116262c2c4fa86e1139638ec39486e3101210440b788bd07aa46144dc894301ce02f46db886c81cf38ec38f8c7f0b16331c70191ab088e0e9473c80e68a4f086429385549fb305b4590886c962714cc8f446e18a66284458986e107e6276a370c53314222c2c4fa858d0b6a1c9c39486030dc61b847ad89b89f630a7c2ac46e18a6628442c6886d0a6628442da87290dc62c2c4fa86e108ba250c0b6816f1b6e032c40446e186fe1b827ccc21506fe1562360c4331d8118be2378faf09ae1b048d745338bc618bc2998a0714262c2c4fa843b0bd2283c825873d081e1b8c45e88088a6714cc2f48a0e8a67101429989ca9f0b0bc4171849d0afe11fc1e98f8d1f313d7606f91aa9cbf10cc7c84cfb99f631f267ac43b0872276c4f4886d1bba2692299c533081e2022342ce5d19a23992299c5330c5f0ff44ed4533961627d42998b0b13ea18bc4ff8f63230226e2317cb0b13ea22f436e86bb1b5a3ebc05e89b9128621b4316c07f1b6e055c0a945338876178c509452b86fe0b0c31641b7842206da0d7c9cb13b60e7c2c68b0b13ea1dd43bb85b919ea1c8438f872902de05c435d86790d8a1b8c6d68aa107be0f7460a845900660a94060836d0c5e1a4c31c85f10d3e1c6431481af0452397a294c433142616242948b0b0a660f542298b0b13ea284c29583af080a2844304868510d91b86172862d9b9a250a295ca1313960e7c58589f5101205bc6f38fb1131e02f44d2886d045e41a2294cb0b0a6627d450987750eee1b84507840f142231f4330871f0e5214a4291852b0d8a1b8c20389cb073e39c467a845907ba18b468ec69d0e311b8607e8b0b0a6627d450987750eee17a4508860918fa1984390871f0e52084c35d86c50dc6101c4e5839f1ce233d46d68459226a0f7c0508033013634740444685934a467c7ae45338dc217a45088f8510121b842a489db161627d450987750eee32fc330864f0e52084c1438f5d0dc6269422d8459226a08bc31680f10d0a09fc84d85329f0b1b842f48b0b13ea05bc67a8a109e0337f413f46e193b6284c50786e113fe0ff45088f8509aa3c042798a069f0b0ff45088a0f14263e1450391a11e013e162d5830708f2150c26448bd82de116a370ca0f0dc2139445e46e193b622f437083f313953d7e0dc81928dc32c2c4fa8a0f14261b841c289b906fe0ff45088cf912861c846ce82c31e551b8658589f508b21b84301821b0ab11bae29186eb1e8d2c2e5858f849c1f0984588c15f05012c3e2d48fe3045e0a447af4b0b9616179c5094b0b8bda283c58989a5161e10cc73b828719f2171c7ae886d045e2c3c2198281027627a47e48cc913b60e8458545a1874232cc20c80bd0b412c3e2f68a0f161e21b47ec85ed141e383c2f38a130bd628442c489a520b227a483382270afa1604117898f16221c7c63f86790b9a3bf42e78c9b0a36281c21f81ab09a60c1c4ed50679c1e269482c89e90bd628444d285e7142632fc7e483f913b53f6643685e7142626941438f5d045e0a0409485ed141e383c4dc85eb142204ec4f48cbf0e421c9c7e486bb0d9e180c4ed83f113960e846808d4b19920d247ec4e0f8bda283c45e821b0bd6179c5098a110b12383c4d291eb131e08bc27487270c0615641bf87210d9e376483382870b920a04094894310da42ac09d832d083627a2833c5ed141e22f410d85eb142213a42f38a130b12383c39386030ab20dfc39586870e421aec83351eb8bda283c45e821b0bd6284427485e71426162470787270c0615641bf872b0d0e1c8435d828b20cf0a84436894302da36dc6e683d1139611942348dcd1b6e0b0c83351e9962628425ced05b11792c4e27488bc9623283c8a888bc961f086c45e4b0b87e2272a584cb09161614b45874b098a3e148c5844b0d961a2c4c28e8b1097232e445a14b5197b62e740818b50a3cf0cd41708366a3cb0ce428c85170afe176421451e38a7a34f28f0c5a9052a097a8efc3990821477623d91db85ce364276ac51f1daa38ca8ecc5450a25475e2918e1c83bf01ac0ef4f6188f23d8283bc4df20ed47560f48192a3a7063413151d197822e240818b329e233c4437351cf88de46ba226c44d076a35e28e6c36d071d1a4601782d10d2201ca36bc46d0ada1b5c28a45fd80a617f28e5c6510995472668881a2a38f12ec28c5009819a0f44804400586da0012878c10521e147162c0823304623ed28e1c4b70381470617384a4a37f147c841405f83aa124402f8e679cce0b526e9c3751ba534ee02e836d1a7546f60a8803f029d46ee022804102a546e60948433082a10c440051b783ce3e728dac03f010536c621c8db09f1f203c4ca89fb13c23e3c4f74f7d8a32)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c148815f04cd48c60dc90eea45f04e484d522d875e20241e982ed05ca0b6c00f8e610902403a915c0c719d548a62d98db4a44f146c5665033887619821dbc3b72065489638f8c7f0e421bf409d8ed7086635cc7638ec90b06076c1968fdd1a9a056c8de918b01cd488e03f81508c03037c3004e558a3639527fac51f0dd9314e0fe818705253106117816305012da62d28ff496cf314c5b4834b06922d9a5b4cc41069e2da2629cb6b18a60d346215221971a2e1c0e88b1882ff05fc0a94ed382763b0470490931da5487e22385589f333e646e651e38672478a858c07f216148760b283eea437057c89c521982c2408290bc13b1fc5485625d8d5ea42710d467d521182de4612784cf090859483e0ed82151c49483627192089fdb01fc2b88153065a3fb2905c07f03fd1bb630186ed0aa936861978da0a4133dac7aa520782d235e27e9c1e71fa64652902c03f07a544468888d38a407160c69c4f3f91263cfc00f5201897616128ffc53d2225003e0148093001d3b6e7638d7303c6224a30fc07903fe46ec022817f82ae0552016c02d02fe01c430f8edaa08b06e482251fd854a0b425f9cbbd17e6115c5f84e4f8c7e393a8fdc21b1eb147e61438fdca3ef0db417f51f589ba162c28e8e92a3e7146c64051f180fe0802303c6bf09ae181a703ce070795181e2378606a3df0f448524eb788de3ada8f6c53d1ea547ae736857f1af147a62d98410a3570ff489351a188de135c249518b8b06224c8c0c1e9050941260239048a127079c84951638b0215f42c18e49099d43fe1968c72a17337f475f4e8785e23a1a378d0770de21552846c51d0a07140c2a94fd588fe060424f4e8998be313c1bc8c4f17b2316c5cd90ff169d2266744812a911b2234444843f11313f368178fd513c534763148d1d0c812d6e033806d16b53c9e21090d08c7718ec33b82d29c070cbc7e6497d843625f251cc58d147133ae63a83d286f70a941bd4681a0ae42e233ecccf065219f21bdc05306f633aa146c28d0d0219240964da58b0a224e1de83bb003d19f619081810076069c23c88928a730c148c5801e87f739c450b427789f63c9a124c27707f6120412485e510dd0fee13b885510ba079c6af85390a7a460213bc85510ba079c439916310b60a2c2ca83fb1abe146c2e687390cfa3e741138277236221ac2ae884284ef217442a81e71f3a08d411b83fb1abe465443785451c0621a48468da5224609da8c0c24910dd0fee42a885d03ce0fea8b1c8551e73423c42e42938082069a124c86b10aa21740f38549052609241fdc5811f390a4e26f88428493217442a91951abe146c43581e710de369443483fb0aaa1c3c39185451fbe216c1498d6d050621c40a0824887f7217442a9195042a44d474b8041032a19ac43891b707f60cec8084e0390ba2154889853d10e6146c79c822f10b63dc439d86031c0613944214e039c06155279cc85d236e21526d2c85510ba079c4378fd10a36210c10d85550e163ce463f853d10e63dc46d2885a9e7321bc42a885d211a210c10d8fd10a3611ec4358f3906760fec438858b1d2542365f29163231d3ce67e8847b03ce067c0ce9011203a007c6bf8545017242321fdc85510ba423c6af851b232a178c432885b065a21cc7b887370d9e17ac4338f3918e621841fa88628493219419681290bc621cc7b882490e6e218c3678d7107f6219a8a0c48903ca145289ac1e703f942ee2798ea6a1370ef405d4dcb813a372a833c0690d3d00061028095000244ba10ec09503ae08720d4c1cf03513f564fd843f13a93d3e7ea8af68a070d242814c8198ee32047b84d539e9e354c8035061886a0e9c682912d07be04a40b680db02d5227e12d8d62909f227c42884d9109d227e26d84e7113d416606f88629fb3318c2578c0c8a9f0dc42a74b0d85b24312584cb09161920e66788029107134ee27c8d3b21d6388a7e8c1e722293f062be858109953ed603f900c9f6307940c94f6f867234f2797c5910872173a0efc17f03bd3cae1c285589e4f0b9c68a4f1d8b1613842db4eef89e63992754cfd1113938ee173918e9a7734ec24e4e038436210a6f9c0f7017534ee6b3819f094933d68758fb4997b2e6c5c38491172532962c091d2993b16041198fb4841f083c1058bf8990b09d48e94be3979e2f445918bbd17aa0a9401a8d3a944328845384b9d8afa160c8954b13874e10fc1ee4a398b1e162451c4a53946e166c5294b0b9cee0a6c7c84af3954a2bca580c5931f81072e0e58df294230d247934a0f86da33c20d2c1f70349281e262854093ff12045f149f5811645024f4c023160126962d989a493b7052c8da49cb846642ea4dcc593194926962c48ea8901308c464e41b589fe06d23bac04519791b8604681728c470dd41a484571d3e188c38441d5804e075402e45358b9214d2299c0cd018e3a82294c2e706c109161658eee835f23dc2738ab481cf039c50785e50a66284458589f5142614a467a8a13035e2c2c4fa845b0a660914508452b88760a6c32741af961627d40b78809035e101c4e541af8a56276c0738a0f161627d42998a11078206bc21d8f6e8d1b116464284168c7b0e742bf9061078914ae58589f502de0ffc40444b18b1616e2223c29f1e39039e2998a11173a2c2c4fa886d01ce281c589853314221b844e583851372) (ReplayFast.packedGroup 6 0x187c48847ed8fda138441d490189b2139c4b288832002242a47fc8ff09c22b62471cf4f15c922264b288830e661b2a442c91f09c22c0a441c4d909ce249a365c5b309b2240230fc4e115e914ee1da90c08a7316b407982608987454c54144bf8fd236c43f542b3875e1612089c8fd09ce2b42077c0ef080e044a0b5c90715c9044e0b5816901de48a4089853b0b660fcc0b585ed08a6059c219851b04ea16b4159825d04c23b74330887309aa48f491682db07c333a4195416ba452044c29d851b02d60a1c147925282d748a4089853701de0fcc2d684d502d606e425e8edd05660f841d78d630b0a08cc85f8ed1002e0bb419f832b1a5a0da21f0d2290b5a03bc2d983f3022617b413a8e0f0a76493428d85b914ca1c8438f87290d9e1b143719251122e41844878aee856748a42af811282d716cc07782750b5a135412f8ebf1d6a0c1491e885c822705ac0b4811282d748a407783f30bca044c14385ed051e05844d58ea307c1044e2d980ef04ea16b426a81130db21324130815f1c1e21742999138822716cc26a8275022603bc0dc8305097e16b42d9827502d6383c42e425998ea39820b5d23d0b0a098463a815f02b246f2089c5ad239503be077816901de10cc914825907fe129c11d85e50226146c62085ed249a16e4532866102d61c8438f8729156e245c35d86c50dc6116c1cf8dad15420f7c68e8458835f49341bf83990cc2327c48b41138b5a096408981b901de05740b181af01de310442e41af89aa053c8de80c51d42400c00f411381de05a4089416b8cc229946b78ab681df05ac42e82591f5a03bc12685ad1e8505ae914825907fe17942f68fad01de09340dc85ad02ea3d0c0b08d8b085646f444941459b2e1cda077c88510ba09640a280ef11c50516442922904b20ffc2f2924d035e17b42dc87210d763eb40dc85ad09aa05142408f350a6e46cc74c84c903d615ac0fa836905860ba46088e610d960e741e28821135505169148259035e17b40b5861f110a0ffc2f284d50566146c0a286d91522460a0a2d22904b20ffc0d7888502d6187c07785ad028a0982159d24d0b721ca4371871f0d8a1c843678a6524a2245c830888e828b17b42f28a63249a16e439086bb0252051400d834506c20b0c545924d0b721c8435d8883154221820b5c61f245222147d68ee704b20ffc2f2924d035e17b42dc87210d7606e40ba80ef02d60acc261851b14ca494455b8dad24ae02f485844c389aa15ac29c821e856704c40dc83ff0b5a222426183bf20e20acc1b0488989aa15ac444821e8c3f221430f885c94c7048c0b5461fa452179412c83ff0bda22146c48fad03723b9c2d6817501de05ac09888890a72146c92a453989aa1b6430f853891133b9c14992270ac21354264861f1d4122161178ad5045e06bc7d6922904b20ffc2d684d5110a222424085370992489c26380b9050122262f2924d0bda16e439086bb04b60a04531836105862224545d24512092226094888306c20b0c738886091071c843678889150638144414a83982a2b1a442d22904b206bc11783ff0bca49342f685b90e421b3c35d8281025222144828ab7122e34145458faf15dd221691484d50b5a46cc09485e5045e09641ff924d0bda16e439086cf1f5a42f409e92510a36489c2648ea100c60cac1618a831ce23f244424a839506220c70289d294c7096c85580d8835f48a412c83ff07320e54077823b0b5a03f41bf8aa7035e2174471c135215906be2f284d5236626ac92685b30b721c7c36287210d9e1aec9288a631f9a327c56281af11c638345584a6394c6400464f8f0b182b139c47d4aa7a4520e541cc837f04b20ffc2f280fd0b5a08ec11790bd154e2b560a08280954f13548d98281025221cc9269251154e3f342dc871f0d8a1c8435d8861158b36b41cf8aa1182a0f741ef80e3192e42da553ca832002221a541cac515062b4456a8e03154d489e18283bf098d3eb691485e50b5a17b47d68113244e09641ff8d8aa44f0a1c2f284d51356489c9204d8b850e26ac1f0cfcd0c9d044e12c85ad09aa0f84031925904be044c13343e1a45213541f08d8b0ac23f026c5c2590b5a432a1f0d22904b20ffc2f2924d09aa16e438f86c50b5a2efc7d68a6507c220248958d8aa4b33ad41828c10a4af252449e8d230cc149564d592519f9a19827d6c28f1f594906265857f248149165508ab791f2139c55b5183861e0d827d6c5ad045e432c12c4d8b8526068c0e988a09b1325244a18935127a24ec7df893684b349142d9825908211b2e17d84c7073a1b2a12cc259086648a426a83071b1208bc36c85e50a3619844d54d8984b216b42d980f902d2460a12cd2450b66104418385ad24a236242c1825907dd36269148fad1b16179428d85b304ea03e46c4828724a72b344d55251860e135475a92509f5b08bc2d9827524a2362c147822f1b120f8c2614d8b860e13547d6857f1b1549462d98275249f16b4867524d8b124932365c6cb14cb23642738a64a49b1634482cadd09ce2412925c4532493058c2175247972e040c5a54e0f845e383a149c1fb052607f2922c5ed24510fb62bf83ed21dd490e3ba83d2a4830584215523f865a358a91ec583182248ee1768d68a473031c3ba523785b20d8291acb1104cd0f862d6839d0afe160c877826705f6036c1f05233845e)) (q (ReplayFast.packedGroup 6 0x10ec2614d8b99a2133229ac8a109ce24fa1bec37d0a6929c653880ef118a139c5104a7191c2139c5384a99953231ea6b7c4d51ade3fc42f28fcf1df20b0c17781a1030236244a489371ce224e26c4c5ab235135be49f84e7108128ce2c6858f1465347609b902121412ac655881fa993b10cc91f4c859f9a39ba59bc2df06c24314229825a96070d7c08f83d295d716242e64a8b9a0227aa4d2c8c50b9923ee4498613827e10ba129c2e1093903be12980ef11f60a4457540ef81de23ec49340ef8c2603bc23c89a504a616a42d984d51516127413a8b0321d62cdc6e38671182b02d41304b3781de135464e4b0383423e4c0dc825e951703bc23c84d521b5184e4d28a8b009203bc23c82dd1cc2304447d84d50c2633d405c828115d722b427489a68c27094c4d28a8b009203bc16e8c110b52351c30990ca92af03644ab4ad9808201140aa49a591f626944934ac7803e359c82b4957914613a44ab47d78f8e13843eb4927a03e249a559c84309d221ba47dc5e504a523ce7118e188fcf03ac062922e8d7308bc6e0425391e6100412946319a022a8447d425384a618c480f82530c6203bc23c84e909aa127416189cd142e1ae426a8e6508f2127402482dd18223d8c1838ea71566150a35cce7113b918c612989270b662b6413a85ad134a03bc70c804905ba304423c8ad915d6369471184d515a203bc70c863108d223ca318c0ef05ba0b0c60880ef08f216b41298e61158e425c05a8261162e0a1c3f987e50fd21f9c680843f0c621ae2575ce1905ba012460885ad09aa3f548674ad9881a23ca563c4790b5a1354183868103723972057c0af2149249e45d84dd117d244e133849c91cf0bac25242678af216042bf91d302ca099a414c9271242239c48589131f7e23d23f3c82909d21f9a545cffb01dd2696077847909aa127a479cf8904a717b412942f780260bdc54584d505c612742bf85792485213606383d287db13547118d670939094e07784d504a623cc1f682eb220a0b8c2bf857924720f4a1f6c9a50b6610442d980ef07da269426a91c50b5e09d442680f71a762b124d2c8f304a60fb407789a5158a34ec24d8d0d216926961ff88f304a60fb42d980ef158e13548e28ac51a76006c80780c5134a04dc1428ad59a1a054a4d2c9ab134a16e438f8c7f01ce3f347dd89a2958b3c944504ab38b5e135423d90b319ea161459b90a691e70fb42d980ef09aa12941758ab3082203bc12984d511e6127c2bf91c501d6031409880ba95671354479849f01ee449c536425387da03bc2d9825315660bac882857f0af22b5456283d295ab13548e28c849567094c2d9841107da094c2d980ef09aa47142d78275109a03dc69d885491e7135425290e71c45094e2038252909f0c2c195412795aa049a133c47f037a1942129c0ef07da13548e288551a7603ac55982c307fe094c6678c15109e23cc2bd828f04cd23ce0758cc290ef16e439086bb1542266a427c4d501de0fb442a8253199e471469d8ab307fe26942dc871f18fe0b0c0758b03017a21dc879909b04ce213c1438ad911e61ccc4e84877858604fc4d28861109f16e439086bb1a0221da129c4d501de47141f688551a762acc1ff884f058603ac24f857f0af2094c13384d5093e15fc69d8c1502c202ea56ac5b90e421aec05e8aea909f2acc07788551a7603ac26a83ed238a213c56a4cc3827a02ea56ac2c309aa03bc8758ad5182b02f44d28b0295ab06f456a4b038b721c8435d8aeb87962182559c0ef10aa34ec07584d507da471424e857f0af229b408f80bb04a6058413348f3956613844794ad9955213844774ad5824e20860ad825c87db208426a80ef1c323be47f891c50b660fb42084ad1862619f472e482181de3fc41ff8e1905de11e42d684d5238a0c3c72e8ea70372146c6d28dc7073a0b0c41089d10c0a2782410ccbf0cc21c846ca8820958f2b1c8ed85790afe13548e08f63238a321456a8ad108212b5626a8e871f0a2b12568d1db08fa15e42bf80f707d243d47814ac7a3b60e5426a91c11ec60ffc5638a6d024a3c0c3338528958f0ffc8ed847f08fa0e547b182e701d6045400f83639e0601043338362958b02a4067804515152ac67d181fc94db16045364a8b89aa129424f82f71acd22262c0888894db15e442648899f26127a426c84d04c5213e8648fd5198521367ea81bc87db11e42d684d51b8e42cc30983ed20d91fbe21984391bba27923f6c893086103be91485ed01dd03c611780f081df48a42f280ef151629b4117883b0fde1fb430f8cbf02de1ca439586430dc61a1c6cf884d09c22bac44d8e7520d20a1c05e82a103ae042a426c0ef0fde187c54587ed02de20ec65f87290dc6367c5368909109a39d414386090c9e3ef447f47ef81de20ec5458a6d0b66136427389650fde05bc65f871f0e5231fc3718d9f1216213c73a82870c9e3ef44444a8ba4521794536822f01de20ec545861f1562138456283ff15b2182463e82871cea3f2457540f19e0203c2562c0ef15162ac4270889a95632a2c45c4aa78c3e241c67d88fe951703bc48f4a6d81de299648f88dd09c229b2531c4e115d5247e26c890f89ce22ea441c5b90e521b8c44187ed1ad6187a483c9070c3e10ec47f490792ca10ec3654885910a327c4b24885993e187a441c5b3109d20ee44188848c3f) (ReplayFast.packedGroup 6 0x19ce29a80ef0ad2157c4678ee48987073433941af84b62cdc80890e081eb101c067801f05b633aa03bc81f18aa1f2c3e8832f0fb1000600080f50a6a0e546e682e905b23dec855807f068e06bc07785e5052e29c42a485b304da30e45b2809100ee188435b838f06da0c3c61a41afa02206a6870825a81d332cc6d68ace80133c2c47140018bca03bc29a80f5000203a40d48d3b035e006c8078343013e16cc13685ed052e1fb409884c319fa05440ae889b187230dc61d8baf00122d92261c53509aa16cc07780e9204a16e439086bb052e03d40d48d3b0036403c87581bf04da129424f82c306420c3c2bf8581165e431c41480bd21520f2c2618a5e8fdb14d426a85b301de409407a8d3b035e43ac0df826d0ad6146c3f680ef052e13845118c01039a308a0d7c01b002604dc11b90150bca13542a3856b02b645dc0a841a981d229942f280e901ea14d400081a90bda187c09980ef0382085426a9025107606bc2dc872b0d0e241414182870542115c3274905842a16cc1368e6303ea05440a9816d02320a84597828b115506a626a856b0bca151a074c5b301de14d426a800101ea06a469d90eb1df2006c80780e9037633f46c490b50bda1042074cef90a6a34ec00984d521d617942d980ef04da03d42f6856b0a3606ec6c48a3908a6221414b80e900ca2c943f640e9826203a485643ef808a05320d4c3ef0ac206a20c5d13b0376062c7ce43ef8352146c29a85e501ea245c07784d507de04cc51c85b90e421aec482828122c60c14808807923760802482c28724322b3405e8ab71b5a2412467d13b037608460c081fa835316cc077800104da03d426a85350ad6179425380ef03c23f0426683051f5221dc5388297187230dc6008c3f063608445a18097035121de7ce813303ea3ee446741e18bca129c2a480ef227606ec0c5801d02f63e7419f8a71052e30e461b8c3f18360dc40f047ed8b721c7c63f89a5135500062b484d50a6a000487580ef01ea34ec00d900f07321fb40df85e510ee221407782970b6609b426a8315064e2c9441490a91137130c4d548858fae04dc11b828502b607dc0a8487789aa0c7425247ed863a3f3a000c569000106be30f80ef204a20ec4428439120e14ec4808a63035d00061cc80010c3e03bc1bf853501ea1794812883b0b72221421c87290866241c371845d02da21dc0ca8ad9034e007419f8d2712022bb43f6487781de16cc136820103f601e489d8925035e3b6c53241af92022422000c5690a6a179407a88770a36000429d894b086606ba000c53501ea21dc28d85e50002226c48b4a3b83e20a4a48bca7124a5226e2d980ef09aa04cc1f78a9b0526069c0fb8045029a05d48ef40018b6603bc136853501ea07ec89d892510ee17942538549113629c414b8c2318020c9c0008b429137146c29a85e5073203bc26a83ef1f9a06ba1f7c30707dd21de43b889b034e0604772489ba376055c56c487781de07ec89d8ee48fdb03bc81285b90e3e31fc43b80e719021fb243bc0ef149a290c8a98a3d09b228ea3f6c9ef13a226fc7568a04828305043f641138282044c216858321c1044e0a0842e81eb179408980f502d717b48f4412783e63e72089c0ef01ea28e429a81131a76049c2f6816b0fae0a1c0b4887301de14d42dc871f18fe16cc1368d3b00360c2c26a90eb037e2b342e78fb315a612ac2548c048faf006c009813d202905ae43980ef1472135429a85ed0b721c7c63f85b304da0a5c69d801b061643ac0df801309862b342e790a90a3610cc569889302d615ac1ca90c282d734ec00984d521d6224c00d816b027e0cfc21844c381de288c27088c482d70e548e082e71b29049e0898fcf058614d469d801b002616cc077826d01ea28e40b5901101d204f4140815b024d05ae7e782c3147221dc430411381de03d451c889b0bda03d4754885d01de28e42dc871f18fe1f5c541851b0b9a39bc14384330986096c0898ff9122e05aa541c4d51625130e73784331506130a589cac5062a15aa3ebc5610fad2a0e12d891782823e9c21847d781ea21740778a390b721c7c36284d5158a0bec182831506360c3c3eb891702262c4c0b58141119e05a4539c25b0859233e26a88cf1f820a023ebc0f510ba21cc3eb828702d20584327860904b610e42168a828faf13540778ac5060a1f5c467d13b22aa06ea3ebc4d50b6603bc1368fc121c23e741408c451cc6055c5f98b2f092222e207ac5e50a6a233c69d85ed07fe034c3eb8237077203d466147d781de16cc138817909aa34ec0098b1100ca1f5c07a861c8faf03bc14b817906621f5c5e64a23944629ca6caccfd06d12c46875890f83763622467c53501de0ffc46780ef09aa0c1c2f6890f07df458c2d590e11f3a078c63d83ef02ca2c42562c6d9099a44ec7ce490f82f203bc2d9827114e20a5c5e687c709ce21a2467d025113720ec07785b90e3e31fc44d84e109b22b14467489b921e226a47fc3150581208e26c88228d971b2c47f43c98b1e0f22519c58b14652b9e88282eb05ee3ffa569cae708722b4a521c0ef148529360778a4b09b22932521ca4309b22902562cf7112cb14b407345358a6a2b1230fc9650c3d35be06c8932929704d478490be8a6b17b42f28d6f01b203bc26a85351df233446c48a390b721c7c63f894b135624f477589388987))) (q (q (ReplayFast.packedGroup 6 0x5ae05980010b1e16d438f8c7f13ae17942f68a051dd627c2059c001016605ac2d9858f0b6a1c843748e111c660b0c1ea85ed032a09cc0bc8ee917b20c9427a8329063221ac5f181ad03822f0247cc1d1225d05ae3e8816b016616cc13985ed0002163c2da87210dfa23bc483890111f22412483c7fd048a1fea482c9c5048a26ca47cc0010b1e16d439086e90dfa23bc71987290dc605bc7c8845d086623e2480c999048a265a47ccddd04b623e44d88d9f0bca26fa47cc3491a9a2f4c0ed8fa082d70fcc059c00111f205ac2c785b50e421ba471982c30bda16cc13981790f923ba443180df1eba2e1405e80fb02be05940b38d9301660a045eb899d086a267a360c6c1138123e62f680010b1e16d439086e91c220654000858f0b6a1c7c63f85b304e61f642f288f9120a24044018eeb101d241638f8c7f13aa266c4f08ed7244a40b2480c0df17360ca42b3922091f322dc4618eeb116523c67cc91f0839307247b88a1691df3794238862b11db065416187048d831bf40008de508e218ac7b58195058626bc38283c7133514be40389f31346411c0b78f910d82279a0d8c4750a5e06c2473c7051301238e6a9920f23e922560b7889491bf35bc42a48c7851e310244dc58d14a51bae2c886ea800b024c002489189e63f9a441c4f911cd0f3e2798d88815f0f3c0574877890a411242bc01b201d094e23e825290a701a45ad484f87623852422c3cd2011017e013805e90530cb48dc454f8412153a375c4e50dd5004603680108fdb13e48e247e581be1f544ee47d9a262486a3eac9af242227523e8c93f0e370f1c4994705a41641ec2b846cb93221b2c4c044bf8bce12fa365cf7923e11abe3ea816f112119ce43781f910e518c6502898b03f2280225fc9bb130207e44df43fb99f23fd4393418b851630f2010c07b0095000e06f89231961000625f800101de13541fd86af21d6101c0c5892708f23d8c5888e1919ea0b0c16e900f081a18c44e68003004118c64938f6309d222bc07784d5116e0e143188a391f9a327a318ce1908f216941878c7887f712fc00080ef09aa19cc35790eb0316249c2008e191ec62c4416182dd1c46179c8078631139a0fec4ee463181de28e427485b90e421c7c35d86c50c62231c3f288ef11f226e447846af8002251427488a08ce700043398926804333140104673897e03bc2d984d50ce63fc458884108ce700044ab885709d2210230fcd011542274a29ac8df09ce29ba295c2c31fd913ae5908d8d02da01e422d84331db5130e4da8e1313c912fe000922887c332cc6948e04873327dc40589dd02de116c90984331d8227aa1afc7290dc605bc4e39185136a01fc29d8d65074227921a5c0d913410bde28f8b0085c7120c18282d9077639a20fcc51f190107860739005141907563e18d550f7d072677180e6835f07e4042418b80022aca03bc1e30325014619789c280432b2c1e240038b1a163c51a40018bca0004010800315ce014441d40218bca000c29a84d50042000403b8d3b080e004c17582e307e601944274077800620ec00080518bda0fcc30f86cb120e182414d8cfa8043179442e85690a6a0e5407785b304da0e640008ab103c6008469d910505d6101c17b83f3027a39047b6817900ca33ac229913100ee3f345cc402180420e641bf80030002069c78983f300a100862b4802080a320ec30f89010d9614ac553402181de000c812839906fe000429a84d504020d7c25284071105000e29a867300023fc42f284a701de16cc1368003004229c414b80508043000c28d80010a6a3fc40e480ef00420fcc26a86730bca062c2b081af034e07540b08a9a835f3f840d741d5a392069c0fb9026835f17b451c85b304da005c176807900763c4c19f8b250b721c7c63f8b67190a23b2001c1c90002008429a86730b6603bc1368ff10bca06bc53882970005072600080210a6a19cc2d980ef04da3fc42f284a7069629c414b81c900a3158402841c981de14d426a86730bca0004010834b052e16cc1368ff114e22fb461c84a70a9230fc0f084cd180207242758e5109223384619860b062607545a141e181de14d43398001004216cc1368ff12276482c0f0434b89aa06bc2b090f703f601e40f1902318ea0c1416d83d3080e0f820d7c4d50ad61f2c0c584cd060a21da028cc390a92308c4678a3b013a30040bd82050985000e61c84d50a9215ac6c58c3f19fa07cc668837116ca306c60080670122083402880030d5e2d0c1a3834f06960c4c7d48c64824f0b941b4402190ba14d407784d5035e00846688127097e3f02010c1af0ac2008225fc561035d008600084d501de1f2c01081a91a3d008633984d50a6a03bc00081af0f9617b42d9826d1fe215240f084cd1f3a3ea40fa81e3004203d463a87d7027a101c0b2806501762cbc1e88b671089008601082ed080e0c6c0bc8b2f0f8e2f4c5ea8b230e362f3a0d7c5350ce600047f885e501de233c0d784bf05ca347c203825b0e0a456c1e944bf89aa15ac28d85ed097e3e8c8e444bf9d7a16cc077826d09aa00ec0228f1307e6101c59284be835f03bc29a867309aa15ac46780010bda16cc13685e5040224943e883f31a3e01f40d747d18a36020c01b85b301de09b400982ed007e0fcc2038d93097f28e442981790f8e03ec58b84be8f97160c2be8e491f81) (ReplayFast.packedGroup 6 0x187c1e18d3b086a04dc05e83df046e036c05d405189f2163c00085b70e421aec36581950e360b0c7a880508e3713e42c780010b6e1c9c3348fcf188e364459c8c5706920cbc4f189e7116a111c63746cb894a4354161805198ae187c02846c190ae34ec46f469b86fe416a261c86f10ce217c16ac3850d350b2631883870002000c07e82d510d2163c2db87210dfa11c43158de51aaa00d42c785b70e421aec38f88610e8a0b2443142d585aa0e1c4eb89c713e2163c00085b70e421aec6d680bd073e1ca437186cf069626842758f8109850b561c3858f000216dc39086fd0d761c7c00180fd08e218ac6f28d55058600d40ca86c10d961f4416a8705120a1a6c1c289ad0eca0b261cf82c91b5a1c942fc46cb870e163c00085b70e42000c07e86c11bca0654315803505861bf46aa84710e3e31fc35d87d10e0a241477586cb073e09141648dad0bf21d9439246cb8bca274234dc447123519ce0ca88f08c631034001452f886a1a321c3c407000507e627c91c083c30b2c6d040b3833a128a001c00301cd015e2b98f7e8007000c3fb8057000624c202bc0570006216a02bc0570006000405981f9070e16cc29789911302238c0f0898c8a5f16ec39486e3131248444c841f98166000400181f9070f179c4558991132a090610d905483f300042dd87290dc622ac4c4899102de416c8c2837f1fae260205fc3951ef502ce2d98057000209cc001897f0fde240202bc0010006015c45580b30002264410d90550bce2652059c5bb0e521b8c39086e91312262c4c8816f08e2378c7199185032a0b0c36540578006000402b898b0b761c8437e86e908e2378c7198983032a0b0c7b588e680af000400185bb0e521b8c2f685e5000226244ca816f0b12367c4bf89871cbe227a001c00310aa00040598057000602fc31885b304e607e42c785b50e4e1bdc2d9884320ee078443541f98b1e16d439386f70782122c7f882eb03f241dc43541f982f21f1c5ec8bcf06520c641928b2317a22f5401482a51cce01720d8c479230d02fe059886f0007015c0008003017e06c43fa41c986520c6418f8b3d184e459461241b183f2163c2da87270dee16cc0d8907720b607240eec5e7101d07260ee837f1ef607240f0c399082107761bf8ff11fae072641b8385102d06c60fc858f0b6a1c9c30187f30bce1fac90f837f070a3dec3f140bf800602cc4054003817e000c0d881f90bce25220d8c00303f202fc0ee80570002163c2da87270c061bdc2f388c3043641dc2aa851b0002163c2da871f0d8a31fc0f0839913a2278406f89ab1d560bec2798ac4800702cc4a280bf00ae02cc2f380010b1e16d438f86c50cf231fc0e48a1708f23b5c64084330a36000c1cc89dc80070a2c06f89b90006269c12089eb05f606ac7e140bf83ba0004059805711be02fc2c785b50e521b8c39386030dee06c410d907720b6155428d91e906fe3dec44889f3070a26da0d8c8b702de11748c2837f1ef622ba05fc58f0b6a1ca437187270dee1c8436789cd13ee1dec3bc816f117a1174219836f134e0dfc8f48ddd13d640e466382c3017e37344dd8387206a04ac1cc864d141206c404444bf844647c21ccc4f316210776000858f0b6a015c1cc81dd097e1c9c37b90770e3e31fc2f38ff103c112fe1cc8057016600042c785b50e3e31fc2f38ff1039107760ee839980ae00042c785b50e521b8c38f86c50e4e1bdc1cc800111be19cc83b905b06fe12fc2c783f31fe214bc3ea467391be22dc456816f22da220a1ccc0b30002163c2da87290dc60fcc1cc44bf85e2373202bc4bf00ae02cc318c5e70ce5148642b813b20bd12fe0598057097e179c31844bf8002163c2da872100ae02cc37e852105aa07e438d88ef0002163c059869b048a12fa34dc5e713a10b562da87210dfa251416a89cc8a43100402b41dd816622fc0fc85e71185015e0ee87c90b66000413980b303ba1a6c0bc88690b1e16d439386030e421bf437485b31c6635547748bd909fa0ca418c886f094e2c8c5e8821b00ae1554290837a8d3705e43e38bd909fa0ca4192831f0632129c5918bd5179e46445e8435f969e2e6c0808b8283bb02cc0ee80010b1e16d439086fd0fc2000446f880b100a200c477905b070a1fea0eec9170b6602cc000858f0b6a1c9c301827311be077434d821b03f2416c2aa851b23d21f941af89f08fcb16d439586870e421bf4477890502de0e147c882a1137e10cc6a4469b8002163c2da87210dfa273450082d5848a23bc4dd41dd8b1e16d439486e30e4e180c37b87210dfa1ba41e083f30fb20e6410d905b20ee15541bf85211fae1f945cd831f06320ca45c98b95163200a438c82a50d2a1a6c33b82d105aa0d24708819703ba35321ccc399134d245e05980010b1e16d439486e30e421bf400088df116e22fc45c816f11de220e8c288ae816717b44418001016613e42d9890984e605e47748bd8910717b44414907819a031c6b3488391be16cc0598907000209cc480888304e6179427c8d3b052e10445888ebb047e02a490d488389f2220c69d82eb21d6067c915490781661fbc2d9800104e602cc480cef921ce06fc24584f9094a2fd4442cc0d06420c745a7819918b51fbe4428d3a82d7373486b90aa816702cc43480b30002163c2da871f18fe05ac2f285ed140a27c476b87ef1341)) (q (ReplayFast.packedGroup 6 0x8bc09b80c501d6321c05d4abb845e2aea561c14f02aa04dc03c8d66957725242dd871f18fe1c8437e89431b822502559c31f1ab9194628d910c81e3217455d8ab301e22994436865110d5297e2d489b9845e0a4491a89b9161d03c652f80f0957f09d45534ab788f6392c28c4a438b520a4485c8fde81e3218407889a514862acc2dd87210e4e1aec37e860310c62a84073885f10d644a44374ab38bca2aea078ca65134a03c4521886d10ba21ac2dd87210e3e1bf463f8ab30ca33f7c0ed8d5310dd03c607890e710aa290c0de85b304ea29942d78651045e098c07b8d3a8ca32dc43288d45094519460de85af154e059432840f194ca26945218ab710ba0a440784abb94ca290c4d28ab78b761c8438f86fd18fe2ace436887310ba1ae44354ab183c64284537847d09452a9e2bf8ca4954b128c18f849e953303340bf4a8b9f6e10ba541c2311ebd29b6536849e94e3059c7514a6f85de0b7485044b588f612d48f64a67803e0f4468e4a4d8e421aec6338a4d143e298a483c4a3120e43ea532ca3b0005298e54589cc94bf0bac8c74a1f8e4e180c39086a9143d294e12d9178949b26b468089b0948f079c7be4a43a31e215442e8a3da2e2010c5f24a3b9aba0c7c8c745ab8b563cda51acbed180207146114a1f8e022d541968a1e944737f484e44b5896a2a4c6bd4a1f8a3635ea4dccdfd1d9d269626a8d5d0001263e0328b2e931b14dc79a914f22762a4c266497d89f21292454c97d115125ee6b38da4832716140c98c7492af13d42b5494b8bb2227a0d7c041035d249628e8923865e3d2a48bc53d121f44ec83a490d867244cc216857f0bb239b2482c4d51a2a0002481ce4506cd240637d90648103005404048ef8fc6007a476c2cb19110bb61768d9291cf145428b84870679238e8b8803f17c91f8e44987e28fd712ec3f5801e91a705840b4842a915f007c19d91c6913f12ec8ce801e913311bc259419b8aa60dfc0cd48979492137452348858a6e220e240903c907f05bc44b483d872a049a41bc2c311e120c628d8e34904f224c21547f385b20cdc1c983608fe304ec1dd833b085d1c6e38d8abb157d1fbe26b86ec8fd735043a247e5943e299a38dcac31e2a2b02365c71b0d951f8e19d82c08fab0adc8ec47d189ae20fa3bccd0315dd1d962be858302d248723a2c3370a311c965a78bd902062e6a38dcad315e210d457046cb95a62bea360caa515fa2bcc21a8ae286130c248b1469b89020ede62483b7003d099e23c82668c3f1fc430f88d2895744ec8e19114895312a425584ad18a112a660284a9181d19ce62d8c47069e2db2336c5450a29197625d85148c6f209c418843f107918d60f98a948c6315fc2bd8a988a0331b4610850118d5187e06f89028b3323ac197890c8a57396c82344eb98a2303c2568c6287ef06f4131438785e23ffa134c97b0b6d066e37486fd1c66414483241999b923a84730400fa256482a001c00f131e18c400140638cce0d82001c19b0006018c007800111be26240cc885b12fe260c1348f83130d066642d80bf0331000e001800f00c60e1c0cd43df87be43ea1c3c2f110b6237c065857121c6364c1a2419b80c6003c00085bb0e421bf4374898b11be11c47198e1105860654382885a80c7003c4c4885b0002003c2dd87290dc61c8436786bb11be0e1c1fb800301fa16cc031897f1302260c275819b130d018e46f80bd12fe260c6d68cb3130a018c4c343f7801e216c007800107ee262c4c1920913010fde007800300020fdc06589310a5626144c48981132225fc76983851942261a295c00307ee003c00085e5147226144c4899508762c2a007c00f01cd130e74282f122de0f7e0cf8cea87870e846598d0105ab02f429542c9858619ca162c4710c5623b4708422b89e6243a106c4750a5a16620cdccb31a0240d401980a311320302007c00f07fe000a031c857206234ec2f7404b80c6012a028cd5520ca3534106866c801f000c20682c900020144007819b0b1e16dc39386f710de3d8c43590771085066e0078051070e0b2400088df033306644718f631ef61a6c45d419993ee27744e6839f1f01003e028858f0002130c46f8051070e0b242c780010b6e1c8435d800301fa16cc13683c307be2a841618e190b1e0f0c2db87210d760f7c6d680bd15421ca437187270cd2003c0ca819913ee269c50488bf09d631bc4f5829f225906662c785b70e4e1bdc115819b08ea0662115c9b720ee22ba0cdc5b70e4e180c39086fd211a066616a89f2801f163c1e185b70e421aec1ef8aa10586128c2bf8579223a128c23684a509160c94194800f168a2fbc60181991885003e2c783c3091616dc39486e30e42003c0cd89d505aa26ba0cdc6bb0b1e0e7c6d68717006608ac11480c10c6e18d432e861103362cac5f8809700b5003e35d858f0ef227dc4ee877b134e26ec50488bf073e36b416281ad0e2e02f45998c09045608a42758349001e37d44f543df93aa26bc16a89dc878727144d682d51399014646f82c909f2014400085b321d609b41e183df1f9e1794187887323e6362a1efc5b304da06fc4218e1b10d50f0e27c848b1df22fd425281bf11090146164805123b60e540fc847f1df63dec0d0405185920e1c360858f000216dc38f86c50e421aec2d988df04da01444d989ad135e26c44cb863d1b5a) (ReplayFast.packedGroup 6 0x5bc4024c1b893a127c024868097e70b8417a8c1097df247427e8bea958704ec1428ac31a492fb62d68f3519222efa5f1ced523363d2a5e9cccf219d2f0e8d3884e868739141a148e382ba238a5d7c0cd20920f4a3eac0cf1b250b063ea833705810bb606682ec972b160c8674a7182be29c2477cd93019a031c25d88ee96cf3c448d04b37866e15c2596c3af233d05160a28b00953333bc8d04a2f845e0a446ad40ed81da03624abd13f10063b0c3fd4199845e066248fcf3b01cd1a6e0f28b3887730ee46f942e983c6409a0cdc079153105ae03e82e91c59023e28f819a80ef000c124808f00ee01fc0b591350ac246dc2c08d5e82d7023c1ca85b304da01dc04782490bca000c24589570bda15848a08567165a01fc074883d02d6069c85a862d00ca02b40548b2f145e247c34d8410945f16cc1368297047e22aa4abc07f23e21ad48e44077811e0e5404780770006135448f8537043e15aa03bc08f0bda01da076cfe1172a2b2a03bc0770492000c04780e9043e03b429b89568d630cdc91b40ed8916068c2d9826d0382019410f86b080ef0924001808f1266179407680e900ed03b6240853702ea2d9a03bc249080e122c0d1800300ee2cdc0769011038228ba03bc24900062bbc2d98edf04da16ec390808f08a63f3462f893d1f22159c0b68c2b053a01da5cac2df066e0d8235ac07b1dc103a603d8e7a811f092404784bf01d22e54234807f08022b5a047c0e9080203a435a8469011d1ad61c980e8811f2c4c24581a30b662e54139822501d209241a3808f063e1ad403d8e2c811f115404746b581d2092400187f3172a089418f83291c5a24cc56592190916068c2d9827320ba00640dd86b199062282047cc2d17b2316c5fa8461013a317c1b7838d0d621ad430c8659011e05cc5b6829d1a5a30f40b28724972b10340744af183ca482a48bc137050903a62d9848b1b6a03a2486c337003d03a600182490b66122c0748af1097e2b9c75e807f04de0d1c48683c107e60b942f78dcd172a14f448b8ee4972b13f41858b6d188e313c19382a5169e2c2e0458690921b37440bf46a586721a946b185ef121a47942ec813903ca227a578c5b301d209bc001848b0bde2bc427e84810a7a45742d2913b16412bc61128b9481d3101c07445d1863a42aa074c5b30b7603a400185d115e247fc2f74af18e4e180c39080030492122c4d389991b3a0b0c47882231c4a42c40f280c9034d17462d9824901d201fc13680fd068e122c27e8b6d0ba234bc5a745d1823a04846db40e9880e000c0748aef126503a64998baf0006120412485bb0e421aec49e893702ea0ffc0998b0b0ba2053c57880bd0a3614f40748d2319992ebe24582250b6609b427e8b95985a228410d894496cf17445858af096b704ec48643cb859638c41e54b39a1463cfa59bc33705b2121c1814b2189a60c642654b138b66122c6da4b119966274a585c137018a053a3eac3050fa92bf605590a495f72b9c3ba4af3863e0c946e64af19d3214540f4801e8ba303242e84aef8672044a576c0a920bd2b9e00e8f2095972b2c85048dd91ba2a72570d15d227627fa569c74520223e72568c1e71d2e2f943a2807d202245dc80e4acf86720ed469281631af12b2e0f4901c958b10cc8f54ac3865a3f1255fc481157b14f48ae830722763d4a55dc07d05d238ba552c51b222519468a986511c5129be19c91951fa615fc9034a4d9cda35e428d90ae910f10ec44348dda4122af2124c24900051cce27488dc859b0b340258868859b217c53780ef10ba08bc124886d08e22a94431858d15622aec433862b0b6a0b3439087290e661b3c37e86e310e63f8c7ef812903b634142848a4d17863ba422e47338e3e31fc39086fd08763f243998cab17860a1c6de8d4c957703bc558840110c12ace21f906e956316341224aa594de03bc90483f310c12a0e2408e6094df217c001885510ba3a5c0f385a1042a21841658e3d10d6457483a91b110e6146c4378589220129962098a92949b101c4304a438c063caa44bc0ef112d140e39087270dfa180c2814a3b93a248244df4a2f8912475247dc01311f526962428a82910b13d4442489b87aa226a3a2c4870e89244e17889128a7308cc29c4845818e21121bec21306f90c8e1918ad0920f16a491948e382ae3a8a2d0c1e722e228f447180171b26099c2c08f9b1afd099e19e919481e7163c51740f18a3e140a03bc6cf0d7639dc4b185a11275012e77780f100960bac483404b81e6099c0258077094611fc8c78a4c80ef299402580f304ce269403b85bb1476290c552847f149b07c484e4a4385de0b7416185a908f630442c28a231f62224c526404b81e2099c53285b314760a447ef8ab105de012c13a8a42947716cc03b85ef01e701dc07882671a763eac53285b30b0215fc0798579157e03dc208426780ee099c8c788de84cf01dc55988de81d703dc8e940778bce17b40788a650b6601dc07584a30b0215e4511826704ea433a133c4a30b0215fc0258d6701e70314863404b80f2032402540eb8b662994177840d063e127c6b3849f0af203cc55f4077926617b451d80f114ca26942d98abb01d601dc251817784ea099a03bc5ed01e228ec53289a5157601dc00c828f14dd03ae0bb80eb00ee128c6b380c9158501de11782ef1c46359c511807681d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c4146cd510d29063e02a816d19f604145bb91d10152024c02680fd02ca057c5d0828d226214cc6338c0507aa01a4600803f001a063c00f82a305fe1a5c676820717f607d410f400d980a2fe466e8adf001a3a52146c15f174201a40b28c01007e302c11d822f0462304407c82a3104e35bc5fc820f025a298420a8c07056e30146338dfe825b01a421e8069025a0a3432684429adf30040f581f5053a2fea6a8c61900e112861a784a10e69353618d8c049a9304bc0528b889a8b43c45d04d418e0e2cca692c3e51a4a3012693c36b180d34961ea83e7000a2e22642c371190934768f78c02993332644fa431386262cca0e5c1cb13d1340e18d8b32822b04545c44cfb82ce4742677cfd503752f8e238807f1c560dfc5f14cc7867239b42bf8cfb22652cde29f8c6295e304ec0f38cc692f703bc73b489595de0362425c495032a12fa3edc19d033e25ea251d04909451a6e10081fb00f21a6a2a0c0790401142e2a0884a85c322543ed427d817e427c6778b371b6e488c0558af100fe340c60e82e123ce15c4722827d0a15340e8f880bf044533be2bc8cef1e1d33ee0b1842899df02fc84f8b371b6e488c0558af100fe307417091e70ae2142c59b813324452cde67782e715e63452578cb3708f63c1c60e8af1003d2cde1708b3699df02fc6778cfb15e6094a67dcd0319f60d12681cc1d097d33ee0ae90a299df0b9c2b84cc7a1263b1a55bc4f923ba2adc68a46b59d7a15842b486b5242922be13a8b948287050c4574cc389f23102655c5930a3e3fba510ca7500ee2882652cf6322bd0b561d08c7d0e421aec3678dad05aa2a82389c43b0e25327e153834d1ba639fc0394c918b163adc6b64c89802a452a642c54b071d07be0f78faa83432b640d04c35819a31d2611d10508212ff6000867e86130c241db4b53865a146c6bd80e685eb0bd48c7902a9687146c6324a4795ce0cf251ec47b1d8a079c8c78a47102628f23e9cae704cd092e0008ef2810b000482a4049849609ba005c16304b5001e79e833d1e7a002c3e9856b1c860cfc24f8537199e179400587d30ad63cf488585e91c86127424f8049203a0214136800706422c9446240079846300461c8c3d061e0c84102809d186a2d0c1b68006810b2d4c00587d30ad6390c24f849d00923cf42f4910b0bca2ff480e833f010a09d46eb4bfd893e012479e8c11067e127c024901d010a15ec86540858856057442e8151093602125a9c00b0fa615ac79e8e43093e12740b1910b009240745a990a310b92d4e24f8c1d12651f4e5a987d31e7a2ff409d8de9067e11ec2b08514983b067c0ce801e97fb2d4c79e821f033e45d442e426b84d6168c13a4b539e7a357419f47d396a61f4c24f4b5388f639023efcb431802073c61e47d38ac23cf419f847b1a2a145402490151bd11f3658b87d30f9e1f7c0a287cc8017002c18e8d14967f16140c380b72245002e19f800b1f2d2cd60498060839b2d4c0e681d7039e2ff20e6cb3f039a2cd25dfcd9108fa11ec19f498d813605ca47cc05300da0dcc676484d840a071473e403982aa054405580388ce705bc49e453387d203ea11fc19909aa000407784811e6a453c29b823f177e13240c482b70a6601dc8d94533875e48ec00f830f109908fe0cc80010a6e3cd42bd857d047e03340638533232e227c0f289328a67066400084d501de01dc4c6423f8332000426a80ef0af60f4c29b8f35061e44ec2664199847e000c2d684070bca066411f85b30b761c84374820305860f4c6c983ad0bda114c13a84f51f9a317a101ce3301cd06661e880c7019a08fc00183cd03322024299801f09ea400a0ccc23f0006033406383cd033216cc0658275091619cc00e8ae703e2032c066854900ca158427a8b4f188e30745fa8c2d0052080c47c4673879a03342998e60847f120479a823f0b5a19cc0f4822f0b0a0acc63a8779072a03a2339c23f229e19cc642833b0ef1321633985ad090248f415987788ce713d43394b499f1a2a0a339d14f066e120429b8bed10ee066c12c423f89ea179479a85370b6644ec03b8bbf099a3f04772898d0af615ac1768407232e29c46f68273052e08fc187867313012c6e5a48b4d082a2c6a3bcc4f5236616b44c640098ef2002456e41ef834617b40f7818309f2354468a41ef81b207ba512caef14492a6654c8f468fdf35fc2c091948d930b2c2728ed48c7714743f743dd88f6476c7b191d885fb0e7c2c8843b1602051465387370e721cf435d86c90dc636b41ee845b006618a417e863a97ef10ec1cf8bf695a711ec0f38f0715a531e62f2839a98df120428a81f303452cc6390871f0d9e31fc32848e186d60d2438440119c8e00421bcc6390d260f641bc8b311d191de60048778918b231447048fd98de2292466c8cd01be23f2637c21b12d131b60ac815b234531ae0268053168d2d16595849116892e562bd8b9498cf30141bc8c0a98cb03bc33f4c5590de21cc291886a954f15e45534c5183c62692622c5a90bdd310e111820098830bac80d48878872221a075c5af182203ac00f40b388fe02ca61fc57f1e0a31d260acc150b090ee611983b886c7333c6ae41f989f20e547b182e703f2476c1298d470afe15e46b390f506c519b623d866c8d1b0b0c3464c3788b2369c7a34c338b4600640de89ca985710cc8518fcc9843) (ReplayFast.packedGroup 6 0x302c1b8836b181e301c0b482bb056e300411e82430bea05ec00f804501922f840978e9a84870aa4155857680e70034416860b0c7209943088659051230044c6845702d2302a002c047023a2ccc08d8bc102222e24604809b000a0f646058073063e058c5d080610c96373a030cb33001a183c0304073808e04445c4811b1782302408e8b33000a0f64605836d05f6026c0068c03065600a441682a50cea1354305860d0c1e18e4039810d82c62e82039c00507ae0f6c026809b00d2029413285f5045211dc38b86a10cf645ec12140479812011c18b8073021904be1a3834f236a2d7a086c03b01a501ce0068073180620b430a86b70c22196430586470c7201545e0809b007602f46988b5f02922e84034817308ae302c692816708222e242f480e5228e0a8c40e8e57195d01ce5e0807300ea2e22039c30f180a0c84599831f013600ec006800507aa0f642088c0b0bc601cc308806193ea01845af8b2519fa2cba039c453082600ec326914715fa2e82023cc09007600341f18c03008e0c841878b33180a01cc0ae80d1021a302c04f8b8907b2393c746407398122ccc04b800d0296051c5af8ba1004627d4305860d0c8e18640398dd5068e301c8f7809f228a04ba1f1c3e302322cca1f1c03b01a600340a58d3116bd0a8e04d800d16660134416860b0c2219640b983830d3e08641f44257902a206c26c8816807700ec60483c107a20f34601840707e6095c1a382a3062f33a459942d789b21f42151c00d012e00a4416860d0c2a19dc35b91fd05a20b5c60282a3054e0c646038c0d0cce32142488c0f17c20aec260877484af0f44601803b18120f040068317180a0a941f183eb166600a412b882c87d7101c67443e387a2300c203834f16be276c01f91b5178205245d083e300ca2cca1f1c09b001a20b430586110c8e19640b984571816059c6e78b88862f101420383d118060f04006831b06322ccc6068097005220b4305860d0c2a191c33b86b7062e0d3c1a48b5f180e46d4549814908262e8475181671a910c5e006881b05ae321400084d909c6303c40b85371031095e634860c80bf301418b8b328077017c01d83cd080e0fcc63c83e32492358a02fc3d1180600ec1e0800d07360c9c20383f3064a0c542028b33177e303460282a500be2f841f5833d067e3a4412b85e5079a00345388b8907b2302c0b48c0104ba16c43ba87d706610fae1938b33001a0f041e88c0300760c946068315180a0a9402f8be1008a0e6c5df873087c70034229881f18150a360008a0a84bf03945d041cb925e27d201dc3470076072c5e04257904a208c41541cb87820c9c1e88b331806024c014800d062a016c602860d0cee47f201dc347078200341728c0302b22e2419383151666301401491fd0d160de40c7400d84be2d7c12b8b33004600ec604800d17820c9418a831d03961524146856302b62fec5928c01040e44ba146cc03180a303412f8b5f04ae2ccc011808b181e0a3485b41cb80763024192800d1782119c12f8b5f04ae2ccc1f181cb07d3088c5fd43e384be2d7c12b8b330046022c01d8c090c1a1864039834707350df608c8bc084af00ec12b425f8d062ccc01d8c09001a2f0407e8159171204042358b7680770df401d80fd1a5a00345e081591712097c07e8b3302022ddc1c7c40101a50df60068bc101fa05e412fc03b001a2f040a58b7704be0fa4599425f8d0600ea01ec20f0c4d00ee01d8c03061e00ec601831f16be00345e0815d1816097c5c4815b180200f4027809100ce30348488c0f0952152c1be425f801a05645e0403d96be03f401d8c03007a2ccc0118bfb01220c7c68381ca80eb02a48f7403b96be00ec0068bc104be0d3c04887350c421adc1c78549044500ee01d8b3316be01d4347803b16662d7c1f18075869e186c03a43e397f62ccc026834f005e019c34b860f13d2072c69f81d107c60a941b68301141e0b4c2cb846f1b561bcc2a7889887d3040417f43e38632301201dcb5f19ca00ec5f08329181a12446a6834f005e00345e082a505a61a2c0ae86931816283c1ec82ff82b22e2212fc36f031f0574605400d81fa0034599818f171203fc6748b7684af0c9c604418f801a2ccc07e812d8642300c0b38c0b064e0c6c6048c670136115c250802d9a5a2d7a006c16d01fa015408291d116ee02a467d8c0b005a00341f4853302be493c5d0871d0cce300c6038315082a188c604400d805a01540b68cfb181604145bb91d10152024c07e8c05025a2e8400680d307820f447518c0300520a9406791a7007e2d7c64f8691180e0d1c19e400d82ca2e8460580a9012647bc6018029001a03ec8f08dd704be42fc2d1818f1f0e41742088b5f1c5a327c19e8c06831f302c2008fcc801b300c6008ba118ce3014054804d07aa0f8c1f582ff16be00fc00692011bf24622096c05502da057c8e8402d80aa05b467d8c0b020a2ddc8e880a9012603f42c1857d0b02063c5af8023088608ec12b822f046230048f78c03005a3014633812d087b057c5d0412d8046302c0498c9f180e30040118c0b009a10f432f8bf9041e04b232fc067231a303c03882130cbd00b605483e902be2e8464f8c07056e199c3ba8b2117c246340168bf88887063c5af805502da33ec0828b7723a202a404980fd226214cc1ea8c0518ce10f668e82ff8046)) (q (ReplayFast.packedGroup 6 0x301c01d8c05055a0dcc006845508be102c2068c0901360d24023838d16661acc19486970d1e303438c82d3094e122c16b839704ad00de0178b77063a0c8418f8c090136018432580368057300c01583271666059c08d8b888057300c0168c07007630141568373001a302404d834900560ca4599882d0cea182c30a86890d6e3a7c19991cd0826147422985d9181d00ae6018c05181a04340168c0718120d2404d802f16ee00cc156837300a601b400680a300562d7c0328dcb00862fec5f0816919b21244600868b0d4633742f884ff17f205ec0fa81ec80cb028c01986b30c660302021c02d180e0d248e68dcb0a9208845fd403b805e2ddc006830f18060c54604831b166620b43058647006f058c6948ba0805b00dc5af802b062a00dc5af802d178200bc5bb802b0086300c019800d00760d1c04c4037806e0d6c604808d010230140168bc1006e0d6c604809b005e2ddc1f2816306360c643338ba1166643c42098a9100ca11544ff8452810300b45e0803706b6302404d802f16ee014c1b680c3174201a404080890c9a34a2040c0c9014205a46008213041e081c6078bfb0a1e07d404081ec819300bc016814f0187058c050c03706b63024046c02d011a2f0202fcc971a3100de0508b33006e017c016802f02c6053a050c05f005a2f040178b7702c618945d0405f805a2f0402f8c09011b026c0068c0b08ae05cc0218c03001a195c307882d16663534329800d0086300c32b860f105a2ccc34b8c0b005a2f04507807306f2020e0968b8880bf00b45e08315007500b60168315180a010c601802f16ee00340ae815702b2302c6338ba117120f6405180831d1900b60218c03001a30240168b33009a025c416860b0c8e017c0468c05056e05740ab815b18162e84600836f20ce084c1078c0f0a1e3422046c2ff00be00340218c03005a2ccc416860b0c723a340c7405f805e2ddc05082fe805b0484016802f00862ddc01583271666300c019800d00be0d1c04640838c821a746784043808603245af4043856200bc5bb800d06ba010c1908b33004a0c74604809700b6183466b808305f20f0406b80c281070c7c1ae8dfb21d6464c02180831c9a428c09c802f09a1043e808828480cb00bc5bb806502c619545d086491a5103960178b7702b2057c6a28bc0805703246048c030e6a186c319800d005e2ddc01580c1005e2ddc06bc0a1014610f45c440c9864200346a0408d966600346018d3118120c54233839b180a0c9415289f5181a182c3498dc30abe303a01dc0d1011a301404980c90c1618443498659063a300c06b839b064a303485b8c0f0ac62fec14e803a81af003422a81728193024c0178b77004a003402d408d864e2ccc049802f16ee00945d0800d00b6183c0178b770c9634a2039c3d902290196006815d02e62f02023c82d1a2e238201dc161180100be002802f081a0e3a017c00508aa00340178b5f007e052c5e0803b180601cc604809b02e6195c307882d16660474032403b800a11940178b5f02962f040a48ba100d2001422a800d1812026c0b986570cb6183c35b8047180a014c1b6872f06422ccc59a914d00760e4410b8be1035e2fea023c313005e2d7c0a58bc1000a11540068c09013605cc32d86b70cae183c02a8b35229a2f8401d81af06222c9201dc34706ba349c1c6402f800a11540178b330076011c5e0407388ca001201dc02f028e2e8417f803b1666003430589f48077191c6e7402f805e0c84601402f805e022c046837d166500be0028455005e0c9c18d8c09180a0db4250402f88aa00345998d311812119c64c8bc0800b003400280c9180601cc01d834706b62d7c017809981a2017e4fa808b1a3500ee002839b00762d7c00683271a8100ee2a4803b000a0324601814b02922f042b28569174230342af8bfb00d2303c04c8209043a17f402f403b80e6001401d835b236900ee002803b01a30c9c599403b96be001401d80d10aca0e6a068c00d021d00ee5af80050192300c01d80e501a20034064800500e6035c1ca8bbf1d7903960558ba1001a27d4305863901522e2407283d5003630343498055000a01cc0648c03164a2cbc0e58395177e158c19f8c0f18de42dc3338c048397003400280d7821e0e6a01dc0550076072c06b8b2e839700140648c030076035c068cc0d16be00345f0849101a2043e1a38d2e81a30e6c166854909d901ce0648c03000a00ec60380730152043c59983250222303411e80d1007e01140e58b5e847b03246018073021e2ccc0148c07001a08f45af89f501160d3468d423d80e604440b38c0b180e001418a8c0506e60c94606810f16660324601800d029605245e08ba1085a024c20a86750fd212a426f8b250ac620ca039c005064a2e240398c0683972f845978491160901ce0648c03000a00341938315166630141b9823d0396446441c8b5f0d322c94597863f00e6339a11ec005062a30141938b330192300c1ec8c0b023604be0ae8bc0823700340498d130c16191c0b18dcf1741032618e800480e7052412f4047801a27d430886590dc10016604804707fe046c08e811117822ccc5c48005180a0c3c18c8c03181a0324605816300e62e82064c00d105a184432c809b08ae05ca039c00d105a183433b860b0c7200a4602804d013601a405280e504ca166c0398d330d3e) (ReplayFast.packedGroup 6 0x37671d804a81a3251405380d109fe00042dd87210d9e000c11789f7013227ac06189cd10de440c13e8a171376413c7f140d1813227ac06189450bce285c27f8003045e000467c8fc913ba1c7c63f87210dfa37044378a0904fa11e4624866f183a012a04cc0d10186026402589a7128a035e23d9195033a067c8b9833b003d026604c80d106720f7406140d1934e21bc067c003051e39d2061c0d11402030c4ee80a7139a31f439086bb1f5e26ec03b80ef019e2bbc4d340d19402030c4ee80a7139a31f439086bb1f5e26ec4f5894505aa21ba061c0c307f227da061c0c3140241f422a85b3019e17bc05389cd20fa48244dd8a091ada1c8436786bb089a298c16180d11289030e06184d5000203bc44189910a3614f46408a168187029c4e68a01241216ec4dd87210d76033c24080d70586298c1da91e30185035e06780a7139a28042dd87210d9e1aec2d9920913760084068c86f078601fc71789ea819f029c4e68a010b761c8437e86e9241226ec07384711c2238cc0ca82c310de1c144a240c987422cc2061ca4d142d029e053886e8183101c3ea40a7814e0fcc4ee40a7880227dc63e87290dc6101c405816f2426116c4f58433075e35cc4d340a381ce000431540a18b1a0bc44828ca11dee0dfc1968ca2813321bc4d380a10132179c4fb92171fc627ac09483f30459028605087210b7631dc07789908143273405089eb10de1aec36783c31289028643780a100062d6c4d340a190de485c4d3409990de01dc500809784fa251204ac5e51015024e01f80ab0292033a046c1ad0019021e87f880080cb0a1c14580648107203433f9085050e01963fb90fd0ff100463fc805f0006039c0328ef9100a00042d9827517ea11c42f2880f19f21c8437e871f18fe020428d88770b1218ac3f081970e7e020c1438e77086606d462b8eaf00762ecc4148011073a029c2fc40838b5a383a040caeb0a0a0a1c3fc81db1b71019602f80e7032a01944028471049601ce2f2880e80cb16cc02f800104ea1f8400185ad0bca203c67c87270e3e19a463f80650a362bac1438e0f0ff101967e78479032a16b426484cb0356076410a830d0ad5018600383bd11a5017e3fa91b10ff1017610d87e080b7162c13484b2804f02546e280270e2900ae015892880b3147410d86f0808f057c0b3904d085500860108945127e251c6da81a3044a228402380fd04362f9c5f78beb04da08ec6f18eb30ada11cc0928de11d2601645944047928a008445081a3044a09d410d8be680432514010821b11410086010893907f224f43ac8947127e25146da85bb0e4e180c7ac872b0d0e3acc112838b07fe0fcc13a87f5126e30b40b7817109fa0c6415084a7184e084c1bd4021928e36d44a2893f0b1a246c74983710b6e1c84112802104ea1fd461684fd06520c7c18c84a7167a30946138c6b004e123c15283010d2a1a7430a805d032e1d642fa80dd07522e3438b815f014e2eaa010cdb5128e16342db87210d76008420380bd1b5a24da010cdb5128e251449f891b0346089401084fd17de30b4023826c8043246c749837101fa068c253805b004209b40e48c2c8043246c0108c2d008f04945be8c2d047603f45a08097229a011c3058b8f0c7218a40918bca80430ca448d8e9306e2017c17d85ad094e16dc393860306fe146c07e81a3081a072418f893d1e56237c24084d3049a2154499893500421ac4565405f8b6e1c7c36284a701fa103420381c9063224f40918bc9126e115c884405b8b6e1c8437480fd17ce2fac24c8c8f04da11cc11d8059024a2ca202cc4a706e2025c33a882d17d2182c25c8ce1036e2f7a023c23b04a2093c5ff8059186100f601e8a0a805f03e401785af238a098a017c02f08f200940c0822b216623ca017cccf004b011c4be8fab1df20bbc01291ab14da03dc6b34025805e016c0238fab08fe3be40df8025165d016e8e0804b07fa2302029ce611c91011e1fe91c10096251c1fe91c10096357401790eb094a127c1618479141606f4023909d00de076c0fa81d3125624b447590070e061ab41aa8357065a16641c284491229011e875849f08f206f40258d5d16e22304597850b1612297c136402f864200bc2524043895a309a01ec4af09d500de8548c3c805f0ffc690402d94ea2f32015c5230a3e2482012c3fd04d900360178b7700862ccc012803700562f040168c0700da003418a8319061e30246068c03012e20b41a482a71cd6182c30a84910d121adc5f08a111cae372c27f84e517f618d40ae815b181600f46004043863600de0158bc102b200da01dc27b03e100de5c48c05005a301c0178b77001a00ec01b911880772e2460283d9181600ac09740378d3218fc869402b805600dc6048457005a301c006803b180a010c60180471a0500ee01d8043180500ee0168c07055a00ac01b8c0908ae026c1ba800d0692011c1c68b330d6600ec34b91f6808700dc0158c0908ae026c0068321063e018432b8172806f00b4603802f16ee003418e8c03006600dc193831516663014049805b0c1e23e201bc03701a100ee01583d900e6020a01bc087005e2ddc18e8c03006600ac006805b0c160c546028379171200b4603815f223e0392015cc0b007630140168c07005e2ddc01b804300560f541f3911900be2e22021c02f16ee00dc6018033005a))) (q (q (ReplayFast.packedGroup 6 0x1c3414c8196825b04b439d8603021217a44fb84a7036e039c4178196836f27ec10681b6825b04244fd85e913ee10144e28989041e27c439d86030a46129c49e84fb21d604b417782dd1c461554433899f053e04dc80885451e2e2f72096cd15116e04b4073420f85161cec30187370dd224f476c91a1239e0654161886711e226ca106c93d050e43f44cf4109821217944fb42098bc627e20efc93d04fa219a084c5e313f2267c08489f10b1624f445b821b23ea3a4c073851b1fa1042649e899f0bc627e42c5876f1c7a35b433587210e4e1ca40ca86e90dfa180c3218527041226cc16691cf138a0fcc894840713aa039c0088a2f03ce3a5c4c4826f0fb2085406f8f5912362e2c292810903bd0826568863b01cd081e2f489f883db178c59b41dd8a7a3a620e9c0ef0b75072616e8e18836f44dc45b4081936602040db88668103147c4fd85e30a3e27ec4d989f90392275455889c5080e02044cf41c987e648344e241b7836e10144fc81c90b1a0fcc4ea41c988e213fc2db8503014506de4e29169059624f43738da10df2278c4cf81c9023a27ea0dac0d7147906be29184dd1bb1065e8408554831f09d41fb417393da05cc4ef417b880a27b40c7840500e60fcc203817b032e02044d4419793be264c295912c831f1014039840102de27e20bdc405080227e20b9c18f137905166c0804a81c300f41a240878536361a041c47b2209020613a8b0e80e7101c008406585d6241202fc7270c06111c795405d85d60202008c05d010e178c008405d80220174039880480bb017440585e50021017600880650022179c02e87ff036e1ff41cf8c7d0e421aec1e282c3120a06ba02ec7fb10060e1402f805d1d65017e00880ef0002137423d8abd100d004602f880b010605144068011100a05cc07081b482e705140434167875e10ac6c98f131f150516202808281c30fcc041c0e1100a0044041880c81c30384041c80f07fa020a070c05f1016203407084e90fc103863fa880f101a162402f880b0b6a03843f081450482039a0a2c7270c06203402f880b101e05ec0e940e1810e0384041880e81c30ff4043c347101a00440b98804810717ac041405f80be021c407405f901e017c2f4880d002220142f684f91fe20bac89f8d15100e241407040878bda020c2f2880f00bf07b42f4880d002220142f6880309f2162404385b900be11ec68a80c90e421c7c403812505860b7440086bb0cf20f1486f85750fee15743f04087901a0044402800304ea00ba041c7fd0b8e44fc04185e90ffe2034008880509f2021c4038e710586241468a80e192ca3332043c80d002220143ff91991f9d020e04388051016059c04140879016171c89f8011101a021c3f084f70dd6201a043c80b01061ff43ff85930b8e44fc40180e1002220343f086eb100e021c363873722122c0417b82fb0a36039c2408f40810f1bac40384e50d9e051407381970a363dbc0438d3c832f1c44580414589ca147c17b87f50dda1cea070c347073e164c3a0873f100a3d8c1739017100e345423685232096039c0a282fd194e1cdc66a80e10d761c5c1538dad045200cc81f40838ffa1ffc2e3913f10061fec4ab83850dba30dc38986bb100e147c7d78aa101ce2014161808189e63452039c01100cb178c40640118b6601940088083101d01963fa8081101601cc2d980648103065c40780810fea28bc3fc40818b66000c03b80810ff5065e2d981968103020440781978fea019603287f8812b38bc1d78d93012644ca040c80d09c6020440385e70b16065a040c80d010220043fc87c90fea04ec7f18af1000502062f38803070a2034271809501021fe488987f4812b146c29e80e708e2248a041c5e3101a02062f380011eaa000c07380010dfa237c3e486e91c22065471982c308e21c143fd82cb0ffa1fe41f98fe3242e179c3ff812910021af44014011901a020c40380e708e2000c0008cf90e421c7c37e8c7f0102147c40584f50021020e0738471101a000c6b687210e3e1bf463f8083101e14b4040408381ce11c4000858b191e06543fa809523ea3e946a94065901a01940ee87fb0106201c26c8e3d0cd639dc165819508661ff41668ec1040d020e0f3880d236241d4405851b09c6020a103c80d09b238f473b82cb106a07b61f987fc83bb01dc53780ef18ca25ec4008cf90a3610e438f9113100631fc40385ed1dfa202a0e9c80d00ca19fa0e5c1a3059907265178fdf1e92039a0dbc3f3036b0bac4828401035f1ffc2c687fb032f200c2da872700ba290a0bdc7fb02f6200c02e8f2a82f705ec0ee418f9c1a039a0bdc51b0a46201c27984791122100424e87ff23321ff20b9c7fb02cf1f2413e87f4825f0a3c001412d8a5a08348928f70824b436c24f4121845e48d2089cccb1a163ae2088c4a91fb100f62f6803d112a215203ac11100e900f60898121084a0ce42f481250ac2159c0b490e1089e394c14187cb04da44ec0018667007a0032092c125066a0484212812d1536007c891807d1e4504b610081fb00fa078c00f4125824208dc870412194de096c089411d8276147c8df906503b60cb408dd2030509045628f8be2821b17e424683c481f344c482683d281cb289451f40d188763f1a061c9a7014f030c06880e7128a3b144374099818611ec04c89eb014e27344fb80c9197d) (ReplayFast.packedGroup 6 0x364c4ce41dd98fa1c7c63f8eeb0e521b8c36284d91c7a0b0c20387f902de411c8c28f5d017a364c53585e514d1043603b8996813300c403b81dd09ce0264472824900ee24d427184d900060c1c0f38af1062231f439086bb073e1c7c2c6810d044e0a144d88cb701010c4653c91b114f90c1e03b84e711a9026627184e709b20264183831311ad0c1e46c8099860e0b2c188800304922bc418982cb0132232481c8ac8862716346628fae862318144524307800627141898c7d0e3e31fc47a8099060e0c4204cc00323fe46c404c831a86272aa455691b112bd0c464b185e512c1077601881dc860f253c775895e83bb01dc001824901020c1c0ee8997135e2bc44d886bd0482091e094832d0fdd077670b85b70e3e31fc0019209138226644c18eeb13a247fc2f283168063000c188831307e6091c018888506360cd467c871f18fe482404c8937133207744c1433586220c4c1f98003048e00c44428b128637285c90689d0848f38f416589d1138a35b438f8c7f000609244c1828b197624dc4e18af1133100c61f98313062200c416589c8806301dc245803110762372018c031145a482427388d080631dcc81289c92412381c2738cbf19021c8438f86e90d7619e41e583c5006215d41d283a31936091c728817d0bf50c4e1f98081062201dc18989bf049201dc18d80770006092465f871f0e5231fc371833514561e0c3c2834d145210e48a990011b3e3d94298910e869b2bc450d4333a2820cca19accbf0e3e31fc124807700060a2c65d89b115e2265a199c69b15b22ce218dc95d129a0a2c32784330872256c1da8d7312a50c4e03b893500062214040831100ee09244df8b13090233e438f8c7f062610e40648f32862726047b8851b0a76444c52b43118102000c18885e507e62afc1898317800616cc1e4822120fa0e14904891b1392085433581951d2e2662189c00300ee0c442f282490b66122c55f8a7f079208844db85b70cd61c9c0ca8603132e40c40f38e97042a155428d88e6862301dc49a8003157e250426c920907e624da184c3af0fe204ec8cb8baf2021092e1258d92860f24dc90489348603179411042ff8aa6376c22c42fd96f62e340808b3c85f70ba40d342f9800626a217bcc5303f508066878200805b0a5c01642f1849221c2174c01d091207940c742e1800621ea16cc01f2022456216bc0ef13510b565e78bd909222ef2169ceff034d063e19e851881ef03dc11980190b5e063a164c83f0fb90b0635784e505c10aee13e885c855b0ba406c42ab85de0b74608830709e611e411683b6855328dc44d8ae2853f0f54446843b053d00e60698d2d023200e2153d08b13450a8e16c82c0853f10d4447429b89c6282a144c14701a5046e09d811a84df039c0008e1084d31d140b0901c84cb03bc2db426384363caa02cc4df00b1097e10d808484af0ce49258d78849f10ec204424b875e38246b9813b04960ac419f90931d15092e6c7889481c3038419f40cf95de033a013c1d1004d090e8e18cee810b13fc04242418b1a3bda11ec23b00ed08b624292308453006447d42218186285210ece831225085e00e87e2841f12d44ff420d81660f7a104c6010aea379a103c47921d604942d583b7045e0c220efc0ef19f106de23d919522462b4c8b9410995f22912040c8b7021227c40db80e7005e27dc0ef89fb0a3e04b410d84e5010215544c4870b18fe4012084c1df036e04b401789f701ce27ec433810913e624f423c88b7043602144fc84f107fa33d442b81b701ce04b44d989e3065e077c4fd802f13ee27547e68dbb1c19077e2f1810913e616940db80e7005e27dc09689f90002000c04089f108f2012c0e988b7032a1c9c10d86690c0607642aa81ab0a36410a0dbc867133e04b44d981b7138a077c4f882cb021227cc240893d005e27dc6af91950a360cb445b84e504361554752870d032a1aa467b8be483bf24f4762899e836f101449e802f021227cc0db85ee825b04b445b41dda00a3dc455280e6832f1aec36783c2825b04b401789f7021227cc2728f6313e104b60968209025a065c49e85bb0e421aec36781dd138a219c4cf83c3242e278a0eec02f032e04b44fb81df13e204244f9893d10ce16ec39386030e421ba40ee80e71c660b2464641dd8a7a07745a49141033631d20dbd1ff133d065e0ef89f1032e01dc4fc41978bc604b64fd802f13ee24f409680e710ce09f408a89f0825b00bc49e8867133e01fc0f3822303f900be49e810913e600bc8d8899e80c314dc8a0914f1f9e13bc71180610ef100be073802f13e211c449e810913e617944fd85e913f216240008cf90496028c390819505861ba437e812d13661c14433412d868e46bc166823f138900be08489f309ea24f4875812d13aa08ac1fe9127005d04b608489f31fe227147e782c30bca27ec73882068213042409689f9116e137c2f489f6825b138445b4109894e04244fd812d13f23dd438f8c7f032e26247b88ed70a3610cc4cf893d0006079c7e88d5f13e215fc12480771ae6239a0cbc4a7025a04244fc8f750e421bf44fd819701ce0834632851b133e24f411781e71fa2357c6bf89f10afe15e4335819503fe219c09b80792401065e23a852d0a0a19fc0ed8fcb133d04b608489fb094e17a44fb812d1cf23bf44c4899f041a08bc0738dc10dfa)) (q (ReplayFast.packedGroup 6 0x19c0ba806109621dca0d8c0cf0eb101b636783c1066901a61e08759062e01b403486cf1a961d64354806702ea0b340d8835d04a10c5e0678356861b05d4018877080d71d643b1806b0e3e31fc367806702ea0c34040874707e62bc43b580990ed90c3603381e702ea16cc1f885ed0bce1dac11087810b1a0d4c143828b21fa1d82132c06700d201b41f98af10ed610743b6406b80d61d643678767019e0cd2128c79b15e21e42067c06714de1d8a035c06b0eb201b403486cf0ed2352c1a380cf0363019c0ba804b059a1ebc5788796819f0d1c36780670ee20cd406b876280d71aa41ae86cf0f260cd4033875d15e21d22033c06702ea00040738f571aa9019e073817500023d5c12881750006019c18d878080cf0c5c3b980cf0ef61dc40ba80030b5a0004036806700d63be42778265045e06c41a18c1f16de07dc54a426582ea0004036806b19be307c5d48161000d06c623c84ef024a3f3c77c8175000616b4000806d00d608bc15a8da5067e060c60f40cf82ea000c12883170ee601a403682650f7e1f140ef87210d9e1e6411780cf0f66352c6cc87a303621eaa067c175019e1d3a132c1750006094418b877300da01ac1b7846d0ada099439086cf06e60c3428d850686e701a403687c10f2e00f43d78d4b1b321e8471c87a886df01b40358508861b05d400185ad08f23be42778fcf024a132c43b8ea717e60c346d2836f0c6a15aa18bc06d00d63b2a128c37304a21dcc18b87210dfa1aa40ba806b06ea354c3af85e70f6e355c3a6827d0f390dd62f2806d00d63b2c3e1437384a21dcc0ba806b0f7a354c2f287be84a30c5c39082510ee205d4001837306ea3f8c0ba8003045e371c1ce86cf00d201b41bc84330846107c3b6437b83c630fa1bcc17500061bf47b4851b1ac21dda1bac175000616cc3fc83791b8e09d40ba80031bae3b9c1ba4379973a05d42d9827506eb01a4033806b17462d840ab8093178a2de46968105167509460ba800304a20a443cb837382ea000c148847902ea0004036806b09e6405c574915f183d094612883170e421dc437e81750006039c6b0851b217509462038175062e1c84001837306ae0dd40ba8003000201a403683790372094488d8bb318ae109c263437982ea000c2d490ca86e705d418b872100060d5c1b98375845e1e5c27991c486e717940ba80030b520004034806d22c206e488d8a070bc2131c2108423176d0dbe0ba800100da01ac548911b183d0dae0ba8f1d0ee633e4442800086bb01b40338d9a86af1b3c19ac06900da0cd21a9c5cd1dfa146c83a8772869b079c33643358ed2352c3b6431b82ea01b40358eed03bd0c5e0ba80010b7505d63a3877f0bd605d43ac431387b21f920eac667022105d63b1831303aa0c5c18d806900ce01ac0998b592446054c0f38175068a10147c34317862e075487481d506260cd41a08be51d8a43e472187d2866b075418d431783aa0c5c18dc13310a50c5e18981d506822f941748ec51a850c4e0ea8763027605440ae8f18860f05440ae8ea283ab178c0ea42cf83ce40da0eac5e9069a01fc16781d506260c1c4cf806d00ce0c6c3538334862701a403687bb0f6a1e7c1898d5707ea1a9c78d87a6860f0d3416781d500fe0204034806b060e1fbc0f39121174a0a0c0ad8169173e115c5d3430780da0c5c3cd856f0f390756034806d0f721f143d987991ae210e436986d50df61cf476b878d045e394c1428d7f050e07dc0ea8f2f227a1dca167c34d06a601fc1cd82cf0f320d341a9807f07360b3c3e2807900da2bc476d88570f8610cc16c8cd507761dcc21784f7060d0b3e03c807f059e01fc1ab83850f210d5e034806d00d62ed45d281f5222e2eb45dd854d176217045dc42cf95e23b6c42b8e4108660b641dd8ecd0f0201b403582cf0f3a1e142ca828b1e190b3e6ab82cf0d4e3ca43c54353869a01e403f806d00d61ee43dd8353133e2bc476d8e410f6e3c9c28f8d7d1d9a1bec3c4873b1ee10d4e21783bd07760b644cf434d826a17a42f1807f00da019c099899f06361a9c3cc833586a61e4218dc7950d9a01a40368d710f010c5e034806d00ce0d4c16786a721b21ec2189c06900da019c3e287b50f5a0d4c6ac8d04862316f40c343079f5244841588d84859f01b4033806b1aee0d4a123cfd302c21fba0cdc3b3075e0ec4174819b003d04364cb893515e226c204cc6bd048e31ca018c031059e261416782490006026408683090102101c4c3921302de0042167c08104920264086803100ee000c1678307135e31f438f86790d8a0c440f38312860f0b3c0188077135e04341248129059e000c04c830900ee1af44d842cf8b1e09240018099021a0c2401882cf18fa1c7c33c8317080e079c183831102520c6c2f280a6863731f438f8c7f1dd63e3a18bc2cf18fa1c7c3628249000602640868313861201cc823893a86230a0c1428287044e32c403942cf8b1e043404c8031059e0c444b484e3070a23f448d43118492000c11f85e512ce25ac18484d90516348c73b42cf8b1e092404c810d0062000c578830713ba17942c785b90e3e274c16789e0860f138c1c285b70e521b8c0eecd6b00e50436018899b12fe267c0868249013200c40ee830709c6269c11f89a2860f267c63e871f0d8a16cc20382730ff21f640b780df208e2e6c7ae831f017a) (ReplayFast.packedGroup 6 0x171c01982c31a0204b2019c0810b5207bc00182f9068e13fc01885a70b0e24142da87210d761b3c0a08dad154200cc1858ca118e60e0c3514141920a16d439086bb028202f44e989050b6a1c8436783a110c63fb449c430b8b8e04b214fc5790afa0a7a17cc5790af639b42ee8d7885bb181c55041ef8b3a07bc18042b592b2036442c41ef8b3a251c2ce89a90af215f40f780e7053f356c2ef8d5e83df167446085a5141616a402c899281cb039452741d582f610420dfc1d51af505066d68b10827b2b940cb89c4825f0ad4481412183de2ada075c29f111a221c44540e3804a0be2033c02510b900b6164802c804b038c87084f921d6019c090822f183615fc23e8479004a067c8d580ea804b019c27c80248243019c27c90eb0242081c0df40b182ca02c2090c4f900ce081c2f4837481c708dc69d406789f2038c092849d093e43ac16e80670242405480e8d3b202202e46fe8dc7227504860de8cd119c6014a033c12109f2038c24e80670bd20c3c19084cd21de1584001826d164a2142090c0e30bd213e424f849d05ba04948088d3b026e0a140fb85ed216a308a033c4f901c6127416e812504b6179487585ed02420c2c0a085e900cd048627c849d05ba049480a813d1a75038e2bc812f01c611e42bf818d024217a443841218242000a071c581025e038c140412f8b0211e42bc857f04b6179427c90eb0bda0ae42f4842900cf151c147812f0386019a1bac26d000600345058373932606b4460436f8e3e31fc39086fd10d621cc6e0886c817f02fc42b8d3a857711ec8b98cf481c704dc69d409d857611e411781c905561a0202dc52309ae11bc11d81d300b606bc3358c650e4e213437b86030cc639647fb836d013a038a1b5c985035a27621aec3b11a550d5e0e4828f1fba0b5c01e81ca86ab17b401042bb833a31420e4cff10391093615d893283933d8c12685e503910d4e4cb826311590726061824d009616b40e4822f1fbe3f8c6e38183017219c470c41c98392265c04081d30e521b8c393860301de3d6a126c0ef03a6072404087210d760d4c12680c31f9e0b0c23c84ef0b5a0d54819851b061e3a9a1aac1d30e421aec4e083c5073a1fb42c2424d8e521b8c38f8c7f0e4e180c12789af049a404c073424d935e45f450f41c989e6179c0e4828708f216b40e987210d7603bc029824d0996146c33f83528393179c0e4894903920d5442a8e7512650d562f680c303a61c7c63f87210d9e24ec1aa89388393074c39086bb0bce07241a985ed01861c7c63f86cf06ae07244e989c103a61c8435d90411c310d5e1aa89c322fa39c21aac43f1ff232ac5a98c7086a727848bf89d083933d8c025819d08f20aac2d68da503923042191c8b504be039c87e899c85df24e4517899a85af16cc01042ab833e3c1c02541b38556386205ac0b503650186030844481c701846f840b580c217d2044c0610111027e030869e80a711e4279849d1dde014c27984790b5a0b0c16e82ef05d60c8c6088dc705560c3c1168ea707da146c05a8c15212e027c20785eb0bc6056c90c87cc813f16b402984f3061e11e416e82ef182208b41f68c15051e0b5c029ceef09e6014c18e8e8080a711e427980e321de19f40298c4f045a027c195405381c613cc0298d5c81c70c3c70c409f89e619f45a7809f194a315a04fc4f3094e450c34c863f238a13cc23c85ad1b8e388c11d809f016a425c5cd8b830202038a029c4f308f243bc33e8b4f045a3d8c2d68d15024a07248e280531c46369405a9097031e2e6c5c18d0d02021c1c5b64351a0ea282a19ac5eb010104b64f7812d0bca27aa096c12d13dd0a8623d8d15202e392a096c5e313da22d409689b106360e1482d412d93da22d42748865025a16ec22a89ed116a13a4150816f0022101c4e1893b0e421ba445a84e90a9201fc13e8d6513ca15cc42542a18e561a1c393860304360a8449d8287133a15642aa807f06fe146c074836506d243e415882ad214104b62f3812c8637179c040414580960bd41c38144862f0adc15f84d2861b0c34617855118b90c362a5854d1851099678784fc84a32bd448881ad1481042e787804a820f317c2568c4c80df01bc4f64091826e0ee2037cf311a021afc36186ab0c8a0d541a8809100de04a450a88710e0227e4206801102a2054c0b680bd0216041c01186651b9d050e0f381431afd077e7b98b54836311d428e84df1e9505d613e8e250d6a482a087d065193a172a067c2871c1d01b62f6813b01b21fc427c847b024a07bc087406b9c7e382a034c4df1d1d019e3608c13141501860ba80610e42074c033875100c21c8463b817480cf0184390817518ee01a4033817500c21c843c7878d06d631f43c3406980ce05d4030872109d2454467c878e80cf05d403087211e3a1dcc3b1806723fe01a48a8875a80d317940ba80a70ec501863b1806100d21da40ba82490eb21b3c13240698eb201ac0338175145e077c3c040618eb201b4067806100d2019c3ac81b108f6067c0ce8747167217642ea91151af6227c0fb8425212e054a0d8c1b10d5209420d8c0610bce01a43ac8067145e035c186406180d21d64354806700da06c40308af101ae1d9c1ae874a80c306c4354806104a31e5c1ae879080c301a40d88759033e0674449806104a236cc3a342519f1205d2030c75900d6)))) (q (q (q (ReplayFast.packedGroup 6 0x333c0ec812502d20584215918b172a0a5a0eccd15039e11ec0928d5d0a8a001c66d81831126184c711419188f604940c8894b1e7d06466ae8191030e174c88a41cf88f604946ae82530672204c0c18229003d06d653781b481af014c68a805701be0c3c06b412d9a1a45ac06940df8486243a06bc4cd1d22014c8b18d5d0c623d845708d15063a0c8406b9117025a11a4230840d1f3a011c0068e8911a6076406f81cf0fbe2d341898b1883b300444628b90825b014c5708e91006e17ba06fcc4f039e2d1a06bc42908c2492a01bcd15006e167c029830f0d0900de2f185e908f647646ae8ccf04ee17a468a80370af6160c1de84270fb6103c19091ef044a3a2c5928842806f0ff433382771aba037c09680d7006d04b66ae847b025900de6ae847b199e178c67a8c33081e00da096cb271de100de14b8331006e268a06fcd1506420ff423d81251a2a357418880fd21ae30cc02385bd167e425c413815d162d015e02b83fd00ae10144e181d9130e04b414589d3058a004406f8cf306690b16207805683b3015c2f48057080a07644f5805713860c2c4f7851f081e17ac1fe801101022fdc4e941bb8a3e039a02bc1bb13de179402b41bb864606ec4f682c5000621941c389e4864706ec4f682c50006015c432812112d906ee4f682c50376015a162c99d00ae0c8c0ec84ff004a0b121bcc07f045e4374712820102660a3c8c442c5845e27b40e9871f18fe1c8437e81d91b82279c4f281d913da074c39086fd0dd203bc2c4805710ca08fc16289c322d226c2191c1d909fe015c432906312a907660ec893a848b01fc41e420f850e2d0a0ecc99d028b423c073405780ae039c09689eb13da015c00181d30e3e31fc2c48da3050e27b40a280570646000a0a2c12d00ae25c44f6896f00020dec82a4057916a0e2c4f6824503b221941bc89ef00ae05140ca89870b1e33fc49d81ab035a09f410789e686f3171c122893b06f226721c5c24512e2219476289a6848b27ac4f2824506f627b40ec803109c646b42f385b713de1c7c63f821b11963dc473c851b071509164f689e509c607644f2824500410e2e46d9113121509164f680310bce27bc0d791ad1d26146c122911313cd09164f68031235a01dc52b8401048a296a0ecc1d913ca219449d83879d8a26720ecc48b004207644f5812d13da016c0ca81d30e4e180c07789e71c42079c4ce41d9891627b40e987270c0619a439086e901de2194010838713ce22d44f585ad0902086c8fd855903b2146c24c837f0356144c26982c31b9a2a4a1c3c66b13d9063e0d58e54822711ec66d818f0562005c089918e824311ec0904383845e0a3c7f4437d8b5a2a0c84b902886a3146c291835086f7229c4b8437983ce2b4c51e847b05d245cc1bc8cdb033e435c24e437989e60d320e5c2cd032a074c39086e901de072c434866b1c2221ac8d8886c86eb08ec1244177880e05da199c4010bdd0c0611785a91fbe0dec2c24115822a0f1a146c4ad05190a6e26b829a85ff292c2918a4880d701ac70242f588720bd217cc12f1f690bd61d08e00836f147c0db417583ce05d2155c3a108721a3468041b78dfe1ce46fb40e389f243ac0718a3d036e34520ddc5ed0061017e02b803300be000c0dd89b910b906ee02b81bb055614f442a8fd110b90aae0dd80570bce000c46f809d10b906ee02b805f0006074c39086fd10da21a442e84711fbe076c282851b118e3da202fc0570376017c42a41bb8b66015c178410b846a460202bc0570bca06ec14a82ab0266000c5ad85b30042042c8dd82f4821716cc010800308f61cb408542ab80ae17940dd82950b6600840258ccb1a8e0aac09d8a9b2376007a155c0570bca06ec14a85b3004209b40018033055612ac006820f059f24c44a081ad11410aae23d8d151aba049444490a71a160a1478f82691c950a56001824d82660b3a0ddc5e700ae00c44d081bb00ae00cc499800308f609f4155804b033a2ce46d285d9047244540b1909715a906ee1268057000624cc13e82e90376083c2f385e50b660a542c785b90e4e180c040892706a6088214ac3c90b721c9c4c88927132e22b43018263010109362f3805703df00c44d040578bca402c0f7824d133207bc2f38057032a0a5214fc0ef1f010a560e987270c0603bc4d08933134e20dc0b8405783a61c8437480ef01022684499849500fe015a0f7c9970bce020401981d30e521b8c393860301de269c1c2829505fd05064d080ef133248244cb410d83a61c84374826e80bf28bc42e40338bce07bc2ce80330b0e16e439086cf0b52271401880030b4a169c4e089c71392179411084dd00be26b417c89c318e63284196837f0a51017e393860304c622c2019c5a903de00c400185a50b4e161c2e38033028215242dc87270e52180c371805f123202044eb89b516aa3cac76191850a360854219843502da21a40968333127d017e0f78141006604342c385b90e421aec68082c3120a020402f829e821b161c2d281ef028216e401985a9021a020214fc5a9000624d414f8996821b000c180805f021a217a180c549124d017e1c2805e806700cc0a0c59d060100ce2d481ef00060be401885a70b0e02042dc87210e521aec36786e300663e7c1e282c3028214bc4eb41418b5207bc01889e48067161c0f785b90e421aec2d4800305f2) (ReplayFast.packedGroup 6 0xc0ca89a1135608844cb88ad1bc21254145821b0ab20d3c36b81a516c901b6036812081e32b1402b403b83fa00ec0a640eb8276428c760905e81cb06a41bc40d783ce465428b84810a8903260f387ef1afe0a0c5498764816710d402b40a1870a3f8c0948d7500ae485c43440998002333204ac22f00fe0444097809385e6299a046c177060217ba03ec21b12f101ce58b8010808f0ec424182548083076c08d402d880200c2013c6fd0dd211c40788e32801f10141f9800f00ae00b420080470082009a023c047005a21ea013c401008e00b4013809510f5011e20082e5008e0f4c2bf80731b02009c20382711ec63aec006827d059d01ee74e841880e700b4023802702fe01fc04c4047880e00b4007802707e601f42298073008e01ea039c07d07e601cc01382e51ec640646c085b1030a0f342c2407b852e01ea03ec5e500e6023403f807c811b00b4499407385ca003c0468072808f011c360408d80fe00b406680c70fd630d4013823901260a5c03f802d0126009c172808d0b0a406404cc1ef12b1024e203800f004e0fcc00181d4811b009c1f9802d0b623d8c0f78f63001e0fcc2298027080e00b4360807b84e6288461d404780620022016c00f005a100402382e5109e01ec675808d00fe03645658161021502360aa900d02b62b2a03dc07b0266054a023c2e5005a100400780c7019a011c61a801f011a01fc06c83370d6212ec47f408d805a0b94200800f008e01ce06680c7004e20f41b3890d0bde000c0bd4047819a0b9400e8047201a07a4134810a808f01fc0a4810b01b100b6200800f07e600b42298027008e1b042038273059205e45eb406386ea21d2023c0270062003c02b83f3008e347c19680030106101c1ba86af148237d45184047805a17ba01fcc7d195a0262016c00f00ae009c1f985e7005a00c4001803f15a647fc2f2824706ea225c1968a41048228c201fc5e7005a179401f8127080e009c172800300620c541928d151212455c023403f85ca009c2f3802d00060fcc2ff840700e603e45e1827302f22c5c1e6803f012640444088285050214442eb8584808f0dd444b402d82f6003e023802d001e018c01382f080c70ebc1728d9305da031c83c8b68801f018c023802d004e000c2d282e305ca364c20083af011a031c3ba800f05690236031802705c100b60318401080e009c0468333007a238c0164095806221e2046c401011a01fc41e85ee811b100444a80471ec6018c01381ef0569011e0238063880e0b9404a404780c60c94023883d21ca13f2023c2e51b26101c0498ea300c60fcc013840705ca364c0398329011a13e4023827108a214fc0ae8b5100062c22046c4fd01263a8c13885e5007a011c0b4815d14422e42016c00304e600b2031c3af05ca364c20383f300c634b4050832b0cce0232050c3af05ca364c203835b011b024c2174063880201cc01383f3080e011c1728271011a439406b8f8500c6032475d8167001a05743928001051a04240b78bd0811b009c2038271107a0fcc02382e5082624745cd80030c3e282c0e08367011a049c1968a5101ca0dfc0d84027880e009c20282750165009e0508027072a101401040d785ca0c9425240b3804e0c9410e40a185ca009c1ca8393080e0f041a38327080a0c541928275043a028406b807f0ae217bc2d480b3123a2d3c6238c4f16da0a9458540b3845a088c0598e2481af09d4050885c816717cc0f840a1961e17ba03ec2230401010604080a11335009e013804105ca101c0938d2d080a018c19580d709fa130c03e8dcd016603d40548c3f178603cc2008275188a474a06bc2e5004e049c2038dcd178603cc69683f300821004039840500fa04fc63a8ceb01ea02a413a817923a616a407580d721d903ae22980eb173104fe2038027024e34b4172804100c60cac1b08dcd1912364c00c8bc300fa0d14486855b228101060208057004e049c03e82e506c20cb46e6840707e62f0c2028401068a1204541908f04b20e748a0853d01d6105c368872303a621ea020c027024e01f420383af080a2c34404801f04ea035c29c4027804e100446f4027880a04fc1728361066e101c0938d2d004e0f4c01f8a8300c60cac020865d0a2a02a413a8aa680830cdc17283d3007e2a0c20080f30a1a16142d480410ab60992020c3f3034607e42f74027879a101c09382e5004e01046758181115d009e09f84ff00e6100420381271a5a087c13a8c6d0ce62f145de8b23004e2f1a09fc13f05ca0f4c2bd8405080e06240c881eb04ea383a0c8c28f03d506260c488ae827f0b941b08511024e0cdc07984071a5a00fc1e6840515061614031832b027e334a014c029006a2c7209fcdfd080e34b41c18d0d04ca159c1358c831145044611780d900fe17bc2d4921705f103ce2c192051821018e17283f3062a018a06bc3af11a503261938126816f032402b404380be33e407985b6806f2c5c3fc403380ae035c01b8d1505d604fc02f8a0b006617946ae847b016e33d40c88ccf044a22a459383b5001a30b415c8042816f00dc68a82eb027e017c505803308f6049400c83bd1b4a471405b81c31d6210ac38e85d9022104fe68a81cf006e11ec0928d5d03b2145428981831c46094c00385ef089604fc41342539aba11ec0ec8515030608a623d81251126234a0eccd5d08f6)) (q (ReplayFast.packedGroup 6 0x1dc16680ef03a61c8437483d30586124c23680f50b5a08fc4048585188608cc03c82db003d010e01383d1004e100407a801500ee0b3484781d30102009c2d980cd018e12ec065827500861c9c30180ef0016122c456805b1346021c0518005131e07140e383290ace2cf2051c1ab1bfa43346484087915a13f44d38a231e56085457f405b81ea005403b82cd211e074c04080270b660fcc06680c709761ca4371800b047e2a0c2f789a7060a085c17780b31d85010e07a801500ee0b34847802703a61c8437480ef001616cc6d7840704ea10040408bf5064a268c5f8823f070a269a00ac1d30e421ba4077802700ee03d424585b3032a2b9c24a849908da0b0c0868043002a069c789805184ce2172021c40724760b4c13a82fb030229c4469825c802b005400c80c105d100c66e48a828017042403b802701ea0fcc00584e30062000c0e9822f0e421c9c39186e90d9e010c708805b032a0b344df8fe3242e04a402b86ed0a363da42198cb5135d010e07380318016009c20080f50a9216cc0188a2f0bdd002e00580770bca0142005c00b00ee26fa01ac3af232d002e084804300ee009c1f980a3006a33e439486e300162a24547808701d5002e0018cf90e3e31fc39086fd0b8e01dc013848b07e6002c079897b014e10cc35c8d630396066436540f380ee009c1f98003001608bc67c871f18fe1c8437e86cf0dd20a1c729827f0252076c0798e110d72420c0ca85c9059a066409d89d9196a015a079ca87151a341402b8e0910f9002e07982870016394a079c97b0866096a053ca870c122a32051c03500ee009c07a83f3014643f4143897b0cfe146c8a080a701e6015c796895081e708bc18481431e260b32075ca890c122a3a053c4330bda100c5448469087e015c075887e814700c4021c5ed018500d601380ef0059009e01380310bda2c4c01a8027006217b403b8051006a017c03b89bf008600d40138003049203d403b8cf90e421b3c0518af1048e015c1968d351a9610fc09480c9135d028e01a802700ee286c013803500ee00c42f6805f091603cc46a4043806a009c07a8031000617b402f8077144e29f454090850a46146c53c911314a900d601380f5000600c42f6805f006a46dc2c08d5f0a36028c05380430e4e1c7c3018c7f139a3d644e8829915d5028e01382cb014605c201ac027006217b402f848b006a287452e80f311ad029e01380a3806217b45894035804e00c42f6920d134d009e0778027241200d401380a3014e042603b8996814f03d40e9871f18fe1c8436786e901de01dc11790fd03ce35fc143812918ca1b5c28d8517065a352c02b8af11c3e0b32051c0350216017c07a802703a61c84367807714b208bc6bf812911022bc406b905300ad00d603b810b03a6017c01380350e46265c11780e700a226fc02dc589036d01460538996806b074c39086e901de46bc2b682cb0145009e0138077021629f452a805f1502016c53c858903a61c8c07a822f036e29ec87e820f2225009e08589cd10c22664084802700ae039c02f81d30e421bf408e89d0804f2664084822f00be074c39086fd0d9e1ba4077811b004e1e9456084711c660cbc7058035058e076c028828507563ff2013c1d30e4e180c39080ef004e039a08dc999021208bc0e987270c061c8437480ef00be384424a8daf15722b04236856d1f922aac47b91fb031e33fa085c0ef03a61c84374810b032a384407a8077091605140a0410b8bda03d403b82cd03a61c8c077848b028208bc847810b0102039c08d920902423fac02b4121845e074c39086fd1cea2b0c14386091381046e39486e30e3e31fc39086fd135a440c1278057158626ba085c0ef00be28ea049c2df012503c6708886c811f2aec6d2407781e2023c08580768223079460c410b82122172078c0f5091601fc07885ed097e18b411180451a2103c607a808f00ee074c39085b30102042c2e380f10bde0a1c87e811113320a7c0cb839d00ae2b3c12b4111848a03d2085c0f5011e01dc0e987210b66044402b8197021617bc12289d0822316cc088805f0bca1a92088c33900fe0d942f7855f198d023e03b81d30e421ba413781950dfa039c07a847101de38cc1618705011e030c1fd88730217003c02f408f8bca023c03b81d30e421ba413781950dfa039c07a847101de38cc1618705021600f442e410b8b6602040e980ef00ae217411781a910e60dbc8818f2d087216b4430828719920d9c707839d06c22c0c13a408f80ee074c39086e904de065437e80e701ea11c40778e3305861c1439385b3011e17b4110408f8bce180c04788728213423c07a40f183a61c7c63f80ef18ca3304796851b01e103d607a848b0b660d5207ac0f500be252449b8933006224f446f80ef03a608bc904910300ae2bbc49a40f588020fcc0188855126624e407a8b2d00ad03d649e8031126603d47f286bc81eb03d44a440f98bda251207ac40110aa24cc018893d01b203bc0e9822f1e5a10e43908fc9050e3324374893905020e742b985af026e124c90082c31ad103ce8a88723047a03e42d9802101e603d207cc53509c61cca07ac23b0b6609b414b818b135503ce11d85b30e1e000c26a84fd01e6088407a913b1c4103d611d826d052e26ac456828b044628d2079c58f0b6e1c84374823b0b6609b414b87390e1e) (ReplayFast.packedGroup 6 0x17c003808680f7000400f800703a612042d68585073a010c03b805f0016002403d84271afe268203dc7290dc61c7c63f800b00f5002639486e30e3e31fc39086cf0016015c0048417065a01ee8a78d3d0a3639bc57b8a971d862c1a03bc4810b5a161400582b30762066c133887880bb002420b401f8002010c003800f090216b42c2839d03a61ca437187210d9e002c02f801f00fe04bc02e8057001204f464a807a80bb1204028c111011d007e00584810b5a16141ce81d3003e29bc43c401f80ae017c38f8c7f0e421b3c005801e8087000402180070016423c4d040438002120400391871c6e16b42c2839d0b66010c1aa800b12e5010e000848100ae017c0e9800700162cc44ba4041800e016a00fc89d0ca20202003c00703660722003c00109e6386406f80070a360c3c2664007800e030c0008ff100be3bbc00f8a390b721c9c30184f30902010467a819d1c32037c00a84e90aaa085401585b304e2085400a830f0642048c08b811f18f63ad458f80bb02c20a740e640418002001c70c84f301be00542d9822504da00ae1908b24800f00042408ef909de3cd40928d0b09de3f3c8a78ef91e6a060c29b81f30ad60d646498229000d007e1158181079d000e5aa901320fd0006001801f000200ac02088df004a09f44d589970102039c66189991f7e02fc02b404180060004015806711bd000e00f8f890003010c00180010056007c13e887280070004015801f0006010c020809d1355010600f8051000600042f681d30e421bf45098a17141a389c803887313560cb40204051800600ac02b80010bda007c00a85b303a61c8437e80510392017411080e71bbe283202eca9f15462a7410d91f480a300ac0258043033e06740008051003e21ca028c001003e00ac2d989ab045e027456380f7018a0242021c001003e2522000c00100862152000c04310ba000c0158043000233e400f822f013a0dba021c5ed018600ac00185ed00ba01f401580510096000c200805d07f21034690802b00ee16cc13a801f0bda14fc00180510096067c0008cf90e421aec234808515ae02f406a80a90156343402180ad050a015c3fc8cb30e362d42042c02b0096000467c871f18fe162400f8155029e34340af8b170ff208bc290827f210e18da03ec91f013101de02880f90056012c0ca801500ee17b42c4800300fa33fc0d781ab12ee0f3c0e4407781f2097c00a405d87f20722028c051005609f400a825f1285014601585ed012d00ae028801f0016281400a802b0186097c073402b8bda00aa02dc00b127d00ae001801f00ba00ac02d807703a608bc38f8c7f010e021402b8e7502760a1c6c18a72810f002c50240858e46002c21c8fc91dea353c04283f3150a0cbc56d4085956a0cbc53b4077800608bc072405d80160d2a02dc00b13e1007e18d800303a61c9c301805f0002007c1f9805b03921794007804b00ba0d4c4d3405d833a06f4483405b803e1794028805f07e6115400185a9001616cc4d089d701860a4405082ad012a26d2028c00b10d100ae00589a0803f115446f401591420054456801f005611ec0da8ec5232a015c01f82a109f213cc1a6805f07e62122015c0510056017c4614051915a0054012801f08aa16cc046800280570054456801f00ba016c03b81b50002009467c88bf0e4e180c0158bfd16aa014447b800f11d100ae02e88ad002a01dc0da8025117e016c2e3802a80ef016c00a805d0b8e22b400f8057087201dc0128099117e00ae015851f1fe223da03bc0570872441c7e8405b802a0174456801f197e016c23d81b5016d016e0738589197e1c7c63f805d115a0054012805b117d0176456801f08aa017403b8057112a210203bc077003e10e402e8015115a115465f90010c9e1984390872906fe0dc4143851b04261b3c3718d9f01360214196841708360eac095864d01121d540768742810b328c6bd80d9108d01de00f805d197e1c8439486bb0d9e1b8c155405d803e017465f87210e3e1ca435d86cf18fe1b8c03b8057087234041f08f672002454c6cf864f0c9a0ddc1a4821301361d4c0444077802a012c456806d1081017600a804b115a007c22a8843116203640368cc300ae22fc21c8f6500ba22ea036c13b0059007e421800b117222dc2f688bf1142179c4568ec5003e074c38f8c7f1186039c2c4805b9b46014614c80848087179c13e823310ae428c09c87e70936118c096814e805b46ec396402780da17ba00fc8a1000600544218ec51159005645c800b81ea01dc01380150afe0ec41d7800b00a2007c07781d30e421ba403b800b059a0654078400b805a065400a80f5004e002c2bd8077075e160c0cd8343003e03bc1d6857f03f607fc03c8c750326269451185e50bda159c2b0845301ce3f34280400b83b6002c00f81d3004e00541d7805701ea01dc0cd87210dfa010c23880e68087382c073402d802a009c07a80770336043400fc02d004d0056013802d004e0fcc00f8077002a0b3402180cb0b6609d402d8b0f045e074c39086cf0e46002c07384010102467c02b902f065e383477a89e080b7009c03b8015059a010c06583f303a61ca437187270c0603bc3fc84010102266c1a9816f134e361c2f289aa8087007c01381d30e421ba407783d30586080a00fc027002a010c1e982c301ea38f484789a3004e))) (q (q (ReplayFast.packedGroup 6 0x1c4a022c471023a1bfc37d86f50e76089c8fc8da2805f146c8898008803b007c017802b00920884022803b01ce11e4110802d09e643ac1038125093a00fc00e8ff300ad0076449801d151501260158005211e038a022c05f0056007c2a4834d01ce002c291854900960164034822f004d00f60d98398805f09f400a4025802a36d408a4005802a179400f80050bda02040178021007a444402b8025050609fc094822f2132009a012c005007a444402b85e50bda00bc01082ad0102039c012800108e2007c0ed8045004e165414582f50bee089c0949188808b001401e911100ae17942f6802f004202040738025000211c400f8e5306f204a4035802c807b00142f682ad01ce009400084710bca007c19680e104b60afc15b843302c633541408e5300be15f40138f770b2a20c201dc1e7007608840029089002900ee00a8549007a00ec126832d01ad00f601e824d003d00f63868ec50002079c03b8ca9001500ee01d80570a92079c367824d003e3e5401f83f30042352c094909f019100ee5788014806b0a0c00ec13b0029005e63f86f9021d00162f2803b000a17b4017400580760fcc14785ed006a00ec2f2800f02d200f400b8af1048e001419e40179f461682002cf350cce05a42d8805f003a006c00b83b105620cec72281c30cba101c1e9805b0ab601240838004807b00ec01a800f17ca3e742c082790a323a8c0718a4680771794031801515e200d40318f3500be011451e800108de07fc01d85ed050e014403c91c71f3a2a4c3b2803c80c700d402281ff0076018c0328341002a01e47ce85810eca4044157830280cb3e7413c816914a5018e01a80631f3a05a42c1827904b610c2031c5ed0bca00d4143802501ce00042388f9d007b089c117803d003d01162f2803b006a17b4143804500c613e415d4063803e3cd402f8001032a11bc02e8081092e00543738af118fe3cbc02b4045804a0054022813b153646ec0d340458076065407380250002015c0228129004200b41d088ec808b005401a815b050a011403c83ee80a308dc48b4045804a08d40d3403d80ae016c02880651c0100ee0ad801502c2488a01ac03503ea09ec0ad8151002900d600a803503ce00940f1815b00760a3c467826d15fe002a01dc1f7034e011401d403589ea37f402f828f04da01bc006402f802a0fcc017807f005600f4229825b0ae243741008092805f00ac016803507e6019c000802f01ce11c401f806500c604ec760824b080e0c1c0b4814b002209cc141816f179a37bc14c8bc680c7039c02b805b074e0cbc69b822700c500d6015806701ce0004238807b07e608bc01a805b00c7015c0738063003e00b436986d50b260cbc37d873d0b9e36fc284407b87e600fa033ccc300cd00060008a0280ef00041a8406f80020dca036c00100dd019600082a880c700040b9405f8002282a02ec00122cd016e00086c080a300043ab404b80024252021c001128d0106000877c807f00044ef402d800226f2015c0011351009e0008992804300044e7401f8002286200ac00110e1002e00088c08013000450c81bb0441001e85180568003001c2008001003e16cc00580830bdd001e00380211331001e004801f0042001c00a89a31356086c0d74009805a074c39086bb0002009c005847b000e002413e804b199e007c00a85b3044213e46c887ed1a7618f424d82c30b0a07cc680802b00ae1f9c135402d802a001c013800b001209f40258ccf0b6609b40068021054d002e00580211341009e0108932803f0084499800900be001c00080150b660fcc2f285e7005a09b400781c1001a101c0cd923b004e00fc06e806505d631040ce801f041a1c8418c86cf010223bc4228057065a31cc1b5403f89fa263c16991410ba6061a013c47b091213f4013402d83a61c8436785a90012000402f83f3001e066c91d802d08f60bac6208585063648f418c821706ba015c1968c7305dd00b602f80090bca0004007819b247616cc20382750b52001c00a84fd04460bdc6fe81e5004f069c4c74021801200040138021145e0a52010c001004e017c2f280070b66008406e8407199e09d448382cf0019009e0048001007e03740138ec500da00b408981e908d20682016cec5005a0b9c1c98e2d1df6343413440278b660024000803f1d8a009a01fc05b008200240038001001616cc0f381c1008617b47ce826d15e205d42c0800d00ae46546af82511526146c099803f05060a1c3b28acd15b9010e2d98007123a002c27e80410382005413689fd1c360bfc2a28c6280830004847805a803f074c51985b68013000442a8f390491001e0208001001201dc00f800700162b448db8ebd0b0615f457d862d00c5007e0008077090246c40f3909d0016001c573826715e221a2004c009045e01da004c007003e0b5c028801f0086001c00085ed0b5a12042c285e5073a074c00484f506ae2fb2028c043000212042d68585073a074c39086cf000e002c007805f00a214dc8a785ed1ede0cb402e805680a3007c00382d6803f01ec0078001003e01ec0218007001612042d685850fe605ac02883bf017201f46bf887880fb120403f837c80f7000424085ad00ee16148ca808521a101de00580071341007e0008007003e01dc03d807d010102168ca81e71e3d01f60218007001601f421d89d680fb) (ReplayFast.packedGroup 6 0x4e0098a05087627c2009ca0513fa00ac50085230a8a3182006c0270092003407d801b0fb2004c00c80b110b900360128047001a00ac00f80490076015445b8061127a00bc1118b24805f44ec668909c803f01240138041005e004446188b3003e22aa017c025008e012401d800d00aa0184017802b04462c9489d80170fea00d402740619a5a00e40bf404f969e2c9461681d119a22fd2006c02500c6020400688ab009200440b7845b0db631fc76b8066801b00ec0278061001a2722030c03b1305013e013804f00c22762027c025009e018c0408049002222f436e86bb1b5a02f458b815d1701018e0128081004e018c03280678082230a032c06500820034506406580822652031c43b13b222cc030c00d1309013e0248047009734b4674817e808f011c028802f108621ac42d800d835a070400640478056011c024802710de210c43484e500962e6a004c1791706013c5b940018012000202fcaaf000101760f6800080b709dc00040599d9a000202bc5a30001015627b800080a313ec000404f85821f1a026c5c30001012e008905910b5012620780008047000420780230021010e21c88c28047000402785e900462f5492381651872088c14e8c2880470564000804f1696012c2d185e90476013407e8b97234a102c2028179044641cc144814b18522ec45b580a500460124625805109ee13ec02181bd054a00345ca8fdb040a02d48a4817d17e101460008049009e469407e840b02f20ff42f1832b02ba47bc6158c58809300040278b4b234a03f45cb840b02f2052c5b580230bd2088c5b1840505122ec461483190bc6316c0ae81d718b2230c02488be809f00940278bd502de0202027c0fd004a0464696817f02f1012e015805500a22f54012805716d6088c614804f0095015e07e81790296486c8d240518002015407e8105248e2dfc1fe91308097012c0ac8b968097000407e81790046022c02a80db234a051c5d883fd0095013e02a8fdb03a233445f8404b844630a402788cd117e086403886170c8e027c8a3843702ba3162024c04f043201c430b864720ce11048a340478b7e0002022c5910b26276201fc03f1731010e000831f064a1712020c5e3000100fe4a48439127900d60408035007600fc00084d50bc6273450b8a0909b60ff450089dd17ee146c48f8363037d00fe00083fd000200d404085e3007e277450b801f132100fe000859f0bc6277450b803d82de36a406789a68077101400040358002101400083fd09be02042f1803513b200ec50689c917ee247c4d1834d128100ee27284df13f900d600084d507fa13942f1859f005e281461089d71b52007c14389a11c1e262a017c0010b3e11e40298f4d061e133c1218f40805b051c0bc402b8bd20002013c3fd000100962f5800080432cac5c3810116e9005e1088292800300ac00080428017002c00b8007003a15fc15e82d9183a128a00bc00b002d007e21d828b041100762158056802f10b402b40158862015a007c13500ad002e09d8056801311ec7a2400584663052001c4870545000600a8003000a179c000800f004202046c7813b206202f4911803f1b5a05b435d86df0dba10cc22e8edb06fe03a2000c01500ae002c0048021000600142f380810bca088401d80010ba215c2000c05701ce09f400081970dba01fc19680171ad60ffc008401787420dfc1b482c31a021bbc35f854b1201002e0048021000600142f38081007e10d400a81970dba1164896837f02da42ac6db832d017a32ba004c00f000b00ec07380030bca088401680050002007404083850012015c197800b07e637ac01f400b805a039c02b832f0042017403640098006002481880148013002c01f801d01020014000802d0006179411080090042017481d40098006002400b851b007600541d785a51a72485c19f8fa9062e011c89d8034802f000c2f28221005a007404083850076039c00280010016419438186ad0dc61c040ee805c8017000c016803b01ce0cb41978057002a44442ed8ec88013000c2f28221005a007404083850076039c002800108e2017c48e851d1c3a24947a5805d00ae0cb47048014800b001400e8080800b001402f80170a3600b47f8800b0d7600f4004400b8006179411085a5001611e4386826309aa127418784c8803b179c001401780060c6c00185e5044200b41c2800500be00ec073804b0aae1c3435486bb002a005c02b917d20d5005e8188ff1001300fc8bf8020800b00b400580030bca088401d80e709be001402c8026800b14747ef81db0bce401c0ef80808007000c110802b000a00ec01540038056007c016801700ae152400e8001000600ec01080e7001236d40f0401f803e152400e8001005600ec01280e6802f005c016802f14de00aa017c02b01ce005c016801f0a9200740008015001e0084017803f0b260e7c022402f87f217ba00bc413068e005c017802a802f00ac00f805f0a460074000829b005a0104001803b00420174073862f23ae2a645b386e5070a0e041c4820b00c1000e016801f0a920074000803b01ce002423883f3007e164c5598057005e005c14d84010e16000c040402f805a01442a4802f07e600fc00f840100920202028c01f003a000401680210076039c02883f901020e14364800a80a3008401f8593073e011400a4049870a)) (q (ReplayFast.packedGroup 5 0x1fe4011835e801700ec00380490016056402480070076003400080550016057401582230006001402b8e0f00a609748d18261003a1b641828c1101d2299469e8b9d002e24ca005c00d00ae417c00f823304c1001602a800d00ae0c5436c826102b2057c01740038056001400580030735002e0158542800700340008049000e14e401582230076009c007905f02b2002c6368003182246ec8f88932801f003401582230092001c00c805702c6057c0ab800f191609840018c1115b247c400d4005801a001c002825d002601240ac802e800b004c000800d00320124003802b00ae12dc0dc84c5097a0cac002805300764124852905f02b2069c86b84d10446468c00a8b1b002200845c082fd0102074402140138002003400c8049000e055c0af813104ba12dc26280130655009e00680571c1d008e1868035117d001e024800d000200ec02980190056056c0b2816902c24864147905f237a41cc1198c871d7a001c111803103e207ec00dc03f0fe9006600c804900950066000800d0092014c02a832102f221a47748d2105a9000601380490001002e00680570065000600680570002122c01d801b007a002c5738ebd17a637442c1822f21ea00da005c01b001a2a9c01e801900ae00ac01d800100720ca419283190046002c5c28bcf16462f440148011054a0db460b8b17212e41745ae834f0e6a186c31086970d1e1adc50782d10e120f6436f400b800200ec00680570056006400d803d00720c940118329154e011c5c9800b0022187458b8af320e6425c82e81bd008a2d5a023c0010032006c01e80110076003402b802b00720c940118329154e040c30e8b171ce641cc84b800b20ba2bcc0de8b15008b2e541a78059132d00e62458cbd05aa004408180ff008a018401c8008808b2d145a7403d801a015c00d8821037a08c4019c15b04c100be01d801e803700ec0af801b02b2007e576814e803700ac0bc8c551dd215145ed4019805600ec00082c3063e0c8400c8075243605e4437886b09ae2f645a78b8310c2041416e87ce80330034190803b003202bc8d1921902f218743e440198642003402b8aa7031a272c4108013a3de01ca005c6730fe90006040800b00560004405802b142e003402b803c800302040058001003200440b780d101cd0006407801300a20204005802b141a0004073851d00ba00d4461400180762744028805b000200cc4df82c3086a0e1465c4019801a004c02880571aba47145e9400b802627544f0801100a205bc02289d9005627742918db10066266c29f8bdb02f20574005805e8027275c009802b13fa05742a28a05010228042918c2117b5) (ReplayFast.packedGroup 2 0x9a0104012804900060064000802b001a05e4029803b00aa034c4218011001200d45a7810517b1000e000800300aa003402b80070092002c0af82610db200ac00c8e0f000a0c14608800f04462b642a087f500461c92007c223005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29994 : (runProg 6 (evenMask 217) (s29994,get4 s29994 0) p29994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h79 h84 h90 h96 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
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
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s29994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4791 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5405 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7588 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3333⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5011 u14 14),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5716,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3608⟩,⟨⟨Z548,(R Z5160 u84 84),Z548,Z548⟩,⟨(R Z1788 u36 36),Z5855,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2735,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R Z5316 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2033,(R Z7134 u28 28),Z2033,Z2033⟩,(R u121 Z2962 121),(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z4869,Z35,Z35⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5425 u29 29),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2332,Z7685,Z2332,Z2332⟩,Z3380⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5750,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R Z2610 u122 122),Z3663⟩,⟨⟨(R u108 Z590 108),(R Z5183 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6782,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2829,Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5334 u26 26) u29 29) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z7322 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121),Z4567⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1362 u28 28),Z5488,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2415,(R Z7742 u28 28),Z2415,Z2415⟩,Z3430⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1706,Z5785,Z1706,Z1706⟩,Z2656,Z3713⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6837,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2874 u87 87) u103 103),(R (R Z3987 u26 26) u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5373 u26 26) u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2136,(R Z7413 u28 28),Z2136,Z2136⟩,(R u128 Z3115 128),Z4691⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4942 u14 14) u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1390,(R Z5551 u29 29),Z1390,Z1390⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z7767 u28 28),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3500⟩,⟨⟨Z509,(R (R Z5114 u29 29) u84 84),Z509,Z509⟩,⟨Z1744,Z5810,Z1744,Z1744⟩,Z2675,Z3761⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5274 u22 22),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6972 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u128 Z2913 128),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5389 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2213 u44 44),(R Z7491 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3263 u125 125),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4795 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),(R (R Z5409 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2284 108),(R Z7592 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3341⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5022 u14 14),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u32 Z1558 32),Z5722,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u121 Z2551 121),Z3620⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5166 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1805,Z5864,Z1805,Z1805⟩,(R (R Z2744 u54 54) u61 61),Z3825⟩,⟨⟨(R u65 Z849 65),(R (R Z5320 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2046,(R Z7217 u28 28),Z2046,Z2046⟩,(R u57 Z3019 57),Z4343⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1250 57),Z5456,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7692 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R Z5071 u22 22) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1668 1),Z5756,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2619,Z3672⟩,⟨⟨Z599,(R Z5187 u84 84),Z599,Z599⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6795,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2833,Z3863⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z7341,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3057 121),Z4599⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4912 u14 14) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1366 u28 28),Z5496,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2428,(R Z7747 u28 28),Z2428,Z2428⟩,Z3443⟩,⟨⟨Z477,(R Z5093 u84 84),Z477,Z477⟩,⟨Z1720,Z5791,Z1720,Z1720⟩,Z2660,Z3719⟩,⟨⟨Z683,(R (R (R Z5207 u22 22) u26 26) u90 90),Z683,Z683⟩,⟨Z1925,(R Z6842 u28 28),Z1925,Z1925⟩,Z2878,(R Z4083 u14 14)⟩,⟨⟨Z974,(R (R Z5377 u26 26) u90 90),Z974,Z974⟩,⟨(R (R Z2161 u46 46) u58 58),Z7437,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231,(R (R (R Z4735 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1430,(R Z5563 u29 29),Z1430,Z1430⟩,⟨(R u128 (R u108 Z2499 108) 128),Z7831,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3512⟩,⟨⟨(R u79 Z520 79),(R Z5144 u84 84),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u100 Z1751 100),Z5821,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2684,Z3776⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5282 u22 22),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6995 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u128 Z2924 128),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z1067,(R (R Z5393 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u108 Z2224 108),Z7515,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u128 (R u126 Z3301 126) 128),(R Z4760 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2291 108),Z7603,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3355⟩,⟨⟨(R u7 Z338 7),(R Z5036 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1592,Z5738,Z1592,Z1592⟩,Z2576,Z3641⟩,⟨⟨(R u108 Z576 108),(R Z5172 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u100 Z1847 100),Z5871,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2764,Z3829⟩,⟨⟨(R u65 Z856 65),(R (R Z5324 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u36 36),(R Z7248 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3029 57),(R Z4379 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z7703,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3690⟩,⟨⟨(R u79 Z626 79),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1893,Z6807,Z1893,Z1893⟩,Z2843,Z3875⟩,⟨⟨Z935,(R (R Z5365 u26 26) u90 90),Z935,Z935⟩,⟨(R u121 Z2117 121),(R Z7357 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3069,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4919 u14 14) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u79 Z2443 79),(R Z7753 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3449⟩,⟨⟨Z488,(R Z5097 u84 84),Z488,Z488⟩,⟨(R Z1734 u36 36),Z5796,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2664,Z3737⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5218 u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6847 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2897,(R Z4131 u84 84)⟩,⟨⟨Z982,(R (R Z5381 u26 26) u90 90),Z982,Z982⟩,⟨(R u108 Z2177 108),(R Z7446 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R Z3235 u61 61) u64 64),(R Z4743 u14 14)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4950 u14 14) u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5576 u29 29),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u57 Z2512 57),Z3525⟩,⟨⟨Z529,(R Z5149 u84 84),Z529,Z529⟩,⟨Z1755,Z5831,Z1755,Z1755⟩,Z2694,Z3784⟩,⟨⟨(R u32 Z778 32),(R Z5289 u22 22),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u7 Z1987 7),(R Z7043 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5397 u26 26) u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u108 Z2269 108),(R Z7526 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3317,(R Z4766 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4856,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1191 32),(R (R Z5417 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7632,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R Z5041 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5744,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R (R Z2586 u54 54) u58 58),Z3647⟩,⟨⟨Z583,(R Z5178 u84 84),Z583,Z583⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R (R Z2770 u118 118) u125 125),Z3837⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5330 u26 26) u29 29) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z2073 100),(R Z7254 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3033 57),(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1282 u90 90),Z5480,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2404,(R Z7736 u28 28),Z2404,Z2404⟩,Z3422⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,Z3707⟩,⟨⟨Z632,(R (R (R Z5199 u22 22) u26 26) u90 90),Z632,Z632⟩,⟨Z1905,Z6817,Z1905,Z1905⟩,Z2853,Z3883⟩,⟨⟨Z958,(R (R Z5369 u26 26) u90 90),Z958,Z958⟩,⟨(R u121 Z2125 121),Z7390,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4663⟩⟩,⟨⟨⟨Z162,(R (R Z4935 u14 14) u22 22),Z162,Z162⟩,⟨Z1381,(R Z5541 u29 29),Z1381,Z1381⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7760 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3472⟩,⟨⟨(R Z492 u90 90),(R (R Z5106 u29 29) u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u100 Z1739 100),Z5802,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2668,Z3756⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5233 u22 22) u29 29),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,(R (R Z2904 u54 54) u64 64),(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R Z992 u28 28),(R (R Z5385 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2207,(R Z7451 u28 28),Z2207,Z2207⟩,(R u128 Z3245 128),(R Z4747 u14 14)⟩⟩,⟨⟨⟨Z290,(R (R Z4973 u14 14) u29 29),Z290,Z290⟩,⟨Z1485,Z5712,Z1485,Z1485⟩,(R u121 Z2535 121),Z3572⟩,⟨⟨(R u79 Z538 79),(R Z5156 u84 84),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,(R u100 Z2704 100),Z3800⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5307 u22 22),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u7 Z1995 7),(R Z7108 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121),(R (R Z4301 u26 26) u90 90)⟩,⟨⟨Z1114,(R (R Z5401 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7568 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3323,(R (R (R Z4785 u26 26) u29 29) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4792 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2281 108),(R Z7589 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3335⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5012 u14 14),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5718,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3610⟩,⟨⟨Z551,(R Z5163 u84 84),Z551,Z551⟩,⟨(R u100 Z1793 100),Z5856,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2740 u54 54) u61 61),Z3808⟩,⟨⟨(R u65 Z843 65),(R (R Z5317 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2038,(R Z7135 u28 28),Z2038,Z2038⟩,(R u121 Z2963 121),Z4325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4870,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5426 u29 29),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2334,(R Z7688 u28 28),Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,(R (R Z2611 u118 118) u122 122),Z3665⟩,⟨⟨(R u108 Z591 108),(R Z5184 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u100 Z1860 100),(R Z6783 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2830,Z3860⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5335 u26 26) u29 29) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z7333 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3048 121),Z4579⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,(R Z7743 u28 28),Z2418,Z2418⟩,Z3437⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,Z2657,Z3715⟩,⟨⟨Z644,(R (R (R Z5204 u22 22) u26 26) u90 90),Z644,Z644⟩,⟨(R Z1922 u69 69),(R Z6839 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2875 u87 87) u103 103),(R (R Z4049 u14 14) u84 84)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5374 u26 26) u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2145,Z7421,Z2145,Z2145⟩,(R u128 (R u108 Z3116 108) 128),Z4711⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1391,(R Z5552 u29 29),Z1391,Z1391⟩,⟨(R u128 Z2490 128),(R Z7768 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3501⟩,⟨⟨(R Z514 u15 15),(R Z5138 u84 84),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1746,Z5816,Z1746,Z1746⟩,Z2677,Z3762⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5276 u22 22),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1973 u118 118),Z6987,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2914,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨Z1054,(R (R Z5390 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u108 Z2219 108),Z7499,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u128 (R u126 Z3291 126) 128),(R Z4757 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4796 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7594 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R Z5028 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1560 32),Z5731,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2560,Z3632⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5167 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5866,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R Z2745 u61 61),Z3826⟩,⟨⟨(R u65 Z851 65),(R (R Z5321 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2050,(R Z7228 u28 28),Z2050,Z2050⟩,(R u57 Z3020 57),Z4355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1251 57),Z5459,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7694 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1669 1),Z5757,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2620,Z3675⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z5188 u84 84),(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨(R u100 Z1867 100),(R Z6796 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2834,Z3864⟩,⟨⟨Z917,(R (R (R Z5339 u26 26) u29 29) u90 90),Z917,Z917⟩,⟨(R u57 Z2102 57),(R Z7343 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3058 121),Z4611⟩⟩,⟨⟨⟨Z87,(R (R Z4914 u14 14) u84 84),Z87,Z87⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R u79 Z2431 79),(R Z7749 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3445⟩,⟨⟨Z479,(R Z5094 u84 84),Z479,Z479⟩,⟨Z1729,Z5793,Z1729,Z1729⟩,Z2661,Z3722⟩,⟨⟨Z689,(R (R Z5208 u22 22) u29 29),Z689,Z689⟩,⟨Z1928,(R Z6843 u28 28),Z1928,Z1928⟩,Z2884,(R Z4099 u14 14)⟩,⟨⟨Z976,(R (R Z5378 u26 26) u90 90),Z976,Z976⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7442,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64),(R Z4740 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5565 u29 29),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2500 128),Z7840,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3519⟩,⟨⟨Z522,(R Z5146 u84 84),Z522,Z522⟩,⟨(R u100 Z1752 100),Z5823,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2689 u36 36),Z3778⟩,⟨⟨(R u79 Z754 79),(R Z5284 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u7 Z1981 7),(R Z6996 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2927 u118 118),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5394 u26 26) u90 90),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z2225 108),Z7520,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u128 (R u126 Z3302 126) 128),(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4825 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R (R Z5414 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z7615,Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5037 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u79 Z1595 79),Z5740,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R (R Z2581 u54 54) u58 58),Z3642⟩,⟨⟨Z580,(R Z5173 u84 84),Z580,Z580⟩,⟨(R u100 Z1848 100),Z5872,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2766 u118 118) u125 125),Z3830⟩,⟨⟨Z859,(R (R Z5325 u26 26) u90 90),Z859,Z859⟩,⟨(R u100 Z2067 100),(R Z7249 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3030 57),(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z7733 u28 28),Z2401,Z2401⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3691⟩,⟨⟨(R u79 Z628 79),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1894,(R Z6808 u28 28),Z1894,Z1894⟩,Z2848,Z3880⟩,⟨⟨Z938,(R (R Z5366 u26 26) u90 90),Z938,Z938⟩,⟨(R u121 Z2119 121),(R Z7360 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071,Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4920 u14 14) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1376,Z5508,Z1376,Z1376⟩,⟨(R Z2448 u103 103),(R Z7754 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3469⟩,⟨⟨(R Z489 u90 90),(R Z5100 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1735 u36 36),Z5797,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2665,Z3738⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5224 u22 22) u29 29),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6854,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2899 u54 54) u64 64),(R Z4145 u84 84)⟩,⟨⟨Z983,(R (R Z5382 u26 26) u90 90),Z983,Z983⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7447 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u128 Z3242 128),(R Z4744 u14 14)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z4951 u14 14) u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5580 u29 29),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R u57 Z2516 57),Z3545⟩,⟨⟨(R u79 Z531 79),(R Z5150 u84 84),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,(R u100 Z2695 100),Z3786⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5292 u22 22),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u7 Z1990 7),(R Z7072 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z1103,(R (R Z5398 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7528 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3318,(R Z4767 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1200 32),(R Z5420 u29 29),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7643 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u7 Z343 7),(R Z5042 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5745,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2602,Z3649⟩,⟨⟨(R u108 Z585 108),(R Z5180 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6769 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2825,Z3840⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5331 u26 26) u29 29) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7255 u28 28),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u57 Z3034 57),Z4523⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4889,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨Z2407,(R Z7738 u28 28),Z2407,Z2407⟩,Z3424⟩,⟨⟨Z436,(R (R (R Z5083 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3708⟩,⟨⟨Z635,(R (R (R Z5200 u22 22) u26 26) u90 90),Z635,Z635⟩,⟨Z1914,(R Z6819 u28 28),Z1914,Z1914⟩,Z2856,Z3884⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5370 u26 26) u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2126 121),Z7391,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4671⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4937 u14 14) u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1384,(R Z5543 u29 29),Z1384,Z1384⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7761 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3475⟩,⟨⟨Z493,(R (R Z5107 u29 29) u84 84),Z493,Z493⟩,⟨(R u100 Z1740 100),Z5803,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2670,Z3758⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5260 u22 22),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,(R u128 Z2909 128),(R Z4195 u22 22)⟩,⟨⟨Z1023,(R (R Z5386 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2209,(R Z7452 u28 28),Z2209,Z2209⟩,(R u128 Z3247 128),(R Z4748 u14 14)⟩⟩,⟨⟨⟨Z291,(R (R Z4977 u14 14) u29 29),Z291,Z291⟩,⟨Z1487,Z5713,Z1487,Z1487⟩,(R u121 Z2538 121),Z3574⟩,⟨⟨(R Z543 u67 67),(R Z5157 u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,(R u100 Z2706 100),Z3801⟩,⟨⟨Z811,(R Z5308 u22 22),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z7118 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2956 121),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z5402 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u108 Z2274 108),(R Z7578 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3325,(R (R Z4788 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4793 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),(R (R Z5407 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7590 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3337⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5013 u14 14),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5719,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3613⟩,⟨⟨Z557,(R Z5164 u84 84),Z557,Z557⟩,⟨(R u100 Z1794 100),Z5860,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z2741 u54 54) u61 61),Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5318 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2044,(R Z7192 u28 28),Z2044,Z2044⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4871,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5429 u29 29),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2336,(R Z7689 u28 28),Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z5064 u22 22) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z5753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2612 u118 118) u122 122),Z3670⟩,⟨⟨(R u108 Z592 108),(R Z5185 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6791,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2831,Z3861⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5336 u26 26) u29 29) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2093 57),Z7338,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3055 121),Z4585⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4910 u14 14) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u15 15),(R Z7745 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3439⟩,⟨⟨Z467,(R (R Z5088 u29 29) u84 84),Z467,Z467⟩,⟨Z1717,Z5789,Z1717,Z1717⟩,Z2658,Z3716⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5205 u22 22) u26 26) u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6840 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z2876 u87 87) u103 103),(R (R (R Z4057 u14 14) u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z5375 u26 26) u90 90),Z971,Z971⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7424 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u108 Z3117 108),Z4727⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z4944 u14 14) u26 26) u90 90),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1392,(R Z5553 u29 29),Z1392,Z1392⟩,⟨(R u128 (R u108 Z2497 108) 128),Z7770,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3505⟩,⟨⟨(R Z515 u15 15),(R Z5139 u84 84),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u100 Z1749 100),Z5817,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2679,Z3763⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5277 u22 22),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6992 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u128 Z2921 128),(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z1056,(R (R Z5391 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u108 Z2220 108),Z7500,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u128 (R u126 Z3292 126) 128),(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4797 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1145 7),(R (R Z5411 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7595 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3352⟩,⟨⟨(R u7 Z336 7),(R Z5029 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1579 u15 15) u29 29),Z5734,(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,Z2563,Z3633⟩,⟨⟨Z573,(R Z5170 u84 84),Z573,Z573⟩,⟨(R u100 Z1845 100),Z5868,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2757,Z3827⟩,⟨⟨(R u65 Z853 65),(R (R Z5322 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2052 u36 36),(R Z7238 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3021 57),Z4359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5468,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7695 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),Z5758,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3677⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R Z5190 u84 84),(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨Z1871,Z6804,Z1871,Z1871⟩,Z2836,Z3866⟩,⟨⟨Z926,(R (R Z5363 u26 26) u90 90),Z926,Z926⟩,⟨(R u121 Z2112 121),Z7348,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121),Z4619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4915 u14 14) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1372,Z5502,Z1372,Z1372⟩,⟨Z2439,(R Z7751 u28 28),Z2439,Z2439⟩,Z3446⟩,⟨⟨Z484,(R Z5095 u84 84),Z484,Z484⟩,⟨Z1731,Z5794,Z1731,Z1731⟩,Z2662,Z3733⟩,⟨⟨(R Z699 u94 94),(R Z5211 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1931,(R Z6845 u28 28),Z1931,Z1931⟩,Z2885,(R Z4107 u14 14)⟩,⟨⟨Z977,(R (R Z5379 u26 26) u90 90),Z977,Z977⟩,⟨(R u108 Z2166 108),(R Z7444 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3233 u61 61) u64 64),(R Z4741 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5572 u29 29),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2507,Z7852,Z2507,Z2507⟩,Z3521⟩,⟨⟨Z523,(R Z5147 u84 84),Z523,Z523⟩,⟨(R u100 Z1753 100),Z5824,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2692 u36 36),Z3780⟩,⟨⟨Z758,(R Z5286 u22 22),Z758,Z758⟩,⟨(R u7 Z1984 7),(R Z6999 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5395 u26 26) u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2230,(R Z7522 u28 28),Z2230,Z2230⟩,(R u128 (R u126 Z3304 126) 128),(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4853,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5415 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2310,Z7630,Z2310,Z2310⟩,Z3359⟩,⟨⟨(R u7 Z340 7),(R Z5039 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u79 Z1598 79),Z5741,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R (R Z2582 u54 54) u58 58),Z3644⟩,⟨⟨(R u108 Z581 108),(R Z5176 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6721 u28 28),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R (R Z2767 u118 118) u125 125),Z3833⟩,⟨⟨Z864,(R (R Z5326 u26 26) u90 90),Z864,Z864⟩,⟨(R u100 Z2068 100),(R Z7250 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3031 57),(R Z4391 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1279 121),Z5478,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,(R Z7734 u28 28),Z2402,Z2402⟩,Z3417⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z5775,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3692⟩,⟨⟨(R u79 Z629 79),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1902,Z6809,Z1902,Z1902⟩,Z2850,Z3881⟩,⟨⟨Z940,(R (R Z5367 u26 26) u90 90),Z940,Z940⟩,⟨(R u121 Z2121 121),Z7383,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4647⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z141,Z141⟩,⟨Z1378,(R Z5532 u29 29),Z1378,Z1378⟩,⟨Z2454,(R Z7756 u28 28),Z2454,Z2454⟩,Z3470⟩,⟨⟨(R Z490 u90 90),(R (R Z5104 u29 29) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1736 u36 36),Z5798,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2666,Z3739⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5227 u22 22) u29 29),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6883,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2900 u54 54) u64 64),(R Z4149 u84 84)⟩,⟨⟨Z986,(R (R Z5383 u26 26) u90 90),Z986,Z986⟩,⟨Z2189,(R Z7448 u28 28),Z2189,Z2189⟩,(R u128 Z3243 128),(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4960 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5586 u29 29),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R u57 Z2518 57),Z3547⟩,⟨⟨(R u79 Z532 79),(R Z5152 u84 84),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1757,Z5838,Z1757,Z1757⟩,(R u100 Z2698 100),Z3787⟩,⟨⟨(R u79 Z785 79),(R Z5302 u22 22),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u7 Z1992 7),(R Z7085 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57),(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R Z5399 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u108 Z2271 108),(R Z7529 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3319,(R (R (R Z4768 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4865,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u22 22),(R Z5421 u29 29),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7650 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u7 Z344 7),(R Z5046 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1614 32),Z5746,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2607 u118 118) u122 122),Z3651⟩,⟨⟨(R u108 Z587 108),(R Z5181 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6779,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2826,Z3854⟩,⟨⟨Z897,(R (R (R Z5332 u26 26) u29 29) u90 90),Z897,Z897⟩,⟨Z2083,(R Z7256 u28 28),Z2083,Z2083⟩,(R u121 Z3045 121),Z4539⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4900,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,Z5483,Z1353,Z1353⟩,⟨Z2412,(R Z7739 u28 28),Z2412,Z2412⟩,Z3425⟩,⟨⟨Z440,(R (R (R Z5084 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R u65 Z1703 65),Z5782,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3710⟩,⟨⟨(R u79 Z637 79),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6829 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2862,Z3885⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5371 u26 26) u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R Z7401 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 (R u108 Z3103 108) 128),Z4679⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1388,(R Z5548 u29 29),Z1388,Z1388⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7762 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3495⟩,⟨⟨Z497,(R (R Z5109 u29 29) u84 84),Z497,Z497⟩,⟨(R u100 Z1741 100),Z5806,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2671,Z3759⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5267 u22 22),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1957,(R Z6936 u28 28),Z1957,Z1957⟩,Z2911,(R Z4215 u22 22)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5387 u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2210 u44 44),Z7488,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3254,(R Z4749 u14 14)⟩⟩,⟨⟨⟨Z292,(R Z5008 u14 14),Z292,Z292⟩,⟨Z1490,Z5714,Z1490,Z1490⟩,(R u121 Z2541 121),Z3575⟩,⟨⟨Z546,(R Z5158 u84 84),Z546,Z546⟩,⟨Z1779,Z5852,Z1779,Z1779⟩,(R Z2714 u84 84),Z3803⟩,⟨⟨(R u1 Z814 1),(R Z5310 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),Z7126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2957 121),(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z5403 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7579,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3326,(R (R Z4789 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4794 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),(R (R Z5408 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7591 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3339⟩,⟨⟨(R u7 Z305 7),(R Z5021 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,(R u121 Z2550 121),Z3619⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5165 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u100 Z1799 100),Z5861,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2743 u54 54) u61 61),Z3824⟩,⟨⟨(R u65 Z847 65),(R (R Z5319 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2045,(R Z7205 u28 28),Z2045,Z2045⟩,Z3018,Z4335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4872,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨Z2339,(R Z7690 u28 28),Z2339,Z2339⟩,Z3385⟩,⟨⟨(R u1 Z404 1),(R (R Z5065 u22 22) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,Z3671⟩,⟨⟨Z593,(R Z5186 u84 84),Z593,Z593⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6793,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2832,Z3862⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5337 u26 26) u29 29) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z7340,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3056 121),Z4587⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4911 u14 14) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u15 15),(R Z7746 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3441⟩,⟨⟨Z473,(R Z5092 u84 84),Z473,Z473⟩,⟨Z1718,Z5790,Z1718,Z1718⟩,Z2659,Z3718⟩,⟨⟨Z679,(R (R (R Z5206 u22 22) u26 26) u90 90),Z679,Z679⟩,⟨Z1924,(R Z6841 u28 28),Z1924,Z1924⟩,(R (R Z2877 u87 87) u103 103),(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z5376 u26 26) u90 90),Z973,Z973⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7434 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3211,(R (R Z4733 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,(R Z5558 u29 29),Z1393,Z1393⟩,⟨(R u108 Z2498 108),Z7830,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3506⟩,⟨⟨(R Z519 u15 15),(R Z5143 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u100 Z1750 100),Z5818,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2681,Z3775⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5280 u22 22),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6993 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u128 Z2922 128),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z1058,(R (R Z5392 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u108 Z2222 108),(R Z7512 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u128 (R u126 Z3293 126) 128),(R Z4759 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4798 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),(R (R Z5412 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7596 u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3353⟩,⟨⟨(R u7 Z337 7),(R Z5035 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u79 Z1591 79),Z5735,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2570,Z3635⟩,⟨⟨Z574,(R Z5171 u84 84),Z574,Z574⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5869,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2761,Z3828⟩,⟨⟨(R u65 Z854 65),(R (R Z5323 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2053 u36 36),Z7246,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3022 57),Z4367⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1274 121),Z5472,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7696 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3689⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5191 u84 84),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1879,Z6805,Z1879,Z1879⟩,Z2838,Z3868⟩,⟨⟨Z932,(R (R Z5364 u26 26) u90 90),Z932,Z932⟩,⟨(R u121 Z2115 121),(R Z7353 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3060 121),Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4916 u14 14) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1373,Z5504,Z1373,Z1373⟩,⟨(R u79 Z2440 79),(R Z7752 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3447⟩,⟨⟨(R Z487 u90 90),(R Z5096 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1732,Z5795,Z1732,Z1732⟩,Z2663,Z3735⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5212 u22 22),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1937,(R Z6846 u28 28),Z1937,Z1937⟩,Z2888,(R Z4111 u14 14)⟩,⟨⟨Z980,(R (R Z5380 u26 26) u90 90),Z980,Z980⟩,⟨Z2171,(R Z7445 u28 28),Z2171,Z2171⟩,(R (R Z3234 u61 61) u64 64),(R Z4742 u14 14)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4949 u14 14) u26 26) u90 90),Z247,Z247⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5574 u29 29),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u57 Z2509 57),Z3524⟩,⟨⟨(R u79 Z525 79),(R Z5148 u84 84),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u100 Z1754 100),Z5827,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2693,Z3782⟩,⟨⟨(R u32 Z777 32),(R Z5288 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u7 Z1986 7),Z7025,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57),(R (R Z4285 u26 26) u90 90)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5396 u26 26) u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2241,(R Z7523 u28 28),Z2241,Z2241⟩,(R u128 (R Z3315 u96 96) 128),(R Z4763 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1189,(R (R Z5416 u26 26) u90 90),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),Z7631,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),(R Z5040 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5742,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R Z2585 u54 54) u58 58),Z3645⟩,⟨⟨(R u108 Z582 108),(R Z5177 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1851 100),(R Z6738 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2769 u118 118) u125 125),Z3835⟩,⟨⟨Z868,(R (R (R Z5329 u26 26) u29 29) u90 90),Z868,Z868⟩,⟨Z2070,(R Z7252 u28 28),Z2070,Z2070⟩,(R u57 Z3032 57),(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,(R Z7735 u28 28),Z2403,Z2403⟩,Z3418⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),Z5778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3696⟩,⟨⟨Z631,(R (R (R Z5198 u22 22) u26 26) u90 90),Z631,Z631⟩,⟨Z1903,Z6816,Z1903,Z1903⟩,Z2852,Z3882⟩,⟨⟨Z943,(R (R Z5368 u26 26) u90 90),Z943,Z943⟩,⟨(R u121 Z2123 121),Z7386,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4659⟩⟩,⟨⟨⟨Z158,(R (R Z4934 u14 14) u22 22),Z158,Z158⟩,⟨Z1379,(R Z5534 u29 29),Z1379,Z1379⟩,⟨Z2463,(R Z7757 u28 28),Z2463,Z2463⟩,Z3471⟩,⟨⟨(R Z491 u90 90),(R (R Z5105 u29 29) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1738 u36 36),Z5800,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2667,Z3754⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5232 u22 22) u29 29),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6907 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4189 u22 22) u26 26) u90 90)⟩,⟨⟨Z989,(R (R Z5384 u26 26) u90 90),Z989,Z989⟩,⟨Z2204,(R Z7450 u28 28),Z2204,Z2204⟩,(R u128 Z3244 128),(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4971 u14 14) u29 29),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1484,Z5711,Z1484,Z1484⟩,(R u57 Z2522 57),Z3560⟩,⟨⟨Z535,(R Z5153 u84 84),Z535,Z535⟩,⟨Z1758,Z5842,Z1758,Z1758⟩,(R u100 Z2700 100),Z3789⟩,⟨⟨Z797,(R Z5303 u22 22),Z797,Z797⟩,⟨(R u7 Z1993 7),(R Z7097 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z1108,(R (R Z5400 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u108 Z2272 108),Z7566,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3321,(R (R Z4784 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4868,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5422 u29 29),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R Z2321 u61 61),Z7676,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3378⟩,⟨⟨Z387,(R Z5049 u14 14),Z387,Z387⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5749,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R (R Z2608 u118 118) u122 122),Z3661⟩,⟨⟨(R u108 Z588 108),(R Z5182 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6780,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2827,Z3858⟩,⟨⟨Z909,(R (R (R Z5333 u26 26) u29 29) u90 90),Z909,Z909⟩,⟨(R u57 Z2086 57),Z7295,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121),Z4551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4901,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2413,(R Z7740 u28 28),Z2413,Z2413⟩,Z3427⟩,⟨⟨Z444,(R (R (R Z5085 u26 26) u84 84) u90 90),Z444,Z444⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,Z3712⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6830,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R Z2872 u103 103),(R (R Z3985 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5372 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2131,Z7412,Z2131,Z2131⟩,(R u128 (R u108 Z3114 108) 128),Z4683⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4941 u14 14) u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1389,(R Z5550 u29 29),Z1389,Z1389⟩,⟨(R u108 Z2485 108),(R Z7766 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3498⟩,⟨⟨Z503,(R (R Z5112 u29 29) u84 84),Z503,Z503⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,Z2673,Z3760⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5268 u22 22),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1963,(R Z6961 u28 28),Z1963,Z1963⟩,(R u128 Z2912 128),(R Z4239 u22 22)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5388 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),Z7490,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3255,(R Z4750 u14 14)⟩⟩,⟨⟨⟨Z293,(R Z5009 u14 14),Z293,Z293⟩,⟨(R (R Z1495 u94 94) u125 125),Z5715,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2542 121),Z3579⟩,⟨⟨Z547,(R Z5159 u84 84),Z547,Z547⟩,⟨(R Z1787 u36 36),Z5854,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2719,Z3805⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z7132 u28 28),Z2030,Z2030⟩,(R u121 Z2961 121),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z5404 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7586,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3328,(R (R Z4790 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29994 ok29994)
