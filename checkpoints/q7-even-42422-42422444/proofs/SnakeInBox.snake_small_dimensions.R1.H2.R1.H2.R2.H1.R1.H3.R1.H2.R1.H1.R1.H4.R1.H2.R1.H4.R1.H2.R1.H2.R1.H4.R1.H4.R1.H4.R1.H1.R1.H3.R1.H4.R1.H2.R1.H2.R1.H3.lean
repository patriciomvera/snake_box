import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8560172045895129923620) (lf 90117)) (node (lf 10847144907794593103878) (lf 128654940913716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554259650) (lf 963886874261880904) (lf 125358554259650) (lf 125358554259650)) (node (lf 1941739) (lf 7453250292487068925960) (lf 1941739) (lf 1941739))) (node (node (lf 1138699) (lf 94567328710700) (lf 7969885257028256448574) (lf 1138699)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1103486371437723656) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 6125012663782550487052) (lf 2023639) (lf 2023639))) (node (node (lf 12147990677) (lf 9060319304) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091751) (lf 8633941016587685855284) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 134703462531104) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 909808493555613716) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 9150359765465805717532) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 9150639002936354357302) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 909811792090497050) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597573) (lf 819740903416971292) (lf 8781478932684030279718) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 119859250413626) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117661100425350) (lf 1053967664244621384) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 1116987274916986924) (lf 8191264204709729747014) (lf 85771370446980)) (node (lf 1369129474381430800) (lf 7896071249239915102252) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002017000365523092) (lf 1103490769752735756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 972854491231813644) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 126450682920971) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9150539922645040398388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1103509463195516966) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 8191246162823429537812) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 8412553052910864777244) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 1116994970222952506) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798918) (lf 6493929528659879837704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 7453376403172240179226) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 7969876238833885413418) (lf 1409392645)) (node (lf 26941055082509) (lf 14362001480) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150548947436481200212) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8560181037701221892104) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 864791193073483830) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 8634031084182186917932) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1103509461987557396) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 7969786150348663422988) (lf 3195139) (lf 3195139))) (node (node (lf 14564139157) (lf 1053959969877868630) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 864791189114060854) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 1103490773510832196) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 972859988789952534) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 1116978477548535836) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 1026926274868215872) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394278) (lf 765686706262507528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 1044936275599491104) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 14362402902) (lf 7305766438277950718008) (lf 1105927)) (node (lf 130303739076749) (lf 128657088397396) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1053944576715079738) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 8412535051706494795828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 1103512760656707606) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 1117021358502264839) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 954863182198439990) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007363) (lf 1103512766159634536) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 8191210135125922136086) (lf 3506491) (lf 3506491))) (node (node (lf 10773132750418740527108) (lf 117659287601196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 8043744292016778559552) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 7305649318299359805448) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 7305676355290286866468) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 8781623046772594769956) (lf 155655)) (node (lf 127005338427555) (lf 12214403126) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026937276495052932) (lf 1053958868151468104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941677) (lf 7010555456314998652936) (lf 1941677) (lf 1941677))) (node (node (lf 614411) (lf 954857684640038923) (lf 7453376426261984362564) (lf 614411)) (node (lf 12819243183) (lf 810742496027377708) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1103500665089097736) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7010456379322219577356) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670933) (lf 117657073008712) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669479) (lf 981883680853655604) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 1103473179177041956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7231871355800711905300) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 8412526031313100505116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 7896071256936496496698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074085041039229124) (lf 6124985639985762959368) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375437) (lf 6493992588950267789338) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204363) (lf 864776899690758172) (lf 8191237165519779430438) (lf 1204363)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 1117021358502264904) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 7453340364479616499720) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 864790088797028363) (lf 8781623065464292442182) (lf 253969)) (node (lf 105564995961004) (lf 9150449846254446313516) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775720983) (lf 1103466581033435156) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 7969732107153134878732) (lf 1810621) (lf 1810621))) (node (node (lf 14429905047) (lf 963886877550231636) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136309) (lf 9150548929844295155764) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803997) (lf 1103509463463952426) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 8781695095570539806740) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 8412580074508629049372) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 9150548933142830039098) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 7969669054559328321544) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 909817289648668704) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 7305739412282139934768) (lf 4630683653)) (node (lf 103915728511147) (lf 15704342600) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 8560262102494514708488) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 1053942377691824182) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 9150548925446248644652) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1103472078725873686) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 118759605059732) (lf 1026940568519524363) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1827033) (lf 1103509465208782916) (lf 1827033) (lf 1827033)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 954868679756578880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 882780298318970888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 999906875724562464) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 15436144742) (lf 8560172056890246201400) (lf 581639)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 954868683179196480) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 837768491569725492) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1103475377529241626) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 6272586620770541846548) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 98966515908636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855786745484361882) (lf 8486457137089800208438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8634112179769926238370) (lf 630578716770140168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 8560172038198548529174) (lf 3277119) (lf 3277119))) (node (node (lf 125906229436579) (lf 128654404042796) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 6494001586253917896712) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 7305703376888051138596) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 1105931) (lf 7969786164642314584102) (lf 286739)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630151028807) (lf 1035945568885194824) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503516619794991923246) (lf 7969786148149640167432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 981879285827190828) (lf 8781541999571487998020) (lf 1663115)) (node (lf 16040452267) (lf 9150395803058917769260) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1103463281961631756) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121032761) (lf 7969687071156861091852) (lf 8121032761) (lf 8121032761))) (node (node (lf 7822230220957683957892) (lf 128651921014856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 954862082686812212) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1103490771363348516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7305739396888977145876) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651824268) (lf 819740898920677404) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691405495) (lf 954865381221662778) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041038983332) (lf 7969660047360073564168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 7453250302382673575962) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 8560181054193896308774) (lf 1597587)) (node (lf 8633859947400709554314) (lf 117660629778496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 1117010363385823308) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958121) (lf 7453367386077380771848) (lf 1958121) (lf 1958121))) (node (node (lf 385031) (lf 98965375254580) (lf 8560262138778398425162) (lf 385031)) (node (lf 3959873587) (lf 981879282807144492) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1103475377126588436) (lf 65427317907479) (lf 65427317907479)) (node (lf 16510730462) (lf 7969741114352389636108) (lf 16510730462) (lf 16510730462))) (node (node (lf 10134659209) (lf 1035944469373550603) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 8486529193584326639668) (lf 12416639157) (lf 12416639157)) (node (lf 1576312102153994270) (lf 1103486374658949176) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195179) (lf 7969687076654419230742) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 85767007830044) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 8634103149472806371386) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608413863) (lf 693629111553441800) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 972868784883023904) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 7969876242132420296752) (lf 11074084997)) (node (lf 95119232770189) (lf 15301640268) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491845258) (lf 8486484176279750525014) (lf 128657491845258) (lf 128657491845258)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 102263910105146) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112755220) (lf 9150620983040286703660) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571222) (lf 1103483073842315286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1117012563415990362) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559987) (lf 100060658991158) (lf 105016045559987) (lf 105016045559987)) (node (lf 6913040483) (lf 1103509465343000646) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 6789149499130388987926) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 106115490054320) (lf 1035933474257207360) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500755017) (lf 999873890375434248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457383) (lf 1044943972181000224) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 16644104312) (lf 8191246182614638837816) (lf 1630343)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1103464381204840456) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 963875882702389312) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 9150422829054728552500) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885013) (lf 1103500666297057306) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 7305604288900155785236) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 10469605404) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 8486466144289054965814) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 6493884492663606050824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 8560262110191096102934) (lf 3195205) (lf 3195205))) (node (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734143692867) (lf 9150639008433912496192) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245323) (lf 7305658325498614562824) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424627) (lf 7231952429390097743908) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 7453313359374526644262) (lf 1106053)) (node (lf 32438747504683) (lf 105565599039546) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821732469624815622) (lf 1035947767908483144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943847) (lf 7231952413996934955016) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 1026915282369413164) (lf 8781623064364780814404) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 9150404810258172526636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 1103473177566429196) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 855760899175350284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777044238822162438) (lf 116557292929100) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 7896161325630509187124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253801626) (lf 1103483074916057126) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 7969876226739257507860) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 1035930175722291258) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616103) (lf 5682272789415183171592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 8560117997202043240474) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 8560081977201117233194) (lf 872488965)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1117019159478976588) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941681) (lf 8781532959386884407304) (lf 1941681) (lf 1941681))) (node (node (lf 81605370723245044590002182) (lf 981883684142137396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 954857684640301100) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1103490770289606676) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255903944894) (lf 8560054939110678544396) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14563860617) (lf 1117009265149542484) (lf 14563860617) (lf 14563860617)) (node (lf 12953526453) (lf 837769591081353270) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 1103500668310323256) (lf 1827031) (lf 1827031)) (node (lf 3440941) (lf 792716001010778134) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808796176) (lf 1026906483658915868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 105558217130048) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 7969687068957837836296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 891809487940616224) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221601413) (lf 1105996) (lf 8191246178216592326704) (lf 13221601413)) (node (lf 97318390243469) (lf 117661971955796) (lf 97318390243469) (lf 97318390243469)) (node (lf 182524098199564) (lf 8634112172065223917654) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 981886979388424203) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 819754093328646196) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1103492969447112726) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1053968763756265483) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1026920777310076982) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772459235) (lf 1103503968992739416) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 6272631650169745866760) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 7231871364596804927524) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 837764092583575563) (lf 8560262128882793775160) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 6493929530858903093260) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1035933474257109003) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 7896071253637961613364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 134701583253536) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 828743699054985236) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635348) (lf 126454307012636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 9150566945342316298294) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 7453115184498247565320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 828746997589868570) (lf 3260743) (lf 3260743))) (node (node (lf 1026919682161262724) (lf 117659824472116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 125351037075528) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458690218) (lf 8781397851398063046664) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3252619) (lf 7453340379872779288612) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7969885242734605287460) (lf 155653)) (node (lf 10847144912192639614982) (lf 136351522422836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 116561454579844) (lf 981901273039798344) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726117) (lf 7969759126551875895304) (lf 15906726117) (lf 15906726117))) (node (node (lf 106507) (lf 94563100622859) (lf 8191246185913173721150) (lf 106507)) (node (lf 7449600047) (lf 6715425585324827770924) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1103489669972656136) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 6272586616372495335436) (lf 2023607) (lf 2023607))) (node (node (lf 14295474325) (lf 9328754760) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091735) (lf 98961147363380) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 134704670638112) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 972858889278324756) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230797) (lf 6715425576528734748700) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 864793387868880954) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132933) (lf 5682263782215928414216) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 972862187813208090) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 837755296490422283) (lf 7969849215037097885734) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 125356808634426) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126457193447558) (lf 1117018059967332424) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958063) (lf 8781478916191355863048) (lf 1958063) (lf 1958063))) (node (node (lf 94567463469188) (lf 819754091852234763) (lf 8781560015069509140550) (lf 94567463469188)) (node (lf 11879702701) (lf 8043645201829859950636) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 1103500665357533196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 6272631652368769122316) (lf 2007229) (lf 2007229))) (node (node (lf 14429642899) (lf 128649974611979) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 8043744285419708792884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1103512761730449446) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 8560181044298291658772) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 864776895194464284) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 8412670162993851039802) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214755541699262988326) (lf 6789077433839769534472) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424599) (lf 7969885237237047148570) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 7453376411968333201450) (lf 2483134469)) (node (lf 1351106279510458404) (lf 14630469704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 8412697198885266473044) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 8781541966586139164680) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 100064886882358) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1103512760522489876) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 8560081960708442816524) (lf 3252619) (lf 3252619))) (node (node (lf 14564139145) (lf 1117010364392734806) (lf 14564139145) (lf 14564139145)) (node (lf 34638576115755) (lf 7822284278442500816950) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038111) (lf 1103492972534120516) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 999881586956828694) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 1035933474257174592) (lf 106115691421873) (lf 106115691421873)) (node (lf 8781695141208057757862) (lf 792708304429383688) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 891817184522125344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 14630871130) (lf 7305793459875714990136) (lf 73735)) (node (lf 6936768500368374268044) (lf 136353669906516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8634112174264247173210) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 8486322028001467220020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937160) (lf 134700509429786) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293453) (lf 7231799298206673846292) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 1117021359509012586) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 1116992771199696950) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7305793441184017317910) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 119858310889516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 8412679173491640680512) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 7453223270889304653832) (lf 61030076801067) (lf 61030076801067)) (node (lf 3162479) (lf 7453250307880231714852) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 6789167522324991524902) (lf 155659)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554259588) (lf 1117009263874179144) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906676909) (lf 7231916385199915925512) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 954857688331354156) (lf 7969885260326791331908) (lf 1155211)) (node (lf 16040468655) (lf 7896017206044386557996) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1103503963624030216) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 119856096297032) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 1026919677798449204) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1103478676735262756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7305658332095684329492) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651873428) (lf 9150395794262824747036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11732417495893935505438) (lf 8412580091001303466042) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074085041039229092) (lf 6493920521460625080328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391821) (lf 7010501423015074758682) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 85771235688476) (lf 7453376409769309945894) (lf 1335435)) (node (lf 129205167055019) (lf 12885491776) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259987013) (lf 963886874261880908) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960233) (lf 7969849198544423469064) (lf 16040960233) (lf 16040960233))) (node (node (lf 385041) (lf 864790093830291508) (lf 8560289158177139441734) (lf 385041)) (node (lf 1466419) (lf 94563100852268) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 134700106776596) (lf 48934106488855) (lf 48934106488855)) (node (lf 134156258083004) (lf 8560027917512914272268) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 100615985488019) (lf 963886874261880843) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023607) (lf 8412697181293080428596) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 693636808134836246) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 8486367050803601473564) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 8412697184591615311930) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 8191029983444245594120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 828753594659684384) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 7969822198936891752496) (lf 4630814725)) (node (lf 97318390292621) (lf 16643981384) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 9150621005030519259220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 8781623031379431981064) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 864793387331960843) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869924) (lf 8634058105779951190060) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804116066455) (lf 1103473178237517846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 7305766414088694906892) (lf 3350935) (lf 3350935))) (node (node (lf 118759605059720) (lf 1035947767908483083) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414164371814629402) (lf 8486367065097252634678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810649) (lf 1103512763743715396) (lf 1810649) (lf 1810649)) (node (lf 3375413) (lf 7231862349700968775702) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 106115624304824) (lf 963875879145537600) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 891787497707929608) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 1044942872669356064) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 15436177510) (lf 8781532985775163473976) (lf 1122439)) (node (lf 8707709974640019669132) (lf 128657222615126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 837768491838160948) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1103483074110750746) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 6789095454835348815892) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 8634031089679745056822) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7969885235038023893014) (lf 3309887) (lf 3309887))) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 8634058116775067467840) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 6789149491433807593480) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 7453277329477995986980) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 9060319243) (lf 7010591501604692099110) (lf 548883)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630687899719) (lf 1053959967663112264) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493627121710) (lf 8191147077034557440008) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1155085) (lf 981879282806915083) (lf 8560199085085080240196) (lf 1155085)) (node (lf 12819226791) (lf 7084369473998944649260) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1103466580496564236) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543862660726840) (lf 8781343810401557757964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237015) (lf 128649974579211) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 981883680853688372) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1103500666968145956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7969822183543728963604) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 819740899189112860) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 963872580610621498) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 8191020976244990836744) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7969786158045244817434) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 981870486713761803) (lf 8781541983078813581350) (lf 1597603)) (node (lf 8633913991695816810634) (lf 119859653066816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259986953) (lf 1026940568519524428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927409) (lf 7969876220142187741192) (lf 16040927409) (lf 16040927409))) (node (node (lf 385055) (lf 954862082686615563) (lf 8781695132953935151192) (lf 385055)) (node (lf 12282405043) (lf 1026915279751938092) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1103483073708097556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730430) (lf 7305676342096147333132) (lf 16510730430) (lf 16510730430))) (node (node (lf 12416376981) (lf 1053958870097805396) (lf 12416376981) (lf 12416376981)) (node (lf 136901614297269) (lf 9150611980239078457396) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070935) (lf 1103489673193881656) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 8191048005539336503318) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 954848888547246108) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 9150611983537613340730) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 7231817306008113594376) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 891806189405683744) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 8191237171017337569328) (lf 13221568645)) (node (lf 130303739125925) (lf 15435874380) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053962173196812426) (lf 9150566962934502342742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 954865381221548043) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 9150638997438796218412) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1103486372377247766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 7969876222341210996748) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 954863182198407222) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 1103512763877933126) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7969741119849947774998) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1044909887320227848) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 1044953867785797664) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 16643981323) (lf 8560181064089500958776) (lf 1122313)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1103466580228128776) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 675616912067182604) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 981890277923356683) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 864790089333997620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777877) (lf 1103509462390210586) (lf 1777877) (lf 1777877)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 9150548930943806783542) (lf 12953559221) (lf 12953559221)) (node (lf 1603338648727339076) (lf 6789032397843495747592) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 8560289131788860375062) (lf 3162439) (lf 3162439))) (node (node (lf 810742502000967812) (lf 12080185396) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 116553870311496) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962059) (lf 7453232278088559411208) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473779) (lf 7305739405685070168100) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 7969822193439333613606) (lf 1138821)) (node (lf 58827831877675) (lf 12482838586) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768226848774) (lf 1053962166686400584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958123) (lf 7305739390291907379208) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017446539126980612) (lf 1035922481355735084) (lf 8560289157077627813956) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 837764093523214380) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1103483073171226636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 882782497342226444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777044239291965446) (lf 125353386082380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 8043735278220454035508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 1103489671985922086) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 8191237155624174780436) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 8633895967397272535068) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 1053944574500208698) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273252903) (lf 675614713043927048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7305793443383040573466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 7305739408983605051434) (lf 1409359877)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 1117021358502264908) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908913) (lf 7453376393276635529224) (lf 1908913) (lf 1908913))) (node (node (lf 1302667) (lf 1026919677798285323) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 1116987273641558060) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1103492969312894996) (lf 122610110881991) (lf 122610110881991)) (node (lf 991297) (lf 7231916387398939181068) (lf 991297) (lf 991297))) (node (node (lf 14564139159) (lf 1035945571099918422) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 8043618185729653817398) (lf 16711622837) (lf 16711622837)) (node (lf 14967038111) (lf 1103503966845255736) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 855766396733489174) (lf 3457325) (lf 3457325))) (node (node (lf 1297054836638056464) (lf 1035913683047874588) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4362592289) (lf 954868679756546112) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 8559982879317617229832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211615) (lf 972874282441244704) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074183301) (lf 1138764) (lf 8560181059691454447664) (lf 11074183301)) (node (lf 103915728511117) (lf 119860995244116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495237412451287052) (lf 9150621006130030886998) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1026922976333217803) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 7822239241346715402292) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 1103500666028621846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7969885229540465754124) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 1035927976699035702) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 1103509466550960216) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7969786155846221561878) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 11543314476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8486457142587358347328) (lf 13356277955) (lf 13356277955)) (node (lf 16712016103) (lf 6493992579054663139336) (lf 16712016103) (lf 16712016103)) (node (lf 3441003) (lf 7969741127546529169444) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188989884648439812) (lf 837764098019508268) (lf 8781695115361749106744) (lf 1188989884648439812)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1103475376321282056) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 7231799293808627335180) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 1035933476740448320) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 8043645206227906461748) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 134702522892320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 855765297221861396) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 8486529194683838267446) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727093284) (lf 7969624018563054534664) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293511) (lf 855768595756744730) (lf 3293511) (lf 3293511))) (node (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 126450682921032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071986469458493610) (lf 6494019600652427411464) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3375481) (lf 8560145024297365651492) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8560181053094384680996) (lf 286725)) (node (lf 10847144912193109417990) (lf 102266795671606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125357547602052) (lf 1026937269984591944) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726061) (lf 8560054936911655288840) (lf 15906726061) (lf 15906726061))) (node (node (lf 221195) (lf 94567328743468) (lf 8560181067388035842110) (lf 221195)) (node (lf 11879702699) (lf 6862999537914772619308) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 1103490769484300296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 6493947545257412608012) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 116553870278663) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 954862082686779444) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 134705073340448) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 7453223277486374420500) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 7084360458003596869660) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211759) (lf 864793388137316410) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474179749) (lf 666607513789169672) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 6125057707475405668378) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 7305793449980110340134) (lf 1335431)) (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (node (lf 126458200121478) (lf 1053968763756265544) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943847) (lf 7231979435594699227144) (lf 16040943847) (lf 16040943847))) (node (node (lf 94568470126730) (lf 837768490630152203) (lf 8191327255104513048646) (lf 94568470126730)) (node (lf 12953460911) (lf 8412580083304722071596) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 1103509461450686476) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 6789140486433576091660) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 136348502523980) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 8412679166894570913844) (lf 1515577) (lf 1515577)) (node (lf 1810645) (lf 1103489672254357546) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 8781541973183208931348) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 864776895462899740) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 9150539925943575281722) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643271) (lf 7231799291609604079624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178841) (lf 8560262112390119358490) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 7969885246033140170794) (lf 4630618117)) (node (lf 1351104630041640972) (lf 15301640264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 8634058127770183745620) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 8560199052099731406856) (lf 811059) (lf 811059))) (node (node (lf 95668115947654) (lf 981884780365135883) (lf 95668115947654) (lf 95668115947654)) (node (lf 6863008549520194945170) (lf 8043744281021662281772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1103466581167652886) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 7305739392490930634764) (lf 3260675) (lf 3260675))) (node (node (lf 101165137297544) (lf 1117010363385823243) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967087321) (lf 1103500669115629636) (lf 14967087321) (lf 14967087321)) (node (lf 3244337) (lf 1044917583901622294) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 8043744272225569259548) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 1053947873035092032) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 828737101985218568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 891820483057057824) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 15301640203) (lf 7969876246530466807864) (lf 188423)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 105562444988480) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 9150404814656219037748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248486510664) (lf 1103472078994309146) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162383) (lf 7305586274501646270484) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 1117021359777448042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844155546) (lf 7896161326730020814902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772442819) (lf 5534653800828964536328) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 7969876227838769135638) (lf 3162431) (lf 3162431))) (node (node (lf 10773348927598900822020) (lf 125355869110316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 8486466149786613104704) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7969759141945038684196) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 6789194543922755797030) (lf 286731)) (node (lf 819750800901554310) (lf 117659958689846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 981902372551442504) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 963864887317676076) (lf 8191246189211708604484) (lf 1269899)) (node (lf 11745452199) (lf 8043591158634331406380) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1103509461182251016) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147449) (lf 7305604284502109274124) (lf 8121147449) (lf 8121147449))) (node (node (lf 117108525670533) (lf 125353386082376) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 1035926877187407924) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 1103483074781839396) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 7231916391796985692180) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 6863008536317934354460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732417495893667069982) (lf 9150449853951027707962) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9003056068993060733092) (lf 7231790284410349322248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440973) (lf 6789149501329412243482) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 85770967285788) (lf 7969885243834116915238) (lf 1597579)) (node (lf 129205167022243) (lf 12885524544) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 981901273039798348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 8191210127429340741640) (lf 1958125) (lf 1958125))) (node (node (lf 647185) (lf 98965375221812) (lf 8781650087062056714310) (lf 647185)) (node (lf 3691421747) (lf 954857684640268332) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 1103472078591655956) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577847519) (lf 6789149493632830849036) (lf 16577847519) (lf 16577847519))) (node (node (lf 118209782145171) (lf 981901273039798283) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023605) (lf 8634058110177997701172) (lf 66524816023605) (lf 66524816023605)) (node (lf 12913148743045081579550) (lf 1103490772168654896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326247) (lf 6051225692985136201750) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 8633941003393546321948) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 135805324288199) (lf 8559964864919107715080) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 882796790993436704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 7305766433879904206896) (lf 9463472261)) (node (lf 130304007577771) (lf 14227767372) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860392116362) (lf 9150639019429028773972) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007267) (lf 8560289124092278980616) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 864793392365174842) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869908) (lf 9150566939844758159404) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061571270) (lf 1103475377260806166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 7453340366678639755276) (lf 3383707) (lf 3383707))) (node (node (lf 118759605043336) (lf 1053962168632688730) (lf 118759605043336) (lf 118759605043336)) (node (lf 1414164371814563866) (lf 8633941017687197483062) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14899970264) (lf 1103500669249847366) (lf 14899970264) (lf 14899970264)) (node (lf 3391797) (lf 7969732112650693017622) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 8634112140179386712092) (lf 12013838499) (lf 12013838499)) (node (lf 106115624304816) (lf 981890277923455040) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500755045) (lf 909801896485847048) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 972886377069330464) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 15704580202) (lf 7453376419664914595896) (lf 1237127)) (node (lf 8707709976289488437388) (lf 136353804124246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 954868683447631936) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 8043618184630142189620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777879) (lf 1103486372645683226) (lf 1777879) (lf 1777879)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 105563585773596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 9150539923744552026166) (lf 12685107381) (lf 12685107381)) (node (lf 57731139264581) (lf 6124949611188743929864) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 7010510420318724866056) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 7969786163542802956324) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 116557292929035) (lf 7231952430489609371686) (lf 548899)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1117010363385823304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648378493358686254) (lf 8560081958509419560968) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 42334217805837) (lf 981879286095626284) (lf 8191327254005001420868) (lf 42334217805837)) (node (lf 16040452263) (lf 819749695013699628) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 134699569905676) (lf 117112149942421) (lf 117112149942421)) (node (lf 136904835801273) (lf 765688905285763084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256632915856606773254) (lf 128652189450312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 1026919677798481972) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867210) (lf 1103509463061299236) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 7305766418486741418004) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 7822239228152575868956) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 981886979388538938) (lf 106115691405471) (lf 106115691405471)) (node (lf 65428391796839) (lf 8559955857719852957704) (lf 65428391796839) (lf 65428391796839)) (node (lf 3391829) (lf 7305739400187512029210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 1035913685262712860) (lf 8560262118987189125158) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 125357211287616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745221) (lf 1035947767908483148) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958065) (lf 8191237149027105013768) (lf 1958065) (lf 1958065))) (node (node (lf 647199) (lf 963869285632622644) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 1035922479140896812) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1103486372243030036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510599358) (lf 7453250294686092181516) (lf 16510599358) (lf 16510599358))) (node (node (lf 14563860629) (lf 1053958868151468043) (lf 14563860629) (lf 14563860629)) (node (lf 12953526455) (lf 9150620987438333214772) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 1103490772705525816) (lf 1827035) (lf 1827035)) (node (lf 3309867) (lf 738672804677025814) (lf 3309867) (lf 3309867))) (node (node (lf 999903581552459926) (lf 963856087936204828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356228145) (lf 9150620990736868098106) (lf 35738356228145) (lf 35738356228145)) (node (lf 127008828350631) (lf 7305604282303086018568) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 909820588183601184) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 1105992) (lf 7453376415266868084784) (lf 10000375941)) (node (lf 130303739125901) (lf 15704342604) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 8486529212276024311894) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 666609712812425228) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 954865384912748602) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1103489670912180246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 8560172032700990390284) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1053967664244621323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 963870381587365942) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 1103503968053215306) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 8191102048734865047574) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 1621353597059760200) (lf 1071931485487104008) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342697) (lf 1071975465952673824) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188959098322862084) (lf 16644137080) (lf 8781541992974418231352) (lf 1188959098322862084)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 134699301470216) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 6051207673089068548108) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 981890281211904064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 864790089602433076) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 134701180551200) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 7969687075554907602964) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8412697182392592056374) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339044) (lf 7231754255613330292744) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 747682203089240090) (lf 3211591) (lf 3211591))) (node (node (lf 1026919682631049378) (lf 12080218164) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505183301) (lf 117653516157000) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 7969741112153366380552) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 8560118002699601379364) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 8191183122324250886182) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 12482871354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 1117012562409111624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 1053936877918584843) (lf 8781650085962545086532) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 864785691287486508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1103486371706159116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121530463204868280) (lf 891789696731185164) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 84023517546408279781031942) (lf 125351037075467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8412670159695316156468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 1103490771497566246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 8560172037099036901396) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 1116994970222919738) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 6051207670890045292552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 7969876230037792391194) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 7305793452179133595690) (lf 2483101701)) (node (lf 26941055131661) (lf 622664) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532535098123534404) (lf 8412679184486756958292) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130857723297968) (lf 7969885227341442498568) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1433739) (lf 1053941278180196404) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 7896161321232462676012) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1103500665894404116) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 7305703363693911605260) (lf 3162371) (lf 3162371))) (node (node (lf 12416360585) (lf 1035945568885194763) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 9150422830154240180278) (lf 16711688377) (lf 16711688377)) (node (lf 1826975) (lf 1103509464403476536) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 882787994900365334) (lf 3506477) (lf 3506477))) (node (node (lf 10625612834976808796176) (lf 1053928081825792028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35737953509409) (lf 963875879145504832) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805189808295) (lf 738665108095631368) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 891813885987192864) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 8781541988576371720240) (lf 13221666949)) (node (lf 130304007577741) (lf 125358553464916) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524098150412) (lf 9150639020528540401750) (lf 182524098150412) (lf 182524098150412)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1035930175722176523) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 7896026217641687826484) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 1103503964563554326) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 8560181039900245147660) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1117019159478976523) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1053942375476953142) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 1103509466953613406) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7231952421693516349462) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 11543347244) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8634031095177303195712) (lf 13624713411) (lf 13624713411)) (node (lf 16712016101) (lf 6789140484234552836104) (lf 16712016101) (lf 16712016101)) (node (lf 3457387) (lf 6789167521225479897124) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989885118226438) (lf 864785695515344940) (lf 7305793463174249873470) (lf 1188989885118226438)) (node (lf 7449468971) (lf 128658296356966) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1103478674856214536) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 7969669056758351577100) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 1053947874981527616) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 8412580087702768582708) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 134702925594656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 882786895388737556) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 6641602571436743295004) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 9150611981338590085174) (lf 12684992669) (lf 12684992669)) (node (lf 128108474425541) (lf 8559919828922833928200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 882790193923620890) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682631049348) (lf 125356405981236) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182403) (lf 128649974612040) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062978719843958954) (lf 7231889363602151653384) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408249) (lf 7305793448880598712356) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8560262117887677497380) (lf 548869)) (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 1035944469373550664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 6789194527430081380360) (lf 1941733) (lf 1941733))) (node (node (lf 352267) (lf 954857688062918700) (lf 8560262132181328658494) (lf 352267)) (node (lf 11879702695) (lf 810742495758942252) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 6789095450437302304780) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 116557561364552) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 963869282075738164) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 134705744511008) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 6789149498030877360148) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 810733699665920028) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576148511) (lf 7822284280641524072506) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307497435301) (lf 6051198663690790535176) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244363) (lf 6272631660065350516762) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 7969876236634862157862) (lf 1597575)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035945575395639430) (lf 1117019159478976584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 7305766411889671651336) (lf 16040943791) (lf 16040943791))) (node (node (lf 139275) (lf 837768496066019380) (lf 8560262136579375169606) (lf 139275)) (node (lf 12953460909) (lf 8633941012189639344172) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 1103512759985618956) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 7453223273088327909388) (lf 1941693) (lf 1941693))) (node (node (lf 14429708439) (lf 136348770959436) (lf 14429708439) (lf 14429708439)) (node (lf 35737953558581) (lf 8486466143189543338036) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810589) (lf 1103490771766001706) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 8191327227616722354196) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 7896071240443822080028) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 8412679170193105797178) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643239) (lf 7305586267904576503816) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227993) (lf 891802890870751264) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483200005) (lf 12214919222) (lf 8560262121186212380714) (lf 2483200005)) (node (lf 97318390292645) (lf 15435874376) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 981884783653765174) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 134700240994326) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 7453313345080875483148) (lf 3285391) (lf 3285391))) (node (node (lf 118757323341960) (lf 1117010364661170262) (lf 118757323341960) (lf 118757323341960)) (node (lf 32439015923739) (lf 8043645207327418089526) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827037) (lf 1103503967650562116) (lf 1827037) (lf 1827037)) (node (lf 3260721) (lf 6272631657866327261206) (lf 3260721) (lf 3260721))) (node (node (lf 2886000675) (lf 9150548916650155622428) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171377) (lf 1116998268757803072) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 855758700152094728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391845) (lf 972885277557686304) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 15301959780) (lf 8191237175415384080440) (lf 319495)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 9150639022727563657306) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 105562445021248) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7084387492795500675124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 1103473178505953306) (lf 14564384981) (lf 14564384981)) (node (lf 3211535) (lf 6125012668180596998164) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846779546229620890) (lf 8043735279319965663286) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 8191237156723686408214) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 9150548936441364922432) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 8781388844198808289288) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 8560054952304818077732) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 85771235328007) (lf 7305703377987562766374) (lf 548875)) (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 1026938369496236104) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648378493627318318) (lf 7453277314084833198088) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1400971) (lf 963864887586111532) (lf 8560181070686570725444) (lf 1400971)) (node (lf 12819226795) (lf 8412526040109193527340) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1103512759717183496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032793) (lf 7453178237092054122508) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283269) (lf 125353654517832) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1116991671688036404) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 1103489671851704356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 7305703368091958116372) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732412989545260630046) (lf 102259682246714) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074083391570215076) (lf 7305577260705321746440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 7969741122048971030554) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 8191246172719034187814) (lf 1335443)) (node (lf 6862972516324592599178) (lf 116561118134336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745223) (lf 1117009263874179148) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960177) (lf 7305793433487435923464) (lf 16040960177) (lf 16040960177))) (node (node (lf 253963) (lf 98961147199499) (lf 8781695123058330501190) (lf 253963)) (node (lf 3959857203) (lf 963864884029227052) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103473178103300116) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 7231871351402665394188) (lf 16040845503) (lf 16040845503))) (node (node (lf 7896026205551422750854) (lf 1026937272333533268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 9150566944242804670516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1576312102422429726) (lf 1103503966308384816) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162411) (lf 7305604289999667413014) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 9150449837458353291292) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8486529196882861523002) (lf 12819292319) (lf 12819292319)) (node (lf 135805324288167) (lf 8781325793804024987656) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 891803990382395424) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 103915460059301) (lf 14362001484) (lf 103915460059301) (lf 103915460059301)) (node (lf 128656485138570) (lf 8412697199984778100822) (lf 128656485138570) (lf 128656485138570)) (node (lf 2007251) (lf 8781695088973470040072) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 102259413696523) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 1103478675795738646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 8560145011103226118156) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1053962168901124186) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 9150449851752004452406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 1103503967784779846) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 8191093041535610290198) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272048) (lf 1026926274868248640) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273498697) (lf 972852292208558088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 999907975236206624) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 15704612970) (lf 7969885253729721565240) (lf 1368199)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1103463281693196296) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 963875882433953856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 8412553066105004310580) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 1103489671180615706) (lf 16711885015) (lf 16711885015)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 10469572636) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 8043744286519220420662) (lf 12685107373) (lf 12685107373)) (node (lf 57731139264549) (lf 6272523563778688778248) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 102266661453876) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 8634103152771341254720) (lf 42336097181763) (lf 42336097181763)) (node (lf 13355938164155175485482) (lf 7231871349203642138632) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 8560081973902582349860) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 7305739406784581795878) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1026940568519524424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 8781442887394336833544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 1026915282100977708) (lf 8560262135479863541828) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1103472078054785036) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933528) (lf 828739301008474124) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777031044682629126) (lf 136348770959432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 1116991671688069172) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867162) (lf 1103512761596231716) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 7896026204447548293148) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 1026922976333332538) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8781316786604770230280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 7453313352777456877594) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 1053928084040663068) (lf 7969786166841337839658) (lf 1089541)) (node (lf 8633913991695749628042) (lf 126456722931776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166948361) (lf 1117018059967332428) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941737) (lf 8560172030501967134728) (lf 1941737) (lf 1941737))) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 1116987273641525292) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1103489670777962516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15973728446) (lf 7969759128750899150860) (lf 15973728446) (lf 15973728446))) (node (node (lf 12416376969) (lf 1117009264881107028) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 14967070879) (lf 1103492971728814136) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 747680004065984534) (lf 3375405) (lf 3375405))) (node (node (lf 35736342749213) (lf 981870486714122268) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356228129) (lf 9150639005135377612858) (lf 35738356228129) (lf 35738356228129)) (node (lf 135805726941383) (lf 7453178234893030866952) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 882802288551657504) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 1138760) (lf 7969885249331675054128) (lf 11074117765)) (node (lf 103915728511141) (lf 16643981388) (lf 103915728511141) (lf 103915728511141)) (node (lf 182524098199620) (lf 9150611998930776129622) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 963872580610506763) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 819754093060210740) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1103490770423824406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 8781532961585907662860) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 981884780365283382) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504023779) (lf 1103509465611436106) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 8043735284817523802176) (lf 5033730115) (lf 5033730115)) (node (lf 15638257893) (lf 6125057697579801018376) (lf 15638257893) (lf 15638257893)) (node (lf 3359083) (lf 6789149506826970382372) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 819749699509993516) (lf 8781560007372927746104) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 6272568601973985820684) (lf 2040055) (lf 2040055))) (node (node (lf 10182981046450943836164) (lf 1026926277485690944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040025) (lf 134701314785312) (lf 2040025) (lf 2040025)) (node (lf 3162391) (lf 765693303332274196) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 8634058111277509328950) (lf 12953559197) (lf 12953559197)) (node (lf 13134550210374361710628) (lf 7305541231908302716936) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227975) (lf 765696601867157530) (lf 3227975) (lf 3227975))) (node (node (lf 1026915284114751620) (lf 116560312827956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 119852807848008) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458690250) (lf 8560036922513145774088) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3539315) (lf 8781478931584518651940) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 810733704162213916) (lf 8560118003799113007142) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 117660227125306) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044291) (lf 1035953265466703944) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958119) (lf 8191183105831576469512) (lf 1958119) (lf 1958119))) (node (node (lf 774704907278172292) (lf 1053936880133685292) (lf 7969903275824812474438) (lf 774704907278172292)) (node (lf 1369121227842879504) (lf 7822284272944942678060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9002984002601856041108) (lf 1103489670241091596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 909804095509102604) (lf 2007277) (lf 2007277))) (node (node (lf 10671546515) (lf 126452897726540) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 8634031088580233429044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 1103503965637296166) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 7969885233938512265236) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 8043618171436002656284) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1026922976333365306) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 8560172040397571784730) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 7453367404769078444074) (lf 4630585349)) (node (lf 24741897609229) (lf 14227767368) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098123534344) (lf 8634040113371674230868) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 974931) (lf 8191246156226359771144) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 1116991672963498036) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 8043735273822407524396) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1103503964429336596) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 14563844233) (lf 1035945571368353878) (lf 14563844233) (lf 14563844233)) (node (lf 1116998273120780468) (lf 864791188845625398) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967070935) (lf 1103489673596534846) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 891795194289324054) (lf 3522861) (lf 3522861))) (node (node (lf 1297071879269629968) (lf 1116978477548503068) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362477601) (lf 981890277923422272) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394310) (lf 747672307484590088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 909828284765110304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 8560262124484747264048) (lf 13221798021)) (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 6789068428839538032652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1053944574500093963) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 8043600170231632674868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882121) (lf 1103509462121775126) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 8560199054298754662412) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 1117019160754192486) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1116992771199664182) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 1103512765488545886) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 7969822184643240591382) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 9150539929242110165056) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 7231862342004387381256) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506539) (lf 7231889378995314442276) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9195012228) (lf 864785695783780396) (lf 7969876249829001691198) (lf 9195012228)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 6051225687487578062860) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283283) (lf 1053947875249963072) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 8486367063997741006900) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 134703328296992) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 891794094777696276) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 774704902646890524) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 9150620988537844842550) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474425509) (lf 8781280757807751200776) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408201) (lf 891797393312579610) (lf 3408201) (lf 3408201))) (node (node (lf 10846928735012479320070) (lf 126455917625396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 136347495530568) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 7305676339897124077576) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424633) (lf 7969876235535350530084) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p33045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d960ca83bf0ec946e68dc8074a417021406b817102a545862b280348ecb033c0b891b922c11cee403876507191cae3f5873a8e3f1cac3df871f037d482640387650715481e067916083130dd4132418783121aa40c34f019e0205cc0b88e669e033a7c0ba8f00a40b09d406883b90539480e02690cca363067c03382f5236148061dc81bea3ff1bfc3b5838e884f01c421351fda2e61d9a8fdc36f06c947e630d86b6a39b46043b5c7bf0ed544fe13f8067033e4734393913e8e171c2c39547278e4e1fe43b34703900e1c0a08ac0d5022947de04681ad018945960198408a18f048407746eb811e431a05cc6eb01711bee012801f00fd1ba603180b900c61ba43fc86fb22c906e61dc81b8a3eb110c52151f3810e464a8f8c2f50d8d47be3b986cea3db01bc2d88424a3af0f648eb51eb80c647aa03ec06300f947ae367807ca2db45b405c51e984f244fa8f3c7750f0b20243c251e5811e45be14280c488a302442284777817245bc08b46e581721b9437488070ff21b3c3bb8077000e10528f1c06f050e03128a7c2f5229d478617a9192a3bf00e404d51dd819e11942cd91d480f302e437486d300f11bbe37780b8a3b7018c08b51d9824a0c728ebc5e50895475621986c380c61b0a8e9c6e5017147468a082008fdf202c3f78648a39f018c01e8074a39b0d141c451cb8da61d128e4c0cd04e6453a8e3c063007e10e403b51c587720a828a7c06323021efc39581ff002200148a7518180c61b5c37f9180a2db45b410247698fca1da28e1c239055147068b98706a2b7005c05c915b0d811cd63df8734a37f072c134477d8eda1df2385c7bf0e15449e89391a0a37b015c12891bb839607ca373c6e7017146e68ca81b8a36f072438451b580c6031c04b807723671b4c36f51b181b2045210ec345043944de0379136a35f021c10e475b90161d6a8d6c38122f91b8e39a87bf0dc546ae12c82a8a3530a1c10651a782660f2a89bc287226d1ebe40587aea34b45cc39947ff90021ffa376c6ed01711e564058794a3470abc16650e5855e0d2a397c72f21ca0a728d0c2af05951bce37988090da1467e0a8917ca33b0b6c0f9517d855e45f28cdc8070e5d46660e3859f040d465e3fc8726a32b1c6c369c7f90da545860339160a327019405c916f023945f6165911f06951d6640687588e631cc48be829e8dbb202436e513ba2760a7a8a2c649228a1f128c4c08700ce071c8c4821f0e4a46464048730a2db45b4393516b80ce4622391c19502e602e404c86e5100e1b6a365c08b009a027a364c77d01721b2c37746bf8e461cac35f86c90d9e1dec8b5518f8dd202e2361c0b90dca1ba435f86c30d9e1ddc8b5d16b00f146363fc8776a3171cac3df877aa313071c100518787b212bc20e518580ca1b1a8c1c065019e02e437286e90d7e1b0c36786fb230301d40018114a2ff0144866517d90121d0a8bdc1a522f3019408a5177812203128bad16f01711b1e36380b8a2e71fe437d517181a20ef489e516f8df645b63fc86e88d8f1b1c37547498d921d228b5c007082d1bde40386f6a2d3019401e80cd22cf01d489cc0b922721b3a384c29300de0c0410646fd8fca1c22363c6c70dfa04528b2c20d05d204528a5d14b0e45458e0ce8114a2c300ec03a515f900e1c8a382c8090e091dce4038772a2bb02e4382915b90121b9a8acc067077a07fc0dc8723100e1c5a8abc1b9017244e438b4169811a05a28aac0b90dca1afc8a9c7170375454637e87e50e51453e08a8075229b1bdc8a5c8070d9d452638c914790121bca8a2c80d0fd907f604781fc88a7024422951438d921caa3ecc80b0fb1450639580b90d921bb20fec28f046507d60fa801f03f905b6046816ca27f071c0ff416d81ca05b289ec29d227702e43a09139900e1b9289bc1c9041944d603782930392083a899c021006607ca898c053219944be046816ca25b187c359511fa23e1d620e9c1d303aa197a895c129063d05e60a88178a25303c40a351278ffa1d36405874ca24b199c15982e0a247073401a512186e2040433082b506760b8288fc80d0e95447633282b502120b8288dc46f09191fc63f886488f2f20043cb47ad8cee1aca366c6cd0f5a13f288cc4ff0696445e3da87c30ec1445624584fd22271e4c888c80d0f59443e33085db0d2d4436293818ca21713fc884c6490f6220043f8510789661e4c3cfc80d0f3d44161b18365058208c23a7c8010e9d440e15280c4a2030ddc35550ff851e08ba87ec28d046143ee26d90f988da122a87bc01d0062100a769ced30482414287ac36306ce43ce04781cb051e08c2878c1cb049e08ba877c39706c543b626484c301dd43ae1f1844ca1d302441f18452a1cf0a7c39190e5900e1d02871c36f06cd4386403876488470dd4355442180e2108c3428420a1bf1de486ec7e50df916b621185a58b4a16b432f50db86da0ad416f41cd839a073c32f44cf8d0a133c86cc0710845435e03884208f73201c3dc469d8cc21a7286ac6610cee1a6a226c0910899135626a8655099d434e2a386aaa1a302441ee844ca19f01c41ed8422a19b01ac03f50cb80d6108a864c1f103d200d2863c291046543160e8822ea187110c2f550c18ffa1f1e40587c6a17f110c28150bd8b7642d285dc0ed02cd42e623b8479006942de1588383069142d60e8828d0429) (ReplayFast.packedGroup 6 0x4bae11485f891bb15642c5434d810a021c1c0834d072e2372974c78f0f654b9e157834ea5cb0a440e58230a5c7022404392de8fff1ffc3ed52e1873e03122f5c089010e17aa490c0890106248296fc5530bd92566041878f0112248622c89208bd718342f5861b12b14b763048422a5b711bc28152d98d021ae296bc0670ef646348a192d5a31e003410052d38112118c3e152d1803a07ca967c3db21ad4b3602c80a0a5970b6c02d81f8a5930f6421992b6a58f010403280c9258a045437b86daa58b05dc04b52c384ea0ee41c452c18cce198c0fc52bf807e033c21c8076a57b157c2fb52bb8a4e064295cc03f085a4ade20b92b5a3de01da959d05120ae10dc8275051885a10c482852b1809a0282957c1a901ca0592956c50f21754aae34086b2a5530ee40cc91b8a54f068c17a9178a54b11ec28f85330a294a8e1ed9242a4a7180c92952a182ca05a407685148e6308ec0e28730a31709e40e3834505ea462a94fc4a50a6145862b391608b6f16cc2db865e8ad315a432f529d8a521aaa94dc25b0d554a6634186b0a52f0f9c1f2865ea52b0bd48d8915103fd4a4e8eb8402a5231f8c3d884fca34b4694111518ba316088a947c46f09f94a360b782c701e94a2e0e191cf229607fa944c2b305bd0b2606b82c8a50f01b40d780c4a50b0f1c35552838d0214e435a528180ee46ce8d980989f7f05cc7df51538dee454a93fc01b219949f62ac8588a4f706bc14483c506060ec293cc60124ef186c2fd5275809e4332939c23923b949c631c86aaa4df09f48c7526d83660ec2935c395018949a6144926783660312932c1b32419498e1ea8414a4c348ec03a525f81ba04ba92ec1af00da483292dc59321b149660dd80990dba1c62164c047059203d292bd1d7080d49561789162a4a715642fe52518dea1b7a927d151040949360b981baa4971324212524987b612ec86b46e381a205dc02086e2a48f0abc1a446e3847a1b8a922c03900e9490e26490d6a4830b4c0fc523f822e4544103523d8c6e1aaa91dd1db0da948e6174833ea46f0f6c2015235839a07da919c6610d5548c68be80f4a45f09cc2cc90e7040148b637b86f0a45712bc08e5229a16e489e3b18648a44b122407b51c1822e47040aa522382e206ea133c267076148861ed8426a43f071c8af919b03fe088c1748341076148762528593084d486e362874aa317462c399521987621a04133c2970d61098e13386a704c51cc61388731043d485e1d9833ea42b1b4c03e520f87b610128efc3db080d477604b91db0dc11b8e04b86e3043d476e38e81ba8e5f021c11d81c50e5d475e1f083df0cbd0986130920ea3a70eb406251d180ea47268a69162a38b0ec414b91b58d0214e4358519da2861b5c03a519988de0fcc245518ba32e47a2190d1e90e5243748b143198632195c1905189a316105a374c06f0dd1461e2348614a2b303448ac472f84e21cba8b6c06723a145a6033916c8e47032439145ad80e216b2406c27323b91afe03486be9017065c8b444cf899e134210ec0870439202613a91c4900f02248eb480180d246623fcc461230d1fde04191b4822b065c08a407f80e201fa3fac07101891fc60cb91da8fd7065c8e447e98106477a3f3c27923111f9602d919c80eb018c03a407b80c601ea03bc06300ed054e042815283ff019c0ff409b8106026a10fc087043d0556042815482af02140ab441980d2106220bc069082d025e041809688930224224441580d2105220ec0690839106e034841a8407019c101420780ce081a100c067040108160338204823b019408e411780ca045a08cc0650231046e032811a888f0224223409981060262111c0870445112e044844a8443021c11047e390021fc23d1c8010f451f2640087c88f17202c3c547a78ff21e9a37ac7f90de91f0e40391d28d7b201c35e4783900e1f8a3b7c8070f051d8e3b787628eab1dbc3aa473f8ede1cfa38ac76f0e291ed63e187b48f371f0c3cd47918f861e42389c7c30e251f763f587dc8fa31fac3e8478f8fd61e3a3c0c7eb0f011f2e3f587ca8d8b203436247d7901a1f5a3b6c76d0fd11f563b687d48f831db43e047ab8eda1eaa3dfc7bf0fcd1f4e3df87d28f7b1f943de47a98fca1ea238ec7e50e391b0640486c08ee320243b8472190121c82324c7f70c911fce3fa86488fdb1fcc32446c58fda192200bc6c5002d1b0636080168d7b1af400b51b9819a018c8dc5213868a067c13d8388a3d3019c8f4516381b201948b1520b832a482a8d4c06f235144761b6911ca1fb023c87e50ff811e43fa878c08f21e1028e04580a28b17198c2c542e38cce0b8a172c66705c942f603790bc841b01bc106444f8122113a10ac06f042908460378210841f01bc107421380de084a11bc08f046d08be047822e8463023c1184233811e08ca862c08f218908d604782348d2f198434b449d8cca1272097c06d025d028604580a0813f022c04f40a5811602922c4c6630b11164633185908b1b198c2c6458f8cc6163a251c6650945127e332849e8937199424d44a18cca1282170c66705c10b9e33382e685bf199c16f46998cc21a6234dc6610d3542ee04690ba82cf02340b34165811a05920b5c08d02d510960388424a21f19e488750db8cce436a908c3e321ad42d603790b4a41f097c355520d852e0312397c72f043d)) (q (ReplayFast.packedGroup 6 0x39fe29284e725f5253e30a87bf0dd92126045808f011a4434424881d1d2a4e3c964886310b6054404a8e829093253c35282f9067a21d488680bd0056083411c80910116006c047821b1cfe0f1474292530bf607dc319861910920d1474488670b9a21aa744cecf047e3fea424c2390056006c0fb80bd041a022c04688491d1208fc7738f8a9d1339c474082f51d113a16464883727263a14292938e9d0b022c0468ee11d3139fe10d894f005608e4048801b011e4e547428e7f03ee494c4375395a21a086c35291a72727147c3ab4f858e9a4682742c08b011a08fc11d8e84929f443440e8239003600ac7c2837303e60f1c1e0910d0122023c9ca939f1d2a3a644a7834524a64e4c73f539fa71e4b2443153958472006c01581f3273e216a9c9c84503be219a7c2d10d272a3e1440e8e95043618044374ef78aa615d24a7ce950436253a774c21b1d29253e048808d2726253a74ac08f1dd23a540b981751ded3a56774808b011e396c0b88e94a72b024404686ab0c9e4e5428d881d10c6022c0468151192632a40bb8ce29f0b4e3c96486011f094e7e045808f011a054404a8e7f1d0a08ec7414f858122023c046881d10c6216c43781511f091d5e3ab8836a73b196c172539b888613f2964c091011a14849645399812202349c9c5350a314e3e014801b067204429c6c55304364e2622185eca70b12347c4c2cd1f0f1d543ce4e7f8116023c0468e7f1f0e08f47c452c988ea146a7c2c21b08863e42796c33903e53b9e7c282f51e593b8677382f51dc23cac0bb8e7085f30be49c292c9067a21d2964c2f9017600a4097938710e93dd629584fe9dcf022c0468f751dce05dc740527ba58209aa93bc60904d13dde10d834f0bd23bee3ee875e9ddb1f2c2b94ee98116023c0468e831eee05dc77442f985f20e049c4487788be4b2217cd393103a02ec014812f109a3bec9c28eed05f249ec28e475782a2253a28ec4ed271d0be601480bb025e14743408eed0d4a024404782f90bfa157c2fd86590d5e00b427690d909990be604586a50d52023c1348029017604bc048808d05f2231c43b88c902a2086c7c8844311850be608982b10cde49dc3ab82f9064a0f4228ec091011a147293bc0910eb60d2c1a4815124ee086c952894ea4ef02449528894a34f024404792769ddb3a6435491a69d33022c0468e991dd93bee01480bb273213b40974e99a71a3bec0ba8e98a73302ec0148f7ba72e04ba776ceed1ef54be633392f8a72f14e42a653958052006c333866502214e4e01480bb025e4a0c05d80bd076244361bb910ca7230ddc1e5510d81160234886538fa36a14e42a686350d520f42776ceed02ee3a229c6c17102e639829c5c6bb11993a860ba8ea0a71300a405d9283025d4e1e33d84ef0d35147623d853f0a394e1605d8029025e02f41d89282a7070a340e8820ea70310e49bfc57114894df68e3937ba29a45e29bcc28726dd4dde02c80a2a6eb297452683f5147d4dce09484730936433c26941d783ae076432f5371810e09c4376536f8392083a9b6c0a306fa0282225c45f07b210748f3844aa6d7019c0e186bca6d3118c1ec859f08394d9e2cf841aa6cb03643bb536384fe069c8c75361819603446b4535f83560d740b2535d850a091c9adc1cb045d4d4e0369352a6b311ec4ac53578aa615e248dd347018a02341b3490d921a24041fb891a921b0fe41f9890c8fff1ffc2f452b5a56a10529aac44d0bfd1eae3d586d8a6a701c426a535189f6111a9a7c4431d1d4d362dd8214a697067406c8152a6930a241d8522580924892309c5e50c254d1e047828f01891bce21b84890de601da9a2c0d501b2394a379c6f301ed1dde0328776a68708f40e391aea683017c01a533f838a08fc8d745618ac21a1c32f47278e4e0e3299ec271038a08ec10f533b88ce165c20b5339835203940975175832e45d408d533785660dec170533583560d7414783b0a6670d7487f53318cfa0ccc34d439187220aec1b0532f8aa215d2996c4f70a4e1532995c10105c14ca6084833905c14c9e29286aaa64b149424d53238cfa177434c532188f6145a98fc0df02c94c7630086aaa6370cf434d531987c6436298bc57308171f243ed440188020084205531580b24c4e1ee8402a6231a5c329858a91bb177446e530f8eaa0b2a986c65b0b1d4c2e290847509394c2615a8366a60f1e543e385730c86122a982c47509414c0e0f682e4a6030ce417352ff8d120c7297ec6590b16162402f83df08054bee239849ca5f30dcc35552f785660b8a97ac37305c11cde3eb8736a5e7447c8d152f18452438a976c5590bed2576291895982be145a4a5c55d0ab600d2498c4750a29248632a8514902f194c2c747df854603121a6c34d12b21eca282c36f0d550d360428089069a11ac282850312951416282834d0caa1ac430d92ed102e020424087df089e14623efc6550d62188c35a81ab018917ae31180c4869b14141a686b10c461ad49768817010203140d585171262252a1a6c67712ba14143ef85eb0d6e24843c487590d760d323efc7df0f22248249ec1030939141604280890a5614d429c894b127a11c428252ef81e605ea498d2ed010a022496d85010a0624c4295846b08e224f434084e7099a433c24d52ed810a022428f852512964b6c49848f9854e0f321a6c34d11f1) (ReplayFast.packedGroup 6 0x20d4717859f1c7120d6038806b085220d470653fb80e201ac833ce41085238da4a7d45b0a8e01c4035863b0c6248f416c894f1c1636a62148e0c929f024c041807100da01ac030827326c220d47178da51b9238e4255819708ce226e3bb94450026107241ac06b01264d84038806d004a10a40228da71b96065c41a91dd047209043f28de0906b02fc038806b004600640b78173022236d49569324878f151c038806d00d638f46448da91b9e065ca2f8d7b010603241e38e33085639243188e4b08ce253a1e3c06b0a8e3224a2f8d7b00de37d40138019080a0f1c72486310bae504443443c78a8e518416c86a700d6373c0378df5191201c471e80bf0b96166c1e3842306de0df49e58db902e620d49fd910f0d0e0cfa1e3c06b0b96151ca3086a71b9e3224060889b078e0aa4a2b489b80de01ac6fa80711c7a166c2e586a70192020c0368da9032e0304012829b04e618f444d823d1c0608bc118835706e218646dc81731069226e030889b227650d4833546180d632240388e3d247a1aac7249431085638caa2fc01926da028ca2ec6090d55061600c8184a8b701c40358c89190a10a4641545780e201aca2b54598cee1a5a722c06f00da01ac2178dad1bee374c7228dbb095609cc0cb808908be4d921e3c07100d6434c1e394579c2a38342178e10a8ab065c0df5453818201ac0128239045e514c6b5823b1add514e11e82411bb1513e01380192897199433184069c8f01c40358e471c7e10a471a923b8a9a3c9e01380190932100a70fcd9300d63c9c2a481411c3d419e207888c925f243448c83f5125d3c9e6c98f27085a01c42a490669e4f364c2a48f26a0cf05048384f2789e63c9a829c63b20a53c9e790814120cd3c86013801908053c6e91d91ce9c4338842158e189b2701ac0388d9328963c826c9cd93085a10c4a278f271e365146013801909e6100aa27c06b2895365e035806f1b120a041398d970c66362aa26c6930d8a1fea6c9c06b1b26512e03694498a92051aa23c67f0b9151163bc918d21ba463c0058116a887196432984d2a88310441004723810a1c8a0f2c1c304e600f406687eb00ea0bcc36786d1059a457c39081e5283e0802a1fc27f229d50f62c292ca8b8f1d3416845c38b8e194c2e1543b804e00643328663080e32daa1cce55032e394283cd079087610c48395079a0de10cc83c5437a86e10e42169072a86f418c2199068830b061404f525182ee4942746ce8d1efe05d474e4e8d82ee05c474654358bae1a149fd543385ea09fc8ba5431804e00643038404a80f19fca03542f87b2111aa16c59f0c2950ae0ce9364929f01bc0358df500c2392ca088281129d50a61e0833ea84f35a46c28d6302e6360a6b4d4271ad205d46d8542782ee05c46b3542583be15ea928c09924a203da711c601089d381e14082731c4618cc70352b7802a001495b540986e25022a11c6770d3150863038588a83f15442b9541d86ea0a9c1e8541b8c161aaaa0cc33d21a9505e33e83370d354ae61ea92b8a82b486c1655413a5924cbaa08c07100d6392c2cf8e3ca81f01c4036806b1b4e36bca06c59f10d1502e036806b1b560bd471654098a46057c0c5540780e201bc30f85c6a80b091c1545403872e50061b583cca7ff148c35553fd9f0e468a9fdc07100de155c2e253f9803200940fc837903ed4fde037806d073a0c629fac0270a1611329f9c4df10a949ee351927aa7e3007c10652c383324b0a9f7c27322d91afe35f8200a7db0dbc1b153eb87aa10a420a53e983864f9e1408200893f0084013802d006642e424f53e58b624dba8abc199076e455a9f1c6830d65143e287912ea7c3074c10653df89f6055a9eec1a705060e3a9edc19d01b204729ecc3eb0cbd4f5e28890eaa7ab09e410353d380ba10129e8c1a302394f3e2cf85e5279b071c100872d0eda18429e5c17f263d4f262f993c787d6113a9e2c4e7272d4f0e3ee87b2a7831f5c3a5439186d60e422b6c74b0eaa1b14402856d0d254efe013801908094ef6036806b028d442e158815122154eee1b586aaa773187c9dbc67f0d614ed623b8404a7670fdc9d8c5530ae54e1631f864127094ebe1989336a75b1a0c1ce86b4a75711ec28a931909ad4ea61fa85d30ae54e9e35383cca74b173c2a8857308ae4e8e3c887cca627162c2c4805f26254e862ac82250bf14c5e2a993170bcd03fe15c80ff05c94e7e2a987c50fae179a9ccc4f326154e5602c809ea72737ac80a842d202d4e3e74a8756a61f402c80c85e520414bee2a9857525934c3c3e752778116023c30581ed04d544b627a869a9fb30fb424f47578eae21327a5c3811ce319fc89648c986e60b7a463cff11e960bc47ec48c389e24352431c67710b713dc34d4757907e44343ab882110b63a14463485b82a2022c047808d234e232410d8e83012a230a3abc83f221a49dc40e884905f24e648d3885b1ce21d5c10d88629ce302f4045802b011a02541068e70a34f18048d35277907e443428f9277103a086c42d88638122022c04780951d6a110c43152778d4a49da738ce871ce20bc47405277a34e21ba7fdc3f91f171fcc77cc79b09153bae3cd87f29dcf181c3554ee18c3218f2767cef91dd605cc72f484990923a5441f4e998f961d4274ac3750116023c15392769d130ab4166484990922132742c51f2731))) (q (q (ReplayFast.packedGroup 6 0x6946cd4de781824a1494d82a89baf1d0c3774dd5838607fa6ddc06f00e23c2c13982811e1e18cc7924d93828207926c8c21b216d35fe038806d0cb2194c26b4d6d817e008c897837102cd250e3ce875505a124a6036806b02891d0e3e0853083cb009c00c81e50e8624a44a18d2d8a4a100a4a1c07100d6250c70d843720c5250e21884291c3124a63a181e500e201ac7898e1d20de3c9c21690648e87010c295935303ca149429380270032100c3a180231a5a044419d833910e21aec4274743804600646b6811106761d0c49484e1128535b6038806b1ada363c21b8f169adb10c42148d8c9a5b01c40358d911e3e10b478c494f819e09cc3e187770d9e000c03a493b8d9e01d244dc4af10c120d621784351c5d20c6036806b029507960f28042878f0f1c845843b211d0f1e21b8439214d0b6621684330862425a0f2c52b0a99010e6c98e1f008607942168431078e0b642168431078e20c4219806d00d6226ca1886ab029601bc01288350c76401c7e99035007a033403a86cf22be18d4859859f27d1226e31d9096878f3c9c2a3909485b3387c02181e5078e10c421680c1017e01bc036854d05b23f1c8328f65204e414406681970fd609cc8a782e920fe0f041d886af06aa0d4c84c8f9d2082119c2cf80850823071c8b642d99c3e010c0f28431078e153421980c1017e01c4037806d05b241e47e990351ee2417c06681970fd609cc8a782e9210e0f041d885350d5e0d4c86890b3208e42c423393ce85b3364c70f804303ca10c41e3806f00da009416c8f411ebe3d6c7a9943d04e63d3420881851cfa090441d441180da10c40378f530386033405f806106de4f2c7988085032a473c367915f28821f0a16ccd931c3e010c0f2843100de009c00c80250822412c8088fbb05b250f406681971fda00f40e191cf0d9e1b4436a919b0e421c740dd81bf0766226c11c81e30ad6101244dc16f00de40440c2837f1d820d040b98f9306ae40dc13c933e8823364c70f804303ca10c40378025019e104480d8fb1287a065c7ed803d00ea1b5438e81bb037e0ecc1dc902311360dbc1aa81851f1e05cc758489b818202fc03793cb07623e3c17491d0882309cc02181e51c3e1042408ce990af5104621880270032101431885d70b0a21a440884110b3e3f544059008878f10b421883c71063513c6a243c7886210cc21686ab286248f484b41e59b26387c02183c700e201bc0368547106241bc7b5902d1f9a3534066819703ca429c21c908b28621aac44d905704e6453c84086af0c79226e0388025106a400c01e807100de40b403a86cf22be18d4854859927d1216613c916a906b095c3f241e58086387c03888311b260f1c7e680cd03ca422c01f807500da01c47b58fcd032e0334037902d00c2009c36786d50e3a06fc31d905704e60ee484086af0a6a42a4969844d213d07962e58e1f00da01c44188f6b1b26010c7e6806f205a41bc01283ed287a10f4801877f0f8e1d3431d81e520ad20c670f806d00d6052c021843b086e364c70f83c70a8e01c44188fd1211e354441a94310d560b6444d88592109226e03680711ede065c066806f287e40c242cc3c128b20cfa41ac06d00e23dbc066806f20620ba43f5905b05d201c46a8806f2062030419a82a90c6a49c412b90af200a0a049454831808610dc6c98e1f078e151c0138019106220d442c944f277e100c91e85d70bba0b64438833f27e62184344937290b3033c3188547018202fc038806f00da009c7e28f63204a350484887eb05ea09cca2f923d05d241f476883b1007214d41a98075089a40f436790890bca487a41ac07100de01b441a8fc51ec640946a087eb05ea48f41e0907c906b18c431b80c100e20094a2793bf28be48f49dd84230afa0ddc117884b1076216440c85f9012a21b410d8eb2906318c431d807100de01b40128d2d2566403c7ac8fb920ba48f4a1e93bf019a065c14082d91fd21774945914f05d250a4826474389be136c49b43c780e2429421b923b2119010e70f806d00d6052c6c98e1f1c8e151c038806b004e00641e38043085e10d46428e2f28be1014a188d7700d601c464290d31b961d0c05f807100d600943f2836f06fa4f2c40c81731b691d0e2e5858b262221c42ab85d110d1010e1e3854700e201ac021874328b6517c6bb84291ae91d0e038806f00d6009c00c944f080a517c6bb8d6d1afa18c42eb940d1afd010e1e3854700e201bc036806b00c2009c00c80250106010c63c8df11bee367c6df84290c7618c491e84ab032e03246f78de91bf20b64202943d04ee119c2ee8dd722ea090417492172279010e1e3807100d6009c00c8025106a10142b588311b963904064943d0c76378470681c30086090413981e3053e1c843a14831a89e50c486980270032100c041806d00d6018449d8dad1ba612ac0cb80c9106218d4727828108ce167c44d483180d6374c064806d1b5a12aca1880bf004618f470a8831129e381411e888d020614cc0b390d11c89253e0608025045e08c41ab85f51c8920c60358dd3019201b46d684ab017e0dbc1be93cb1b7639140b990d10a6620c249dc019004e1014012943d0c7618c42eb940f0956253c29c893a929f020c03580610822167c6ea8e171bce065c0648273048244ea41ac54700e201aca2d93fb0c7618c491e894f05b2) (ReplayFast.packedGroup 6 0x10b46b9806f1b2651447d64d939b160974219842d1ae6364ca28863b1f95364e6b994511b16097421680431ae603547db92070d9e1bdc68085491f91362e12e8433085a010c6b980611b26362c06680d5004e00642a484f31b2a100c0cb80d51b2e45cc38d81bb02ee3b5431d8eba9b2b065c0668019087e36546cbcd0120a6426a21fd44f087d364e0cb80cd04ba10b40218d7301aa01bc2a484f31b26365c6808d1f087e40a26cbc0cd003236568b9871b037605bc0504d939ae615240cb804301aa09740378f211d5e40a40bb91531a01362e0cb80cd01aa481c13986cf0da61bdc8af87f10826103c96a4d89890a197a6c1c17702e23a426b9c04301e24ef221fd43100324db421f86aa9a0306943a1c4af022d1cce86886dfa616100a1f8c241012d0fbe038944f1aa2097e21c8d4084bb097c02180710e863ef41f88fb907de1b7c12e8019014201c468085271bcd1b7e00c80a287df01c40368f3f01aa01bc7d7803b00c2009c00c8e9d0106031c3998d730dbe025c04c82391b063e9c8e781c30da21b048a383ef01ee3f1424384029b07030400c80251b0535ce0388e9d018e00ec6b9473380e23a74063806d1e7e01bc7d7803b02de3a343998fc3034650fa399c023017e05941a080c100e20f149af8fb3238601bc0388faf038e09e406391af1ae61cca1f8c04300e201b43a18f3f01aa01bc7d7825f017e008c90382730d9e466c37b92a71f860fc40b78d891d3a3a349af81651f660d049a14d898086097c3a1807107e205bc0378faf240e1b5c3a48273019e006404f8239053d0fc6038806d1e7e03540378faf240e1b3c36891470dba033c01d806101ee03d424382c71e423f141f983f101321fac74e8fb3237a3e9c409936a9b0f121c07b4d858a4e1aaa6c1cf2d055135fe06080bf06aa0ec2494c04301e224a23a1c743032e01b4038819b1eda010c03580f128911d0e6bf87429b03152ca2f4d7f84be010c066803b0e3635ce36980749a5b006401282d703e5256e060928505511d0e12f8043019a030405f8071004606ec0df816f02ee0ecc3a18e8d02ca256c1b783551d960ee41548ebc92b702fc0b7802300e2010c12f87431d1a059c28f817712b650c476884390c6e3b724adc07119421aaa3a1c16f0032028212fc07100d6010c0368c851b4e035412f87431c7a372c0cb811722e61c6c2a58d2d0192256a696c54b00d601c40368da7032e32140dd817712b7517c6bb478182ee1e0244dc01904a2027a3f5c087038e1b023c0c0c901311d0e035806d09b244a2377c04102ea03da256c6f50e0d10fe01380191a590bde0bb925884bf01ac038806d1b4e321402180f1004e00646e5819704be4ef42a584f30806517c7178d770092225c4978177019216240dd85590e32113c36e8e3b08aa0262179c0410192494212fc5cb008601ac038806d1b4e372c0378df11c3603c431d86311c1a390c12f82f305ee4ef426c85490d2a10fc71f877f0f0212b43f7880327721674349895a84bf01ac038806d1b4e018400c819701a204548b9871b037605bc0bb80a11aed079631a86b0830b166c13980d125ae1074007801527dd010e0c281e50086097c03581411b09097e021818500d63712021c7eb030a37e40f2804300e201ac0cd825f18fe386c2328e210a961d0c377945f1ae51bbe03580610106032470386ee8e8701ac0388e1b00da368c25784650e85097e0c281e500e201ac12f81411b1d097e0f28df9030a152c12f806b1b26363421586371b29225e303892e84bf010c0f28df9030a1fac12f86ab00d60504637488d80da01ac6388da5085636b4443c54b2479097e036806b110e097c0a08d80910f01ac215888c84bf12bc232819b00d6221c12f889705ae1aa435186a700d6018400c80250d2a05046b18d9703e6020c064842301720cfc86e82e90235097e16b8019004a097c0f94887895e14ac232819b0032226c9b68886913701ac44bc1411b29221e443863b00d605046c5488780d60344139889b110e22360a08d8c910f1a9c05f806b0046221c1be836f06f238640b28d631b06020c9b24887911a35fc273858f110e0fdc44b489b80d6514c1b683711c32361c1208d628fd706140f2806f00d637ac0a08d88830b0794038806f1136061480b81411e150616702803f0872226c0f28043017e01c470a854b1c3a03340cd87eb1e2234d43558dbb1c320b7486d8379279606149308f9502e63b1270cc023003213cc0884dbb819a05bc93047eb80e23864066854b018202fc038806d028232e47728dbb0d56387c722863b1e1e1fac930914f1e2a0ba40b783b106da3902722ccb9250a0f047878e171e2939060388019013e39940368ee51b7603341bf9261229e05cc78a83551de1387e038806d1dca36ec65c80cd018202fc211836f0c763c3c3f5914f05d20ec478a4e1d80e23bfc0a08fbc9c3305047914e1785ea1faa70ace050872226c70a8d9300e218dc7914e159bf201c431b94369c0b226c6fc81e500e2418c0a08f168f8314b43e087009137010c0f28df9085a381470a8141113538560368ee3095e385244dce17085a37e4021806d11363d7270bc4ed03c93856232806f00da0184a1d8ee31e1206942a5863b28be3c347318083129d3816219842d1bf20794038943702823c726fcd45103c937de036806b0336)) (q (ReplayFast.packedGroup 6 0x9460d682509bef0dec995478180821e026f9c605274137b619e912c9bd3033c9b04de786e64ca26f1c2952699374e291935891bb181c46e411580ca04523f4c0c70fd137461b590ee9b8f180c976450f835a143a417c28f105d36fe1bc92769b2b04049d74959867a4e1a39ec1ad2559116614690c4814f1804053845901060224304860710861cf4489c1f51d4d1cf630386091b7d1cde228844f00660fa44ac823488b311640538083010e210c304860703ea36fc75144599086182439e87370d4e1a9434f80890106021c446862d247a1164227878907c6170c3eb834d0aaa17b2057c59f0d7d029e42189130c12181c051804d014a05bc0538001015e02240438d951c0249847da4d958146015402b804d003e0294118828f050a36fc0b780891fd6378c7828ff91b2a3ea26e2c15f0a31244e30480a30042113a44ec15f0a2e19741b3473d8e6e022404180870e791e46042808725cd1cf644e860712aa077c122873d0f22116c1fa89129b870a440624dbf90ca077c41e489d8c122272491c65706c124760ef82449107072410647378c0e24743048083010e220c30081df1246091439b92e29b7b0aec18d4dbb8c1a36de1ce93e29b5f0a1c1094dad805e00740fc46e58dca000400792b49b5707241084da3a52e43626d0c44d24a5367e2ac86030b15367606786be9b2f46741024d9580764aa26c9c2b506da0d8a6c5c3d50831360e92f814c9b0308ec90246bfa56e1afa6bfc1c727a935f629f93209af3016c0884d7387f24d5a6b6cd831d423e0a6b4c5250939359e1fc83f71479143e076850e9acb01ac9064d2d838609fc0ff495b839607da497c4750a2d24a60d6931e913716a486c48978bea113a446c1d121f9221e13f82ed22d120560ce915322c51fae06680748d934a641d846c792ce25dc0ef8968887f182415443f18a4e0df4a2e425d850e083a030c08500d2129c0d086c927d5010e2cf93e6804f35cc013892904ba010c1f8842d0866018421f854b00da1aaca1886371ed110fe036944f19a90186219842d0a92030405f806f00da018405980a90fd606540cc819b1ee63d9c7998f611eaa1b1c1aa83c1076210fc7a747eb815202cc03680c1017e01bc79e8f371e8a3d0c36381a1034e3cd47958f3b06aa0f041d8843f85d24a2a030c433085a00ec2a4806d00de01843f58f3d1e6e3d147a1843f0c7611947398f390106031c409c27322cd1fae21687eb00da00649b694511cf51fae066803b02ee49821f8c06d00d6009c12e8c710fd6103c6c98d951aca01b4035802718e2097449487eb081e15246d58df708ca366c0218041019205dc1f88dad24e601ac013806d00de367c12e859b08ca204c6ce81c304b645b46d082810c6a36ba409cd2d12510fc6035806d00de367c030863b1b4209cc37386dd07e2025c6ce82391a591fae353943111191b1e2c293f8860b14e49dc42f788de122a12dc1c327dd009e6b99451004d09462888166830b010406482f6804f362c6b989290086097412d818510261b1c12880d50a9213cc182892f004e198c44b840e804f00649b68026860b065c037806b1bde382c71a827301a212bc2328776804f009c227844d07821a8c49788150ab235fc289830505f6197a363c0d500de01ac00c8c751b7e37246e182730856374c44385491ba2069423284af0eee4db49b0440f8a961aaa128c0d500d6018420783d504a202dc05a80ad08ca256c36387eb240215246e847eb80d6152470946c780d61524716440f81aa01bc03580611bde3724705840f1c49061612e8d731b16204c12d804301aa01bc0358061030a35a422f83d904a237bc6e48e0b1c4a09cc0cb80d123e1094606a806f00d6018402482511b7e370c6e3827303464a9c17a86c70df24d848a386c10fd6070c6e0889b1b79094602480d500de01ac030819704a238246f492a705ea09fc37c86c7228e1b043f580c9038637ec6b88ddb113746f4946889a84a3065c06a806f00d601840688d671bda0ee413a82509acf03440cb80d500c209cc3638d67095e1524a054d6980de01ac0308dcd1be6383c714840f832e034413983b904a3256c0df418584ba35cc6c5881304b6010c06a80c100de01ac0308025030a37346f98e311c1e065c1ea804901a209cc20787050dba1b043f581c31c02378c1289333045e36dc1a081712695094611c8251258a35e2417c35321e10616494825d1ae6362c12d80430032117c0c2936d10260354037806b0a9213cc4178def1c1638d413984af1b92359e0cb80d10eed20be35386a9078202fc0118019004a24bc40a8d6d06aa35fc28a8165066219641be882d83e6163a40ac0f100d635a40c3882f07e620b20c2c25d1ae6362c12d806b0a9615242798185032e06946e84185902a1aac22f806f00d6225c91e8def1b92382c71a8e37095e061240ac06b0cc624bc64148139ace01ac40984f31b0220541f98c829acf36540428089010601ac6368d751ace35e421593f5247a35f26cac0850106021c06080bf00d6008c0128d931ace35bc1ab822f06fa05926c9c01926d9103e37c840f0dcd256e38d871722e61f0c207c40f022d096e6c58d731252097412d80429033437c20e425b8a9601ac31d8d930c7249c40358d9312b602fc035802306fa096c1b781651ad220626c9cc8d0856320a6c5cd8b04ba) (ReplayFast.packedGroup 6 0x23049a188eea81f173c77c4feb968e3fac5f0516f872e0d848b783cc96d72dac7b18bdc963f448458f540d8a564feaa05c3f717ed4fee2f586b0a06311bc81850c188de11c46204dc5875243041b047378a4e14d439b8dc4a7f34f0c85f53f586e20e5c862815926a53a6674c82caa7e7440c1e853e78bce4f7e9e18500a6e719bc9b945638ac600d284ac3ed21294f6602f8405006607da92cc52b24b14f565f6832716f14f3e29593bf888213f29dec5cd228a4cba6b9c3f91ae63c1417b53af8c3e4ee49d2d2690c794e863b786da9e333c649835373855a0ca43628f8b0ada1fec16585710d254dae156832928294d9e99487b0a6cb19d47c5536388824b7a9b0cf87091d49ee93d874aa6b319d415687f2a6a7440c1e647a388e21e8a9a6c79b05ed4d2e27a94589d333a649ab534383be3faa3d1c7a309fd3fae156855308da19d432487ed0eaa1f2c1658feb1ded4ba6782935688af4ba422b46cd8d9a1f12775ceeb091d486e05c87bd0a59416e15d905b1b793d960ef82ad08e219d490d8f64a67f19d4995c2ad24353e4e2e58f92a6530ab433a87e2a623077c1fa9356a60f154c2f4473f83be5094122873f0f9d4bb61fb82f6a5cf077c97d47a38f4612d296ad3c30bcd49de019848496ef110c93b878908ad2b2e2e7932e913b2ddc565832703be2272964c44308ad4b160ef8f729f632aac5a88f6316053a9e22183f905ee3a9c3cc814f0fba3ec41b352b5a0ae0d9c01792b4a56f4a5c21352b5806612140eb5277a2221f5c93b52ad87f23be2954c2b51bed4a9e338846d1f154a6e08082e4a14f104c85352998c1a14ac7b352958cfe1aca6fbc3391bed4a3623e865ea50b451c3ba527ba22213fa93bc443217e140432192738a56179c3068f669223009c488506f874e41ba862c397218949861f990faa4b318343585109a21242fa928c1cb21bd48ee2ab858c9e77181c79d521f8cae1aca90bc6070b2143c627e90f10a05481e3c78798a3e314ac9dc51dd88de42fa8e1c01f0066100a8decbbf07e62f328ceca5f0ba228fa6e9c53f1ba545d61968b42a2d727b419589f096d319bc3358b68a2930ca45055129942e0c9c51d511f865a0ca45035113865a28ba56dcb2115ee0cac56d5105a1ae170a87ec08d0056415a878c14f0a563ce2161c08d011e0d92160c2c1058600d20c7c08d0116063a862c36506c6023c32b90c49e733ce485850ef872e0f2a86fc285046143161cb910506ca430614886b2a1670aec1d3868320b60c8a07bc0f7229206ea858c3970d6942be19f81449dcf198c77350a587ba113a84bc44318714256235849aa0df19f415d837106c22234837508b85760e9c1b1508585760e9c1b047a38f461ec283cc6090a093a8e7518bf0a0df0cdc6de5065850e18f282fcacd17da3d8c5bc45638d0e158c32f505b911a0d8282bc36706c60a3c118504d865228422bcc1df13c50b3e3a787c9059e41342bc5053a1821a4a828c6070aae175c2c4504d87da03c4250504b85760e8c1b0503589b21272416c607105940c62388abca0470aec1b44ef99df24ec2808c46d20130fdc9d98ef99df21f32803c46f1ff311b46294feb864a172ca114fe983be27627edc3f91d4d3f5610685c89fa70fe41fb8bfc9fa30fe49834fcb865a28d27e4c64b0c9a16fa7ddc6bb153e2f645ed8b4303be1734156832928253ed67328fb3895e39aa7d8c21725bd3e267c484908fa71f4c3bd4fad89ee443a7d4c01f23513e9e32a86b49f2b0d5435a4f9389b251627c7c2ad243639ca7c1c2ad0ce61b127b9c2ad059513be277867b0d2d3dc6344812909a13d9e33b86b09ecb0ab419382ca9ec70ab419381df0595227696485788e6f1cdc44e4f618f1e115a7afc32528453d7622d93a327613d6e02b809e9eb30ca49648d729eab0ab419482ca913b148c1b8889c9ea70fa49ec4f4f832e1dda34cc6990bb6307a416c033004220b27a6c09508b520b61f583dd10593d16201858e9e87015c0504f418f9a1f3c3aa879b1e820b3a71ac32d1c693d06323848e9e7b0cb451c4f3b8aae175c2c54f398cae374279bc3a71e6b1a0c35a4f3387f243e2796c2bb0ac13cae1f1844e9247248c35a48f986ea23e2793c6310d613c96340865e9e47174453b4f218d0a172278cc7db0f924ec278ad117069d3c4e59b86bb16013c4601884529dab030c76a4f0f8fba4b7a786c02103f13c2e7c3848a9e1311f401a4f058f361f32772c2911da93b8e9e185029dbb0fac1ee85889dab08dc01984529d97196432984cc9d8b0c7475ec1a901ca059a75dc7fd0e9a1e5416686470919250e4a1848c9d6311fc32f4ea788de4b6c889848a9d470cb45404ea18c961aaa6c1cd8302953a76973911f23413a461578eea9cfb1f8c3ed85ec9cf70fdc87d4e73864e3a22727c1ef0b1d391e3f187da9c8b43340a34e4180ca45d271bc763069d38d61948b4c9c5b0a4431e4e2983a20a3411b4e218cee1ad270fc0df0221387606692609c3309c49e74e158192477240ac0cd1029018623280609c271a7c93d4e0f87ea4e92704c06726c5381e06681ba9acb09fc94a46e384e21b8a377c08b1ac90f1e06b86ee85b30b641e34e0583424f7a700c46726cd37e62769396843b09ec10e480981a22022403c45f100d200613e88008ff301a43fc47f780721fda6e2c5231b89)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec1208eb69d533aa411e8fe49ff302f41544aa7889e156c989415d82ba2a9a48cc91922093fae416844e9fa70a1414585f89f770a141174fb184360d227d2c05f0b113b8630385d71dc13e1e06182a89eeb072c11a4f71856a0b827b1c1ab225d3d7e10d8e9c98a700bc968462b98a618ac62e4f5987ba00d27a7c4530ab60f742c74f1b803e00cc7a24f1381aa045a785c2a704d93c261538265079a3b4e14782369d63179410f4ea787d21132751c06d035e03a4784812e9d3319642c74e3589e6128a61fcc3f067d374e11d8a9c9ae703340ca8f1a988b0c6c61fc13b064530b60948ac125fe30ae149820e979b10ac71e4b778a462dda5bcc47f01dd2dde241815d089e146a5b7d0c11ff2311a5b5c15b0a2d2d96515832d13e52d8606a8f4e969b181c11a8b1f1b8d2cde7518b3696032c045184b35a22627da596caf104362cda591c6891d612c7e2fe861d045d215615b82b900690af615e8854963706c40a54855857e00d2013c02710a92c4e14a820e9623411c84383451f49253e033894e96030cb44fc4ad581fe0b9415b803488fb04a47b884d508fa4362562c125028d2b06344912a8dcb01a437240e38a4e48ca070c0e101c6197a55fc6050d552af62918514954f120c28b4a9792c62a5a551c60506fa361254bd12914052a4e8cd871692c7447c8b54393872649aa4aec481089d25468ba868b06522b6a4a6c94d09c21374557494d957a137c55649399272138426e8c129273302426f8c3e926f2eec26f8bd492331a142e0481190220b2a2b6c56d120313cc48049118aa64ea2480c52706e2040c25188eda6ee0642474c67712211cde2a985e68c57110c618456d8c5615b233dc7fd0d2518ae29383710c56194432b89190d5518ae8868371072e0d841e682a527ea0094118456d8c561cdc32e82b5057623a435d8bdd0cf615b2474c73705760ad4155862b0aa623a435d890111da24e4237893715262d040ef8d7292732a8c5a38bcd03be3d62476cafb15aa2bd4237866f1ff523a62a9873705760ad432e862b0d7623b457b867b1f7623a41d58e708adb2c045f58aa7169a077c71a82ad08de19bc16587530ada4d3249bc55326e524ce15692e68e6f1cdc31548e995ee2f5c54f88e903be24cc5ea866d08e24dac5a1868311fa031239bc6bb145e28e41b88737129a28ca499c5390d024fea460c46f08da2f82315c52706e218ac328865712a21aac48c88c0913b0fe444e4919872e0f3431786b29183149c32883710d560aec15a86570556197433d893712722464460862d236924665698c3b18ce2e045f883f9123123062a988c108de25745648abb12662a624aec46f0aa6077c48683f916c62f4c4778c3092732c5c59b8ae5165e0fe42a9846f1f1619d43398b29060a2cd249bc93712722c844ae853925060eac9fd48c198a611b4460495d98822b0c6268b6d17be311c2388b7892a30dc429384f70cae1944488493387f24d92492c539265924667b18f8705ed240632e867b8a6a2572315c37121fa18ac33d890112c646d40ac85ea92032464315867b1201247e1cb92829203374c1b890fd0a7246d40ac8681123e11bc7538900923f25442f549198c56298c33dc52709d60dc4330867b122348f434b490da5d20bda448ced31ffd21f627b931a8c5705641b890fd0c560e5c1e68361050a08c4012916e8c5718ac33b887d11222a0433b83711d4e295a448c67714c521f633b887c82b30dc41d5815906c518ae1b8862b10fa4304448890d122242cc84283a727c60a44118905b003e04cc05192ba922324445698bf118762e041fc8f0b1ec524462a98ea717a62aec61888ef16c524361b890fd18822b0c49b8c4d17be154c47e88ef16da42cc09280c4912318ac43e90c10e6e0dc487e8a631122199c95a814f02b224341b88ea707f2258c24593fb12221e4a486c92527f614ac27f87b10f2e0bdc44ec3f717fd224658b8ea71e2521f639b8a748c571cdc1b890fd0cc241bc95a814f02b223f4448862b10fa2274323846f08e240c46158c3f18022d940ef83f5064e3a6244ec62b058e0dc439b8661256a05640a7906f21fa22744868fd309161e4c88884ff0a564cb2486c3711d4e240429584ff0f621d3c3cb890c913b22745608b6b12661d2c9fd8911a2223dd244ec9110f621d3c44e8abd1ec62d92488d0bf09fe2464a06489d8aa61f249948a9716c24c445a9487d957e227443e80c4913b2f245ee8b4317aa42fc2a993668c572274315846f08e2448458c462b86e2149c91987370cc24ad40ac814f21fa2b1448f8fd309161e4c88884ff0a561ac49fd862b1ebe244248fc3710e6e198495a8159029e41bc87e8ea7120214ac27f87b10e9e1e5c890890da5da3ec2480d3b927f6247c480890d281d2b1658f912116222c141fa8b76957f11bc2388bd4913b227455f912116012afe1b8894d9d4e28b244ed12115ed22461b888fd0e6e198495a815920de43f45898b1b157e417c44886430c8e11b444e8b6f158a0c9c0ef8e989123122c3cc87cb018a253444881df26ad2afe6228abf16ce30b460181df064e0ab41fa8e9896372fac5eb8aa303be3faa589c73722422c4c5968b23163611b4956933f8b964cae27b9458a0bf0fe4a054b798aa623ba47ec3a90c461aca477c67526563d8a460cb79267e417a43ec87d11fa) (ReplayFast.packedGroup 6 0x4dd467f51efa3de515a8a2c6a1272d2f7e8a285728f031b743c049518cc2199433389510252538c6204adb8cc2199ca6e495192a22b6c5b6832717bd539e350853b0a99539635d8936a9c7199449b866729c60cb42708b18a9c719943338937065a2c1aa70c6a103661532a6ecb290cc2199462080f3138d477e331866523bd0be632886a31e360be20c7c661031e536c53684e11481063e26c94dd29c613840c794dd0cce18864f980f312dd063e078864b0c9e5384269806d0d421a8c0c785cb0cc629142e68621148d538635086a30a9a064426494e0a9c7198c3308a7b29c629fc2e78a4aa9c7198426c94dd0cce280c079897b10e221d42e580f10c431a8435186610cce0644901814d028e04a4093833f0d3e440c06286210c7953869018146a9bf1a842a654dd8cc619843328a5d14c6174c51f54db8cca2962861c4ab0952353a771d3e70886430c3218ee2a7cf110c9f354d9855e086c1a754d78c0a157c2fc54c58bba181ca62863ca9ab037c128529d8cca0df494e53e18b924f84186865ea9a712ec90853e185264f821f4c3e90a1a114aa68c60b0b154ba630392e886c706b41b154cf88f63a9aa66c43d0efe0bdaa65c06300ca01a46d34d9b833a06546cd54c983924b2a798cf31239d531e1ce83ce8d1311cc344812909a553167b392690f5903de06a819701ed530e28f852702cd530602680a2a973015c05146cd88de154c1fc857308861b32883d0f908da441a9cdc47127353de6302822906ca0d8432d80eb04a217f27acc55f1eb13a1ea5c8e8702ea3de2a5fc529094152f630c92bca9771a8c350818aa97305dc7434e8182ee05c474054b78cce197aa5ac293041902be23380aea9670a4411b54b1a2ea1ad27bec3f50ae53dee27886969e53166c2cf8f2899273dec671817719253dee0ba817119293a2e745817502e23a6a745ce8b02ee3df2778cef11cc90e66036854d036204dc7bd839924fe440a1ccc1b100da0f3c1cc927f0189235646a80f3114d25364a688a0a753435c781c02121993bd67348ef502e63c0a778ceff02e63bc274bce631cb2399423381c307aa10a49d44e879d2e05c47434f7b9ef652be00e90cca95b29ec50181df13d53dee2a681b11ef5255e4ab88a103be22faa55c37305b60f42a54c03d00ed06f60de87478e3a1d1aa53c039012d529606c8116a94714d486854a186ee0632a4fc1d10b56083aa4ec3e10809526e0eb90fe9e63472c14e4f2f9b323cc42188f2ea93312ac2715497807201daa4ad27122ea0f32a49c66f0cda2d52a48ce7f0a4a13cc0a6854d028e127419a81b1291f03a4097434b85620d2aa46c087010a3a0aa37c58128dd1cbe72e8e570e5e396a8c5ce611ca2394c72c918b1cb5522e0198031058a475aa44c2710541521e6db8756a90b0df430280e2a9070744146820ca9030f8c213547fa5ae105ca3ec00f002a45b2a20c603288151ee2348616831318240c454798a3e14d428b5477852a084aa3ad47516820cb456c547586560ca457a547381e63a22a38c1290295459602f916503f551be02f81faa8db0db4172546b81e235a2616c33128d52b0619882b3158230b2a35c37328d30e741e553c78cb24f1c28d54678cba195c26850478cce411aa32c52d02aa1c143dd439b87360f3a197c373065e4a2288bc05f1d6d30b61988c2c89ff445c27f546389f63e32839c59f0b3241ca6cec2731b39005e1eb804b002d01e60318078a8c3023c0458263107d517e01d80d702e203340aa90fd00ed517623293eaa4cf01ac933545b811e0a34062545788be0f6420a545381ae06540aa5281886e115494041d9846608bc0ec85f69c0f066c703545181ca0942379c03b0de5513e0ce8116a4570694915544981425116010844ca88315642fc543d8c3618f2a1dc61b0bf124be290892e8eff1e543bf5437819e01daa1ac55f25d550ce23381c3275124f6294893ca8630abc362542b8c36371aa14c609054e18f2975c60525d550962dd8b12a82b07e40fb941186f20acc19882e09eb318047ac4ee58bea3b92377c1b30ddd503e28f8d7c82bb148c0ae50b38c1642ca7b8c36d1ee14f1629293c4a81b19f419b885aa30f0a0c8c3540b80ce50ca8acc27322b14fd60329444a7830bb469653a98b3e462402153a5832e3c4a9b3c7290daa01d40028200a6cb0214a15534d8c32113a9a1c6770d620a5c71046298cfe18a4359531b8a7a4bfa988d17525054bfe31a86b6a5db14f406252e9a772187c73885d727494b869d78e70a5a303cc8d152b586f21aaa946c05d0805371635982911b8a0d940758166a4d713cc6b4517587424b828b7c4f30a9943be1b590eea257016402e81869c6717e422c85c8979b0b647198bcd1c912d1e8958b4715f545ae090831e968f0ca45a3512b865a0cac56f51298caa195c07751218ab60ff42c4511f8436491a889c5910b16156c201495192a22b6a882c65b0ca60c7287ec7050da142ce2ae81e70b15421e15f912e9d831574760506f8d124a3282dc10309e615340c3850f09392b060e48ac0a08f0acc2b04937926e13742708bbca06f4f042f4503186e236127fdc755100a1a4a579caf507e62bca7f6c5330a993f961fe847709413d6630c85f89e37023404783669d83181c78d4eb781223d621b1c1b306c53aa675490371d8208fc7f64ea99d52)) (q (ReplayFast.packedGroup 6 0x548c21c86351ac210b46a882a72a420fbc21b8d5b00e6192c32882a32a4e1fa418e809b0116092c12c92691a5234546838d5d010e09f4a94c4691015549e260812521ae00b43fa409baa4610e465280c7054e199ca9082e9085a35441f7803f00e6198c32586510d460a8c30487e9063a549c135951f2a32435c04d87f4aa4f47940d591d119e5548e326864b0ca21a8c15386092a463234a90863522fe480ca7f85bf04d635449c184291ab6050ca92c139063d548e3308667054e10aca91833f152e34d4a7f8c7eaa4710d4215864d0c96194435186092a4632146a68635028645fc90181390b7e0c7c9c1826aaa470ba41c882a30c1201c4a7f86350fea548c092809b25c21092a91cc8f0cc61934125825918f617e463b85711e56321c2f28a78aa431984333833f152e34f2a8fc0330042384aa8ec6630cca100299fc64b19b6335492481e4993f437436a951d193e096499f8d0f007a01d40668cfeaa3b437436a9245818e491264fc0bb00e2182464f9517a5c2433a04dc193094a53fc3f4811b0136329421c8c6c8fd331c421c8cde81370114a7f86630cc2199415382390df21b7404d83f307ea312435d8bd88137026c3f480c918e953fe326864b0d460a8c304823922fe480c866804f04d6006c010805329fe327c65b86350fea436486b81270b823354a4182e9258e33faa7fc2390546433402786090d46480c8bf826b00360084a7f8435219a008400d804f2406193432586350fea436486b81270b82520c1749517194632f466d92c71a05545e86695158042543627690d6a9ff480c326864b194a330431a87f521b2435c09385c119be520c17492c71a0d4cfe02c91de8c2709f4309416182c2364a989c77727ea47ee00984149fd3438c0d583609fbb06b428481689fa703ac0b24ef393e23fa451a4ddb8c023f4c30e863c91c3054488c486ba6261002283c50721a120fea2c861b0a923d9a1c8c5cb267e0e4441f886b10df1aec34888fa90d70e4430385cb1d2a21bc3ab8c2d1d2a0e4441f801b005607cc79d886a90df006c0158dd91bb6543a41fd33f0ba2215a348c5570c3e19fca8685be8723238441f9517267e219c470801b011e00ac77982c703be07eca7f88531eb221bca8a91fb0722213410d86911fb947ee8fd83970ead545619a8849072e47ea9b5c553218b19bc9b54ef3aa2e214c779884491c3545c4704f8186d64312779c01b00563a547794e839d0621fa77ac33125ed3ba623684dd09192076045808d030e207441f8ee91f013a0e74188289de754540fb832e9d0723fc47a88e7117a2332470ce9510a522f610d80910116023c04680951d6a3a0c221815111c1207e45c881f116222f42218ef29adb35b477a4f8190de53dc4334f018d76469c47f4ef38122022c0468f011de63e040bb8e8eaa37239c22188f49de70244045808d1e023bcaa8cc01b005607e2a8bc6bb267d54566ec938ea5ab110c96a84fcaa2709ec8c25511811600a400d808d031a0442a87c36b1e355436016861f236a435aa85c20d0b81542632b865b0b7d117604a845ca67f4cfc43a55058116023c134808b0036023c015860b03f2098aa34c3751de30cd4a344ddb83e6196c2c54d719d1a3bc26b7c08b011e182ca824d6b8116023c6b78ddb1ad608ec6b84ddb847a08fc6ed55078a925162a82c36f04d1540e05e80bb0eae0ec2a80ce570ae2398a984c08f011a0e9c81151fba71e0d96047808d06c937ee047808d23f50d961b583649bb3023c046836d261135be6b78dd9048237eaa7fc86b10ce173c42b42c5806600c416254fd88e2110c99487db0bcd53ee29494f986ee3b9aa7bc08f0122494a727c60b07fe393aa7ac22906de53ce050826aa9e3480c0a254eb89da0522365c24b0d9552ee1938b5ea29303540d281169e430724a124ccf8c961aca56dc6610cca298c33291490cca199c4fb47aba3960a821ccc63b199d0be631d8d0a8407070c101418f831e136407886a10cc619941cc814d028e1eac2448adb0a9a52ec17c94eb09923c84a77c4011a9153ae33086671652138458354bb8cc2199c094833516521aec57c4adb89b203c41cc8147029a53bc56d94bb2672039417c86610cce0cfc03686a10a9a53ac29983931ec52b6ea6d87ab01e62b6c27089b4a9df03c426c8399029a051c19a81290cc229b435d8a30a9d71a8c3308667067e0f3409382f900da440aa74c6450595536e3508df88f571eaca6d4f21836201b4331864d0c961a8c33086670bbe031431d86310b920c1c14983cd067d1eae26c80f10732051c350854d036201b40a686630c9a1a8c33086670252132419f82f90f56177c31d8631079a3c84a6ec29301891eae1cc818f1a0e32346a8803b019a10c403b87ab09c525460668076873303c4a6e94e909b20c940a486a107322542a74c18f091244c467f94e91a9153760c794dd091253ac8988d48a9d7537424494eb29d3122407886a10cc61a8c34f8667240645fc0c891310c76343ca748c9ea9db05dc36354eba26233faa74c17704da1b1aa71c7730f495376a6e94e322fe33d2a71d17f240643346868c97006e04dc064817701ee3322a6ed131031e011ca6e920329c618ec69e8ca5026e03240bb80f719bd538e0ee80f10d42198c35186650d3e199c901819104da1b1c0bb9375193d537689886630cca) (ReplayFast.packedGroup 6 0xc0c18082e90032092c203803d01f208e404d94a90d9e1b4437b915f0e420d0c94582030166164c0e191e903c63334694859b023615c469384a5244234921a1c6650cce332c08a9163195e339c0be8cea843b2d9433382a70cc20cfc06d830105d200641258407007a33e467b91e922be1b3c3f440db8cce0a9c3308b65067e0ba4203803d102a04ec0a080db19fa32ac66381a301aa45e486e86d50fd1036e5b2881502760a6c06d8399158a2d943338661054e205409d80db19a609ec0cc80cd080e071404386510c960cfc191806f003200f411c809b19be52a436786d100f2466c390821d03c60be46628571035a335466e880108c2336206dc0cd080e2b140e286510c96199c153866116ca0cfc40a813b064601bc0a082e9064a00f411c8197194a32d464e827b195218ec04d8cc129521b3c368919b0dee1c848d79179023607840f182f90686036c8d1856f035a1d2c65f84b10d89329606684070cce0a9c3308b65067e0ba401e94ef02292b1633382a70cc22d9419f88150276050417480190496101c01e8ccd196233e4a7f8114902b199c153866116ca0cfc17480190496101c03980f90cca2b14652814719d605bc0be8ca719d2333440a8cf8994f006403986670cc20a9c5b2840704960cfc5628ca5028e199407c8ceb02fa0ba411c81c5194e33f46638c9519c5329e00c80730cce19841538b65080e092c19f8ac5194a051c33280f919d605f40b782e9194e334c40a8cec992b32548b14ca7833200640398667028e199407c8ceb02de101c01e8e1c994b0ba40998307195632c465a8caf019a09ec9454ac58cce0a9c3308b65067e01cc0788147158a01b417c4ca1810e544a64ec1c505d2458c37c86ff2322450c10e8cb5060247a46574c958df2464410e4b65880e32541538b64992b198c332863b1a7a10049c08d328fd3355c03d40199aae1824351840703ba09ac04780f90c96199433382a3054e08e465d8c95022200643f4926903c9325601e86a10d4605bc0c687f7192a18ec31a80cd00ee1b5438e8ca1193a06640dd4ca1994e3294047864d0c9606ac1ae87f50d9216fc65091f70b2e21a265dcd570c121a8c20381dd04d6018c07c823919e6324431a80c70fee525c66186cf195605bc041817319524d7c65a819905061f0c96984691976094465f4cf39aae1a8c350819107dd33c602f840899d7015408843ef8cca199c1f7480180b2198c332880099cb0174088480187ba1022203c63b0c6a19343258609080e170403782f901764b82203c63b013618d4151840726f2083c68a8d17006643646888597148d101ea8e863b013618d415182a7080e46ac123951f21b233846a495211ac234846948d5105d20f5423388010b3e4622670cd1d148d1af635d8a36880f345468b8d090b32291a17cc6630d46199c30487df23ca047e045951904d503e633186610cce0a9c14d801d1b5a348c08f80dd01be1af419f80f905d2101c6648ce519ea458c06690dd0daa0be404d94970142325a203c031003a198c33284071a4600f433382a70cc21af419f82e9023e037c06e86631b5a33846788cea99c3033431d8ce099e3199c15386610d7a0cfc174811f01be03746918cf10cc64e046794cf18cce0a9c33086bd067e0ba408f814101be03746918cf11aae336c8e494a899e710dca5486cf0dee18ec66f916319e533ae67791d119a91af615386bd16cb18ec04d866716ca430a670c66319ea341c9c08cfe8d7b4cfc08f80dd19a2037c67586670cc636b46868d23005e1a8432782a319c206cc69d851719f603346988d331aca1af436781c30dee34648b182e9235134c6018801d28951af6691811f01ba199c3318dad1a1a037c6758cfb019a33440ce8085007a018c06980311aca1b3c36a86f70d7a34c4680811707ae05cc69a84a51a6e326c21390e904963d626b2cd57295134c60ce91da99c333443258651063a34c41068d190386359208fcd2300e6199c3318dad01a61984153933f0326047c0a2833f05d233846568cc919ea00ec8bc94ff819a53be86e863b0daa026c03b4ce1854600bc99f86510c9e047c07781ab0c96199c15386611a4601cc0a2833f0646083c2c982e9035a034c01e863b0c6a026c67086cf00f533860c986f70f0645e46708cd3230e33726b9c1711ae54cfe01180290fbd430e3308a4a9aaf18ec04d4d538cc2199c19f8a971a71348e00e90cd1aad335e25584a719b932e666b8d4d1972430c0c74d1d9a3a16642cd8d529a3b348c2cb8d1c9aaf0a9c31d809b0c76323433386631b5a31dc00e80310cc219942038c830ae2327e5e086bb184518863308667067e2a5c63f43ef8c4228fa04dc2a701360fbc64f864d0c96194435186090c6a16fca8e8d491a8210bc2198d451906050c9018139063e333e9c1937904d5327e3308667067e2a5ca908d351a6610cc8988c7e87df026c326864b0cc2199c15182a70c6a0fbc19f8a971a66477c867801f2a150fbe1f7839129fe01c404d8609193e545c6414c9f85d21fa41f7843b05460e443fa809b250e06ac99f8c9f2a3a458c67747e98c6a333a1f7c09b0cc61994a77409b8c9a0a9c30482392a4601cc0318437085a10e46ad8d512a4218d4174809b027605043f48cc11a0e035408a92c721ba329412582590bf234a468a8f2b010e071400b8d568137))) (q (q (ReplayFast.packedGroup 6 0x32d631d8e6c996316c486c4caf80d60312655c2e90626458c7284ca782de0592636c19904ea1f0a1c4c3b70332021c13d80b922ae1da40b792130712394c1a08164882f021c13d918e862b048465381211ac602b405b8129062a39942328416862b0ba464892cf084a435c73185930d0e4a5c01f83111b2e3962090c139025232440908e61061e0c546548e6508ce31b414b8e6e994f05341818e61024304a4092806d05d239a464881211ac60534183830b05fe39646538e6519534a5c86b4ca7815a02dc218845f08ce399c7378091018a0a4472d81c703fe452c03e41219caa04a4090812500da0ba405a81371cbe0edc9d48e6508be11942338e671cd639bc04880c5052a0a441458e591cb639740e39159227e05bc1288e52994b475c9a04c9d80de32448e780751cae00dc0e4803f006a475c7314c9986e24aea64ac26f04e209cc13b8e5b1cb2527c7374c93877a06fa647c23b1cb5322e0978e509913396c72b8e5d04c608ec4f24c87a4ca3eca636c46518da39aa640ce61076a0e3263fd3eb0b8931ee14885f5089e1144019850b046e41e41184c79a7e243323e9c5971cc65404215933b0fa6175263acfa9219931ce714835d18e3458c7294411810e1042637c19b082f15247354205840a45a48af8001127500562cf8467231a465c20b801500851846068819b0c2131b622f8e670122499a562c0d11ca9183e2cc88590e5a1db430785e10bca399c56290e88c1f1664139860e8c2316641398c6d010e02140068e5b1ca648bc100835d051e08e439682330eda17843084c6d84e6019c8b686ed04b644ec0e081c70f7e395c11c8e5b0c2220bc99990ff0bc20d6482b4b6b834e067c73585111ca52b165628b659ca6065472a4ac58a2220567358801833639523f4c07d1ac51b068a78e508c431d043c186148b8b44c47314571886215be2a48e68899704dc09d8d63086239a2263c0cd1ca912fe0e384bf0987010c73244bf838e0a0410084b18b260d0a1f7c59f07aa119c20e41e1838a08ec0f091af25e643920ded205077206640de42f99d0e3b3a164c4bf0972197a125c4c3098e074a10ec36f1fd1078e0f1823f047639e20f1ce75047a3d2208ac4cb0cbd03e62918b6a81b711c496a409b97ae2f249cd8bd480c30d1411140198032018463a80610cc2199c153809b067e2a5c67d409ba4ea01ac030864b0ca2026c0a181371956340c663856f031e12a41918d0503660be204dc06119f6026c0f1857101370ba493a806101f2192c32886090272331c18f831d022a480c67a8cab0d421a8c135819126be338c6499163245a0b22030c019054e0184174862124ea0a9c03082e90cce198454b833f0d421a8c65980db032218ec04d83ee81b70a9c03082e90032036a08ac0510961018610e80610032193432582a3054e18ec31a8115049616fc109813906260c1c6468c8f190a320463f8597076e28da125c4c12752549c3104115843a018408a824b2a2a12c2125c63b01360064a8a8663219a477c6468c7726fe320a08ac63b013618d410e806100de0064326864b0ca21a8c32782a30c1216fc9bc8ccf2706083c109808b003e070408a831d24d2135c8668c8d191e31c46428c8b0b2e12bc6084115828605046388c85299631dc63d8c6f008e021c06a81150df21b041ea83d919062004643421d843a092c0f18571a4ea0522125c1e302950876030801901f2198c35186610cce0a9c304833f060e0c0410e8c71028e3204a648c77049639c4667424b8cca199c11c824b19d631ec0be81c5192a31ca10ec0610c9a192c35182a30c1204f410e863b0c6a33041c89203199e16fc3fa94e72751087609e86670cc20a9c030833f060e08e42b79203043915be326864b0d4618240c784a50c7618d49d485bf2406333a258c6630cce07240fc4399a84a16ec101c033084d018600c823900c231e4101813d026e32bc66592c724063262101c2a7003231e4101864b0ca219843338d19152e078c18f42038c961944330866702863464a928a9680c30064153806100da080c310812505f1080e030813903c701b4350854d03620be2030c2a70472078c1cc80610406050c2b792c7027e12c22b7c64b0ca21984333831f152e3342258c64b0ca219843338143063e2a5c65942038c961944330866702860c7c54b8c9a80c30e640f182a7047201841014407832e12ac08d42038c9619446a9821d027a0c7a030c63b01360e6489886350c96080c03581e30ca20a8c15382f9017649d4203832324ce06ac65c8cd700c2063c0648c9080c3335c0c78cc3196e32fc654828100c1101e325864d0b8a3384a9043998406078c00c864b0ca20a9c11c862118e23214636831f032e4b1c6378141191212ac08d87010efa18ec31a809b1c02323a101c1e300321a8432586510d461984332866705460a9c11c8203067e0c8c1cc8c7118da4b1c6379511028253843fa43998c96193431d86350b820d0e866802121b108766518cdb258e32f2101c0190c9619443308667054e08e418f8a970c42326c66892c724ea32ca0f1c0190c961944153820303c61944125808b0032192c330866705460a9c19f83230fea06ac9018c7118f60c8463942038c7618d404d80192406192c32685c519c232320f1c31f01b7480c31040198c7608740668b650cce0a9c330833f01b6) (ReplayFast.packedGroup 6 0x39840c980c300ea1b5c369874902560834a4181c91cb6395c6c084171cba11a40dac6351cdd04ae092800080f7000406180bf0176324401e803f1cae398c0e4820f041a1a1c188812b19490006728807b1cde06d400082131ca906d60da8c7105d2395403d8e6f1ca2064c37d82c91cba034413b81d11cbe16341de811b05421d2437f41d19cde09dc72a82e903260c0473083b910121cec3a041b598e201ec7378e510a1a030c37d85b1041d000672881930186358c72a80cd000239a41cc811b21ba1b5403e8075087610c401e8e6d1cca4f9472b407b80f6007c8668e551ca2051c000cd63019a0004737807b0392074472b8e5b007a01d436786d70dee1d241258e61036a3604441424b832606ac3bd9345022d00066b180cd03261ba4109839b0002000c01e91851cae09dc13e824b1cba323c72d439b842603340c9839b00ea002c9bd439b80c6064c066821323a2459c7298283035639821cccd63094a030c73484a9095639ac73281ad07360e647298e551cda39bc06693e50426474401e8e568b1b397c25293a91cca12bc73581b31cc2163465c4c71818631e2591c7010efa106a2e2c1ad0d691436732846705d239542e28e610a1a03442dc407b8186083c2d594251cca01ec591439b836206cc72881b51ca901ee73680c3041a0ba40928e5100f612bc73581b3035a39847298e5522c606d437f82c90e92202472e407b818608340928e511cda0ba410785930326046c38090dd0efa1b541cd8d63086601ec00384188737030c10681251cda0b240a18e551cba0e6c72f83bd226228ac2158e629647030c10785ab1cda5094732820d05d2164c0c98e69085e049472884ab02361c0486e877d0daa10646c580071cc601ec8988d62910739b43198e5c90ef149425046e988ce11a42318e651cd6534c733421385d2030c10694830392396c72b808704fa084c63a86fb1ac5084e17494831cb609f404380c3041a072472b801f042643346b181b5101639b423385b11cc916e631d8e5c8a1b064c141846707d212bc73581ad1ca64d14042918487d34fd47208087001f003c72d841d0b264e0a125c1b51cda358c06680c30392220c9f2936f1cca164c2d58e6f08ce4ae4731805f0b0a50520dac50d036a39bc6b180cd1cc2064c06180631922092c17491371cae00f4a3b820d290601d42c985b90b76070472d86cf0da6074c732827b082e466c43b84651cce39ac1f481ad0bc20184729424b836a39bc6b180cd0326092c72b803d23a201d472986cf035a1bdc735811b094a12bc1cc8e64849706d47378d63019a39847908e650866092c03e8e6b0d9e06b437b8c708a1b06d47378d631cc2064c0618e5d04ea1ba4174850c8dd3358c73083b904ea03344418e57007a3cc411c823b1cb6074485e90b5046239942c985f510ee399a372d1cf1cad06d66b180cd036a394c0d6860d0d6d143606683b9239a0e32125c0cd032610cc25784650dca0a0c13a8e6f03ab18d472e41b599ae064c6b18085036a39942cb846723a906d6089814f036a021466b860d1ac63244374803303aa07240e8824b1cae109c2de880b03a6118c2868e668dd3036466b80c31ac61ba42318e6719a60f8c0c980c3017e0e446b18c9111060ba49be8e6300be433c75b82bd0b6a2c8c86b46e981b202140c980c30dd1335e0618d63015609f414182771cb6398472e81d1035e06ac7288e53191e334e72b803d23a23346174820c991f44dc1d2935c990f018c1408599127745b430ac7c3000a24ea307c071072203149a382930512396c72c8e5d010e071c30a80cf0c1e4fba63ac1b31caa54a4735450d8a1a4d541f4488da19a358a3bdc02b004a1dec2dd8c871cc91dee2528033084e1dec7324819835e04ba21fd1e31cb90c360cb8e5485930a1c10790cd050e39b41c8806f00a2014c91d82c9066a10fc97042c980a6398c02895010042164c7288e5519160ba46488149148a10ac73285bb21ae16d473784a509760b2408d8e6b061a1bfc73087bf230d1f4e1eb84488e4f398c1ea87d28b8b0a4c72a819724fe44c486692671cc6007c73583d5041e12bc2c9881902350bbe17781c304fe07fc394919721ba463c00591788b1b0bbc72a83b7032e163472c81c304fe1c9c0ff458d8b8a0bbc72a83b7070207740cb8113064a0fb463a92f7220a163431d8e5d079e09d4668858f0c16180c4ec888d191d334672e89f110a207740348ef3146a077c13191712706119c2d58e6e8b1b0fb40ee8e6d0b1a10ac9bf4c75864a31d41e78a06999f493c08d4ccd8872332e86c83db1cc518561c88599241a39ba103c593051a396c1438e5d052a39bc032826f26e21efc30a400d8346019417a800d231e464c8cb8011040d0036005800d247d331e04381c727dd331613782870512396473081c705ea330e103915127b5107e737846708d2118c7328e6b1cce107c661855f0a664d52661c53f21d132fe131823b13b5322e0cb81991ca20c4c730477b895e1abc73545318f7214c2390c4a5095e322a258c4a505021dec73281e1096232ea0f0c06b0e4a1ca48c8872121ba046c08b82f105ea000c06c93451cc202348bf81ab268e395c0628e5b0512078472e4cbba7d232e68bf8e568ef71294140859f08ce1dec1f7841d1cc60f4c0298e7f08051dee3bc877b21ba450c08b80110401)) (q (ReplayFast.packedGroup 6 0x18c23380b90ed2048c72f83b50715048e0728e530a1a02141cc802f060e08442c984cb0d850056562850d01ca394c0428031002a39ac23481231ac612fc732925b158a12e225fcac50b3e12e612d8cb88247143403380e51ca602141cc86ed2286048c73286150085048e018812321ad0056018801508ce490c732401580ce2b14286838d01ca394c04280e901ce0e6401886ed228612e4730850d00ce039472980850732463c01892431cca167c00a88870996397a25cc28f1cb6071c25f80431ac612e4732450d81ca2d9225cc0011922183c2648e6d0b4a109a160c4c71ac5067e0cf839901a600c40e38345082221640ab845f0e4a13e4733919108a617841114115884e0b0408a44b18992109a254c5f30d5a197a217c5b50b7a197a1dbc60125790e6e8688e62873309bc1c6c02300520bc600080c485df1ac4164c6530bed0b062f9844e840746d41014279850212bc2cf8cc28497119c2318e651cce02443fa41e1a6de1b92001c19701a6000c9a28ca72371070e73081991ca901fe000828b195e006c03f41b585160312095c5e50c2d049e13e8eb0817f15bc0308e651caa01ac00080bf1cda0e4421780c5024e3974068812b0d5e0a541488e611cb2396c0cc83b90b361c7c42c412b9cda3994737913122fe1c9a093c06b000239b41c880c51cca478c1458e591e52170c52340bf80c23994035800122fe395c05f8e5d226249fc73180c523c60f54214828b1cb250cc73740bfa2620a6c8bf8e5700c2399472a806b0002398c1ea8429017e399c04880c5024e397c1de812b1cde3a5c14983cf145504ae72a8e5f077a0a6c72b86af05220f3c72d82631ba5049e64a8e5501a20a6c72b81371ca2065c255812b08ce39bc148812682574fd420a40bf80c239947318429192a3954068808908be02fc72f81371ca2065c2559312817f39947318429192a3954068829b22fe395c0358001017e516c093ccbf1cb502fe732845f011201a472a8e591d2e39bc3578e61033245049e040619e0643640308e590b6202fa08dc00104de32ba05fce6d072201ac000913122fe516c8f1923b2a02322205bc6af1cc1018672a90d7099239440cb84a521b2164c0358001000a39bc44d86af1cda39841c882f5018a046c14886ff1cb6002e8a18d7e800b39547288197096100060308e5d000a358c0008e59017e002c65d81b48017002c73680051ac6000472c8f03016d02fe0028d631caa000472c81930e5243743b481271ca202fc73481431cbe49541788e530356398413f83b7071902fe396800b1cda00146b180011cb244c486680bf004202da093c00b1cda000472c81c31cd204ac2c9859b1cca049c21241c3800a04e46b1412b8e5a00146b19131017f00146b1917f0faa002c7368e632a0210d42ea40b78b26166c8658e6480c3000472c8273001639b40028d63032644c4866917f1cc654040108e570386485c522842b086a399473490d70272432c2528e510b260784100400b9caa000472c863b1cba09cc06880011cb2092c73580b700c202140058e53035206ac7288e61017e0bd4095424b849606c4728424b835a394c0d98e610002396417a91b10257454409540b788ca02dc732412b9cc2000472c80051ac645fc6968e5680c300146b1917f1cae000472c8067032602e437690dd228604ac72880611cd606cc0d68e612362394a095c0011cb206bc73081371cbe0bb46ea4061800a358c8bf8e571caa000472c8067032602fc9a281ab1cc20bbc030940a817f00146b180011cb2064c8bc811705e201862548e5f028639a2002c0011cb2019c0c980051cda018473081af035606cc72a8e511ca64d1473580cd010a02fc73280b7025643743f884a50c764b3c72e8e6304e6074601f91668257001473680611cc206cc73581ab1caa033405f8e65016e394c04280011cb2019c0c9812b017102de23484611cde02dc733412b8002396413985b8817f018473081ab1ca602140d98e6b035e39440028e6d000239640c98465095e253c2dc4061800a39b403085b8816f0f8c44d40619caa03340c983b9037e02fc7288e55019a06a47298085036239ac0008e5904fe019c0c987190e2e46443e180b708ca39bc0308e64817f000472c80051cda064ca1f80cf0b710016263824b000239640c980051cca166c219947f04fe3984095914d00f900161648e670112000472c81d11cd6092c0c980bf017632446438e6f073239a41cd91c7239e01d47318e57006e001496783db219e1a1425c85930b66197c8b693ef058209e472e935d1cb50e6e04480011cb2064c36786d30f72382473081ab1ca613ec2974399800239640e88e6b087601f436786d30dee382473081af0356394472984a9268a513a164c3e3000239642e593190842164c1648e63007e10e403b86cf22be216472d8399089d075e0eb82368733157c2fa85c08593484498c83e31e5639fc711855f10d5092e05680b71cde0744735846508c23994733821387c64d3498c41d1800239640c981b103663944a1f8e60816f02b405b80011cb2064c2348e6b036206cc3608e6080c302b405b80011cb2064c2308e6707c61b040d48e53089e225c2f08e5b038e0182095c193035e06ac0d98e51268a1d0c735407b819e473a000c00100f6358c0928c7080f701ec0008e55019a018c0d88e6b035e) (q (ReplayFast.packedGroup 6 0x2a45628e5d025a0a2c142811d1cde396c37f859f0015067e01181571cb20054728839901a60a5c1488e611cb6068c17a91f28247008c0ab8e59001e39ac0748e53002a39441cc80d30a22399c0448123033e39bc14b8e61034647820cfc12301d2394c0078e6b0a22399c27c802302ae396408a8e65002a39441cc859f001a112c73085e5051e396a091c023001e39ac00a8e5101a602a45628e5d025a0a2c142811d1cde396c37c87850245008e0078e6b022a399400a80231ca1055e72a838d051a396c0438399050e397456280151ca201941498e6103461f0c38b83b9034606fa091c0e91ca6045473284f90a22201c7334023895615ba007c0231cb2048c73081151cca034c00a8e5102ae48ac380877d22e6008c72c81a5095e01941cc819f2326105c007419f958a3974143838c82af008c72c819f1cba2b1417480151ca206940178211040e0832011c1571cba045473280231cde167c1c681151cca005472880d3050a0a2472d8e6105ea0bb4915402382ae008c72e4157802a39440d281151cca12bc1cc80d3158a39541868e6f0eee00bc04380891cb6399c0ab85f529650c3656280151ca2069408a8e65095e0e6413cc59f0255055e0748e53022a399400a8e5101a60d041ae8e6105ea48ac8fe92c282574b5ca3e841c81d303a413c8e6f0047008c0148119800206d2074ce5d071a2b1413c8e6f0232396400a8e51033a0454732839901a600c414b82911cc2396c17a834501d204ac0ab845f09f2399c313845284f3046472c80151ca2067408a8e650732167c233838d04f23974562830d05ea0e3c7304279871a045473281191cb2167c00a8e51050a0a2472d8e61038e331417a827909560e2e2b78e6a861b04541868e64823300bc08c838b158a097472e438b82320e2c01781ff02550e2e08a8e65004600a400084671cde0a5406241198232048e149838c823304647368123158a16e2091c5931cc2046473685a70b56048c08a8e651cde0c36233812b802a3944042819d01a60e648c24123822a39947378467002a39440ce808500ca0e64069803105d2067c72e8ac529061b9c3768e5b0e0a1efc1a2815709f24d54229812a8233005408a814f0b96046414a838c823344a4a8485bf0cb203ba08ac0151ca20c3400a8e510232045472c82f51cc2048c1c58593073200a400087f5071f0a241478e5d1cb62b1420841158246046417480151ca2019401791a92906083472e8e5b05262b1473081a3022a4dc41c187492911048e091838f1cc1048e1c5811905d20054728803105ea39642dd948302450e3e1c58031004600a400080c5268e0a5c091412d802a39440118029000204b21c5c03121b104b69348e6123c60bd472c4119803a22340968e5d0062435c23f84a521b2005472880d3023212ec73581a5023a43745628593002a39441cc8c9126ce396421785bb01d639bc729846926c904660968e5d158a00c486c859321ae0e64734811921ba1b549b38e590b6239b421d807c8233005472880d3094a0462096c0151ca2034c018812d050e0a241428e591cc2396c86b90d9094a164c9e882eda2a235fa096c02900021fd208ac087002a39441cc80d3005e00040d181151cba04b472c8287033e46141258e6f0b76083a0cfc287005e334208ac1151ca603b40758031005e32440968e59085e109c25281ff002a39440d1839901a647fc9e8412d802a39440d1839901a600c417a812d0ece0e3a096d173232e047490e8d7e822b005472881a30702085c069814f025a055c27c8115033e399c87485e12315067e06980151ca2068c09681570732021c27c81151cb20bd40e38031033e109c252919327b611148d2419f8b2635fc39487692586395208ac0870732005472881a300ca053c0cf80b921ba4dc43df8031005e045473782ed0b2643ac095c12b1ccd0bb600a8e5103460e640698031005e109c252919303ff0ba41084115852a16ec08a419f802a00c4017819f1bc616ec15f8b79084d067e737846321d6399a096c0151ca2068c10b808700ca0e6401886fd017203a472c838d21b20a540188123883e435a08ac215084e0ba425293da81d31c1c8cb81c705ea07fa00ac39901a600c464880e501ce03a47298085071a143400a8e6f05160a5c14882951cba398472d8e59158a0d14033812d024639942588e6b022a399c702846122b9048e1c680151cde0a2c72e82951cb2039472982971cc20a4472d8345158a14341cc812323d20bb472f81371ac6132c03e8e550d9e0ee49044123871a005473782951cb2019c0728e53052e39841488e5b068a071c1458e5d158a1434042839901a600c4392919723221c148c7822302ae117c2f08122825b0e3400a8e6f052a39641488e5b038e0a2c72e8ac5052e39840728e5301d2039c1cc8c910b2616dc732819f0e16080200ac38d002a397414282871cb6396409687250716164c42c438b825a1c941c680151cba0a1c72c82851cb6071c261838d002a3974072828901ce1834018842721da4b62096c0e51ca60e3400a8e5d051239841428e5b068a0a1c72c81c70a1a0e64069803123221c1411181570bc21794091c4f908a6399a00ac0e901ce00c40178c91002a39640918e65085e109c096821082470394729838d002a39641498e61051a396c1a2850d158a02141cc94af1ac6) (ReplayFast.packedGroup 6 0x5488b8e63257e1b5c3a488091ca900560e48051000a358c03c828d1cb60a5473780bd00de002c73385e5002a4afc731805f006a0f6c1f08e650bfe10cc524400380f20a3472d80870526398414a8e6f04de01440028d631922000c73285b123da436498c83e71cce17fc23185e5016e36ac174906f062239440d19182816f396c14d811a800701e41468e5b010e0a4c73082951cde09bc0288ac5000a358c0318467000602dc73390a507ba43442f09441080a2dac02f86ed1cae1cd499e40b780f20a3472d82951cde179400180b70526398405e8051158a0a6c00581570e5e0ee472a415780de072402f85851b5600d42ef81f907c20f7c33e82b3296d000e0028d631cc610b405b8079051a396c028829b000636ac65f8e56800700146b18079051a396c1498e610006395205bc079052a39bc233828d0526398413780bd00de014456280051ac6164c2d785a70416082405b8e6702424ae473141219eb2429205bce6f08ce396c043829b000a358c22085e50bfe2854524842d1cc602dc08dce5704c608ec4f440b7958a00146b180630016324402f8585194a02dc0fc81f7056a397c11c8a27076a0e1c89e40b780be16149208ca480f301bc00091771cce02dc03c8e64816f01bc00080c5005a0e446588e6c80f301bc00080791cd603140028d630ae2215a03cc051000a358c03c843301d239bc400827707b2117c0448ac5000a358c031800b0002463c376918d0ed602dc3fc841d1ca21c84183831305d2320472f40b784ee2b140028d6300c64b4c367859303c101e622f808900de014456280051ac6046c73680e91cde09dc05b86c300f2164c01e8156816f00146b181a71cc202dc8f5411b80020e44062407f84e2046a028c0511cb901f6142940480a332d41c8812100a20e4400085990b3639bc732828b0fe90146028886900a201f4038806f0b96170c35793b880fb00146b1806f1cb201b42638e6104fe0472028c0511cde0e442e580051ac6000403f819f1cb2170c8f280c51cb60b04144808710b239848cb915f0d9e01f40028d63087210ec7318e6924921ba47048e6a833f0e440cf407f872201fc090c19f1cb104660e9820e80ff014473780051ac6000414091e51cb60b0442c915f0d9e01fc732846700c101fe0028d63199a00143f4406188661afa028c39102310016028859300fe399400280611cd9014603f8e65000a39b40288e590b360182028c0511cde1bec589407f80a239bc03f8e5d000a39b41c88e5500d60004062826f052a0a4414b8e591cb639840e383430b2608048cb87451b0232e2028c0051cda01442c985970686399208dc23b053d02fe13b918e80a3001473680511cca01868988e63085644c40028e6d22fe5404522923b148d01460028e6d072200040288e59087e014472c80bf000a39b41c8811b1caa01ac000806129ba3982030c4690c422022028c0051cda0e4408d8e5500c239ac0cd81211cc2075472e8ac500a220220eac0611cd639540cd8469000a39b41c8811b00d600048f28e5b10b21ca439687bd0eda51ec2f28e67253e4842090c469000a39b41c88e550002184472e8289195d014603380051cda0e44035800b0e8a1d048cb92d304024fa473381c11cae0f8c0288034817f018473540058b7202fc2e580e91cde0484866802121ae32c400240bf992a2b142e580e91cde04847288e55017e39ac23481971cca4334257801f00a64fd473183ef07aa396420e859303fe0fa2090c5cb01d239bc09081371cbe02fc735846903aa129472a863b1cba080c298871684072b1464941d59caa066c05f8e6a824304dc72f93a91cca002c000812f024204e47348e55017e39ac0cd84a70c76397456283bd037e1c6c8c68c7e833f00048f14003819a0ba4031800b0002000c72e81d51cbe067c1c441d580063974143827b010e322c06682e900de00041838e51033e39046509345011a47dc3fa8fb4833f0a1c000824b23c6008c7374003842e0a6c72d8c8b05d23974562800b0002080c73083b9040e07540cf830706120bf47288c9d00064dea0cfc203033e3982103ce611cb602347299023068a2132101c07306260c040a241d599160ba4562800b06820aec96187670ed61b4c8c08c9d062e39420cfce5d1cbe0ba4562806300e6002c0008389062a05120abd36f1cad04b6562921482474c64733411d9ca2068c3604005800a396208ac5590b1d03ae1ed889a81d318c473640b78c1a0a4c0748e5b016e39942d88203041d03a637b860d0882520c9c182e906260edc6398e50816f0a4c3c1919b08c6179405b933d1cae03a49b740b788c61dbc2f2880709f21e0c72e80b701d3164c30b40b78bca0a4c37b919b001600046d7820f0382088c1a0912f1956394a054c43326750056000806f28b6396c36787830722031414a8e6f08c6184a007ce551ac6003c00a81d4801f008c00081b5001d008e01680910722399c736845f1136399200ac06f002a3962007ce551ac6397400782f0802b385c05b400f852a0a5c72c8e171cc1002e6488031022a39940748e5301d603b4005846708ca117c7378e6b1cce1444254845280170e3401181571cb2045473280151ca20e64091800b033e39bc2cf800d1cc20a3c72d88590e5a1df49b483ef0736399a005c02302ae39640078e6b022a399400a8e5101a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c1938b6284f709fc13d900a899f11ec99092af099d1be69e485148de74eac25e92af2641039e07388188dd30e2428d46e581fa041c01a45ab832a16aa361c19528bd0bd601f82f48d23175c34846c186de3de22eac5271fd915b62b5856c8ae31754738431388be50ba0abc64d0ae1043e087815686030c4c180400f86f2003a0e7c1cf28dd1afe063949683130a9c0c4468989d21a2235cc4a728b91a6e0b894528d0f1804a1d45b98c1216e2317c52112611886301927c8c2f1804a5e4615810652320b6c1a902d9184e2928e348c230ea46e2460f8c123c222ffc601163d17d63038f448bd3149c82d45d5a80e4eba2dfc4671c3116e61ba8f0a8b6f174c79145b58f823c4a2d9cb4727aa2cba2d7c05b224516ae064924c8b4f0674a52425984b252e22d2c23d294d16860d593468b1b43ac1f1940f21ad15c6329865b256d12a62a885cd09ba12a22b7d3b9071a39c22b1c609253914de30f8db6895312a487c4531a81a04ba297c52509e25034296d48f24be1272286c4f31279132e341908b05760e9c76244c789c24662261cf67097f18c4a2c44b98a4a45ba258c665264d12a67768798892315442e785a088ff03cc2484457a262051a1c7cb371e7a28020f1c38f03c639da225cc531af1046618e831f05260462222c6070b150d168058345202510fe16f86570d3510be22193f90bcd107e33b887c883b19dc6f641158c06045220cc2b10fdd105e0ef87c70e9a1046a74857487df065c0dd43e98c5e1aaa1dbc5510ce219221dac2af10210e6e2d5947687331734a09438982ca05ac0d68514862f0c5c1c48a50871f024c0f18f4704823d5a1c6c29324d90e2e5858b0307f22c121c4d375062e0fcc522438780ba495a1a1c241047a3f7a18bcd6726e90c5630d8db686230ce4464430d819e1fac1de87aa815b138c3d287a70ee61c6c20a80b5015a06ea184c465094e1054a7184e2860f19fc35a426784ce1ad2180c1af05260ec217ec4610a590bd621b8e07232a2542178c0d70de50bb623093508583063402a818a8537018c40942958bd23bec1a4428d8566411c2b14279929607b4030426b81be059a125c055014101c60f686a50d5201c498682e48447120c24090c88417186c95542098a6e03e2103c67f0cee177a102c5db25c1080e1ae850e840300bc00e81f683ff1814114836f04d507861f5845283ab177430088dd00be49f20e8c61b0d65070e30c943483471874062419f87f215ca0abc65d0cb207c41ff82e50d4e163a096c373260104ae1598331020a0b8a091c217069104861bc9302823b0e74941411b8b624c62003c0071d863aac11d8eb881d30aec84340bf8cc6506a05bc44308ae4e6a057c6011b8e52742fb407981e64ff4248407187fa0ffc24c8ad480df199c95a40618c16163a028c0d92381008e26e8f32802b181411485fc801f07ac08782e4801b196c329831a8017034405f4007800e40e411f8fee800f090411e8fe6800b0cfc34a814680070ad4a3640018016001c732807100a2000c72c8273000a358c5628063000200340748391018a0a4472d8087001e463c20886d30b264afc665400f801a001c7328071000203a41c880c5052e070a006c0071cca00342c98425001e20542649438801b00347338e6f000e39940008071001e070c9a38e5b0bca000c72c800b00a209cc9e6400f801a399c044800f00a2000c72c8273158a00347338089000a358c031800b000e39942c990cf03a2398a007c00b00a2000c72c8273000a358c5628063127500360038e652632164c00180071cca01440078e6107c6002c72c8273158a484421084a5001a394426486b8801f001c73283e3001601c40028d6300a2000c72c8ac500024d1c72d90d72632164c0908859198e398c8af803f0d9e50dc21b8e690982534c72881a51cd5002e0038e65001e002c73784630245002e00080071cca01c40078e6f08c6399c02880031cb209cc56280051ac6002c08e8e61268e107c908400f801e39ac02880031cb209cc56280051ac6002c08e8e61000e3994038802324c9003e02880031cb209cc56280051ac6002c08e8e61000e3994038800108d211847378e67052e45da005c0b5000e39940028d6300a22b140058001062a04bc26084c91cd239ac2348e6f01d2008c21d925d025a398438d92011ca9001e0058001002a02d40078007094a0c5409740158006396400a80051ac601441398061158a1afc2188e6918de3952030c0031cb200540288273000a358c562800b0002003c00384a5025e0ba410240158b3e0052003c00f00da018422f84651cce001c735406180a2000c72c8273158a04ac13c80158b3603a47374007800a358c00091770ae201440018e5904e600146b18ac5015e39bc07482910b36396c42c872d22be1df43678419000e50da007c0510006396413980051ac62b1472880150b2601bc73780e900c21194007406f800a358c02880031cb239441398ac5015e119c13c8431095e0e2a00ac0510006396413980051ac62b1403180151cde167c233834d127500567288051000639640028d6301d2166c219834d1b3a2034007c00f1cd5000e03c828d1cb60a547378051158a00146b180031cda005472b873100fe17842f287451cce1b4c85292bf1cc500560288079000639b40028d6305263984037800b0392) (ReplayFast.packedGroup 6 0x86c54a87ed856219bc3f14797804a39c41cf83a10cfe2de448a80c48bdb157c30b90eb0f2e11322cac025148a16544858c03183a417c60c84a9262230322caca4516ca16546048c0b180e173433587e91b6e2d4c1588c7f0aa6110c3f187ed0fb61f2c2f6938d265e085c55681dd03111fa60128c090aa6110c483860d0e6e1f6c3f48471262230023f4cc7125a9165623787e91852309c2a98c810b96321c30685951b6e50a45af8ab70562391c9c64c878aa6110c96a87370a561f6c9d68b5f056219cc3f14c818aa611bc1fc93b116f21f1433486830d8a0ac45af47e998f211bc1fc8c8118ea4ab45bc860d09ba1a0c34087e9182132061fc8c250aa219ac2548bdf18260ac408e8b5c96cb2d9451f4c7f88e246d46004b65862a0fe42378b65184e2d7c2a882b10ce624a45ef4b65862a180430d8b6518f317345234b6588de0fe43f48b5b056219bc5ef854f0bee46d42208c1116ca008a3f4c3f90aa219ac2548bdf056246d45aa479780663f52366c6cd183a1aec5df46cd96ce327c3cb881508de1fa49dc852b18f22f1447284430d9a13f42e587b30ae21f74304938d153931e69dc852b08de31fc22186bb0d9a13f448b85cb0f6615c43ee8609111f4e3455b47e988de0fe44478bc7178a2f0c3f485cd126e2dac63a488f98f232021a3c553088611bc1fc888f1e663e2c3cc83471e1d320623783f918fe110c2a986cd276231d429587c50f96183435891110fae19a48ee85ed068e1fb263fc6bb185131d622193168f2f1e5c40acc0b0d762eea3cbc61b193e10041fc846f18ea164c33f855f2772185c7388f590a56113422090eb1d4e06cc14784fd0062511c9f0912f07621ec41808d4b19aa350467782e90f2e119c06c819d102a0bda63acc9f07f2186c63a8bc7178612a48da8bbc98eb2d9c63a8c798d7624a2177c0250c02186c42091a705de17dc934865303a131d6012846f07f2469c30d86bb184e46d42a8941f182a1f1433886c505622d7c9f183af23a531ce8da8c0e96cf2e5c5c88b95173a0fe42378c731736110c63a8b990c3e4ee45b3852b222931d61fc84a90b9a2e4c3408b7898e72e44237861b16ce0bdc3c99111236a2e4c2548b9927724f3c30b4c718fc614ac15893ad16a531be22183f908de31bc2e5945909b20bdc3cc87930fba444439b929909f931be1fc84430d9a4a6498b4b7988860fe43669259262d2dae30691b4805f00bc93b4b67972213748da8b9296cb3d843cc48c78ce21544913489da136424c27d8f9e87172c3c5828b0d07162c2c2548b0690e3302c44e8c229063147c41845f38a3e14d432c86530a2a17cc425486d930e077c4dc40af8c3602ba430c52109e220c242ec02522c1213e29084f31061212e29a86b0908f159422648418c0250f241dd0b10c9619541cb86b706d6248c79c851f18f61452418c5350a991a3631293b681830d740b4406d87ee231a035c1ed04d9009e19c90ee804b009c1928b6510e2213c0138325283a1a34035806d028a03c441884ed16ce030401290ef045e211c194884110ba218441d884b06e611b477482b107961e4c36283810eb2153c1a48687043621b2423c84f064a4fdc4234b6789e620c25b2c06d00d613dc0a54b478a3e4c7259bc52126092c8e27c8154963f182c94e4ad583164db40c3484f909e0c94013484f909e1aec4318870958b382c6d48e1094233fcc7eb859f1fed01be304806e930b0fe4254493d81e2128a49dc4dd21f1238623888e0926319d460a4929949629ec2e78a7e91bb19ac3378a12919304246f3865d24d51c2629484a28df70e9c0e8432796ce0c9c5eb45bd93c2137c4ed420da1ae1c24106812924ea53aa2ddc6a307a108362dd85bd0df60834441c2930d651c26866801f0e12220a44dd4cf2421220e2dd888290270cc44099414912f020c0448e8e911f110c7ed488d810e020c0448eb4910f2834518832b14d9220e2de86b2863b0acc198831c890711c45eb44818906120401a4869942229ec1958a3490b31aec5164815a2f212ac5914813a24a1a9c2c448119af233942c74337866e19f4896480d882635c2403c69b21fa1ee22dac4af0b6920066cd8db1032e366222cc6050ace089c2fc431b88b207f418d47f98116098c44747f1811e370a1adc1ab06b63f4a3f5d1270d251fa62e68ef88fab41ec839901e8f8306bc1e58f868f7b061c0c885231ec51ee601d87ea8f570c4c8f394568f4f143c4948fdd09391e9632b865b0b811e0e079846d07f23baa3bfc47102a210ba3bdd2b31c2110f626d90fb0efe10f23b6c37d12f51dae2e785511ef91da634185350d691d9e0a794788e8f19543584743875a18a22e4cca90b911c4e15f90c6877713640a4417982a2468c3a587530eb21c4c87283bb02f11cee0a8870089af2bec4c2815115cd03b60b58ebd01da00c486c84d68e6b06b40b447319ff6468a1a5c38306951cbe08881468e5b022c1314111806200840884729946a174c5154725a1b2510a070c6a31e76155c1fe80e10b5d0a666d5829886970544237834a89ff1c9438d434b89fe0d2a269d0eb1d4e134a393c4ed0d524e5a14ec0d1053a1d1c0df4725a2e6169a390d0f719c91c7e23993248e171d6c1a7470187060d2a37fc65b02311bf635486a70b1e04549e3453f88f614fc6be8681255e134213fd475162e)) (q (ReplayFast.packedGroup 6 0x241e012891a857b009415e48e9804a4d4a447c02527e5205601291e48fe700949a347df804a1f7a2f5c0250bd51fa601292648fc3009493447a5804a47da3d1c02522051bce01290c8806b009401a44a9804a42e2166c6090ae1067e254819f0a721e920cfc4a909ee51642e58863064a443c37987a3148a1e9429a819f08da11bc606419f947a0fe43f0848f0f321e743e58755033e507c32282cd16191f8607989f28f4b13dc26146f3824612a4379896e8f47176c25446f38cc20dc429387a30de6136447447a3804a19dc47e890f25da4cb2254c1230f462f045e388e517720fe43238bbd070612a43c98bc3222219fc30f93b91ce223f4425852b074e2efc9cd85ed1789191e01286468f471aec525478384521e5a379c52706e20fc498e856c8c9f52e495d4647a50646d41d585ea8c5b009415a836d0d024a0c47e83ab1235176e19d88628a7f47d452445178a6a51e44ae85188247176c09144b58f363ba2102c28f03a1048e50d8123040a301440a8025120e14d428f93b9275a301c5a98551056245d4a5885170d6e19543258c090c1a18b4a3c8423029e3ddc5564205804a12d41028a1b024614d4742851f22ea1adc31a862d25f215341e784d9064a0c5c3234517804a469c29a917523f112d60918205071700941bb85231d0a193ca4a43838f462ee2104c61b23f21ac432a86530d06145c99a8686840b082450d81230a6a147c9dc84b5070601bc1028c9e8707048c10485350a3e4ee425a8a1b193e0e2c157853f0d760e0c5dc453f97fe305461389bf0ce215443c144b58d021bcc29f4205804a14d49dc85f31d0a0814341884b096a1ad233dc9211095082633d8a1b024614d474293b9193e193c1f88209040a1a6601286830d6a0ebc9fd4209804a3a1429a847b0d020822327c0251d0a14d4327864b041308249fd42058d3208145dc8bc707072ef44c28bc2840b1aec60a8b5f185211b41c182048f47008c5de4699953a1aec55b467b824617ce30d8535109617cc8fc86550d061a1c99a94788c8f27cc03c896e8c7f4a8428c45db8246170e27b8830840b154c10d82048b2b3f4433d456fa44e1c0215bc6570cb60adc0e890ff0d0d10be2af8e32867b13ac9cb4295a42238ca119c4f70a9908161588349052a1d7430687e3236a24c2091ca3d024608cc2b7833d18062e446028c090aa608149d68db70a56183496a863f0fd108165a9820508e225646004205804a110c483842f04090cf609182330ade0cf45218c6f14910cf633b8c17172e308423784430b2a14ac19e8555085e4b546dd8b58867b0cf434c4595a7724eb460f8b59085f1554217456f8cee469c0e884bb87420e7c0624233824608cc5fb8b8f17e62fe45dc846f0b2a2ff42a987a3281a2ee45c786770cc22d443238bfb221e187c2ed856f0f4a170c25d8ca88c8f0e0c15886610c8e19cc21785e524511e8e2a9846f0cc23d9c71093b90c1a0e045fd8647281a2d42323c2b10ce6192414a876304361c0455583f102a226c22cac9030cee186c0e88f67036612f63cb828f018b009406241d9851e0764753949a846708cc51f4205980e08149dc86090a562ab427e93c3271912d61d785ea885f0ac433987e325221f6c9394233824608cc21784b514860fe463784bd1f5a309225ec46f097a50345ae44bd8aa20ac43398f8b1f262f7a25acb9518de2e6a217c3f90cee186c366883f03a23d9c2e5838103661e5c10b828f076212d425e87c50f9a10bc3ac879b248e2c241a493310c8e136424544bd87f2507c52344b5972a2e64a0f842f8f9a1e6c17b84d9282d08ce7d68232866715249dc4233804a2e5c5e08c1708de243c60f82331842110c2aa83330f5a3d9c0d9852b236a303c33892910562474c5ac4333804a110c48786610c1a4b5421785e70a5605443f08e2113721d8c1f885eb15660ebc10d90b716b108ce60f8c170c361e5c10b9383046619c463942338c363d9c295867703a206cc1c08601172e11bc11983330b2a0d242a787610bee1ed49df43338a5611bc15582af16164cc419984d9063e044c25e8c0f096a1e8c3d081510f2a26e424680f1266d1e5e93c88470d0d08ce1c08b9716b20ec4158828f0b2a153c343412384662fdc5ff8b8f17e62fe4237879717722d94091861f277239c43668db70a560e045fe8b510aa619bc94887e30eba1fcc2e594291f622aaa3f9c5530fc61d745b3888e82472d942378bf917fe2fec2a885cd0cd6048c5fe87e30fe61b14447875d0f361fec3068db716a22c0c35886b30a560e049488b678bca0d22581c6570d022fd426e8ee90d2603c4192832925ea2c0a5b2c2b1055e2d446168b02911f1f8c36287db0f8a4c1c77b8217043607740c48aaa82472ffc5fd866b17f21544237861b0c020c545a882b10fc61d74091852b22164a444d8844106ee17dc3268d8482470c545a882b10c3647e435883810ca6048c34347978d762ffa366c025277239c40d993471eb116563f192910eba11041a4821724f108ce2008b670d9a29142ca867f0c3e39c46db839f0bda114452193b90a56187c6db82331812302c5a984430aa60ac4337929108e20c146004233a77214ac30f846f046630a42218c8109fa172c3d994290fba223a119c46f07f239c41cf93b90a56187c6db87970b9650a41198a490886154c27e903f0f62) (ReplayFast.packedGroup 6 0x2bf260bc391182b12ec7384c1396ce056c29a8266981f1a9c9bb92ba980b0254079800098070e444ae46e98a3e1ba225ad2d101e612d43a94bfd89be138461e42cd8722172c16646f98cb214d437c884a97f70df405f4bf78cda19ac5934bf58cda19ac35d8be497e70ebc8ec4bc580ae016c0c84b9d92da28640a88a32874b0e944f94b9b87222e661d68b0d01890eb61d6862327c52e5e2939100972b2af49574b93890214525c8d131029901ae305806a96b30dec6c246e589521b9493544a1803a0ffc5ac85cb2242198c1c885890cb2194c25043a58ba227fa18cc20f16264192092c125074a0c625b2cf4304d12d661c885cb0b22162c1ff894a9557198c1c885cb12962aaca1047258ab61c925abc55525a92c3634183af16c923b62928665020613cc287870906e241e44764b098aa6036a581c51f0d552ba67e589fc956f00cc01081f685830b0405194a0956b00cc11745b78b6e2a1e63c85b7148926f60a492750295148623a85210a371ba406f851a937315e44fd49b58cca11d432f49b3875a03124bfc6a70c790e8e1d183a501890d1e33683468e531aec39445af981e137460244a18b5e128249ec1b3018924265f991a2857f0afc8b548e994560cac504486d96b60ca4586471f88de4d848d144e789ce1c7a430c4412549215e08493988ecf2c0c4d946499436276c5218a41149225bc51e84f585620fa610d8c86840f3af41914123840e048c27a83e90cee149442b8c7287d3048c103833707d1076630d860103b10fa6103812309e212f4295910f10c24f145228a1b1412143c1f4896e8bd313c488744bd8cee3dec3188f6686cb19dc30d81d11ece06cc1b243e99486291c2a88673221611c45204365a34e12f40e84207824631fc1b28206859f0e5c47c4207840e2e74611891718fe048c3328525278a2e5c96e8c1516be2adc15888e9137e2e441f48373161e17a43b38e71184e15443248c1d08ea14d416791f90eba536461446499ce2309c2a882b10cea11c488586490a5647e46144767922e12ea1f4cb91278a30542928665263a2ffc614821b190e0d3c60e875f0a6a1f745fe420798fe081c0918365872e0d941b586650a4a1aac1f4862f8f464e9a1f4c39706d614f435b83e907990ede30484b0840f081c63f893d16b20edc31793ad17ee2e5a317c12310da2424158897f0c5e0ac40ef832905960e643a587590ece19fc30f8e7110960e0488f8c1a8ecf309460c94d908ea1d9a317ca010c5e2c224bfc6650a4a4b749e2829512fe0ac40ef8329073226d460c42958c02186c33f855f052a185a4dac4750a6a51e48fc814f235925fe4278b089213213c5ab486d8cca149496e884f15610ede49e88e90246199463f852525ba4f1410383b7062a2e5c41588811212240c4dc8914876f081c474893d16b2048c3328c7f0a4a4b749e29493076e25fc543886d02a226d42388b071826077c1948f5e936b05441588c6f0c92280461281df06520e62436c987136a21b44de847126d52a1e49e820702464f144748b590a4a199463f92dd076e25fc158938f150e054455a8471160e077c1948399180645f255ac2b10246149463f8c6f09e631c4557c5df0f462102543c6010c36261c4da886d065211c486283990a9e2f144dd497fa9262b5c4c88b55055e077c2388c6f16b615449de43b7a9262a1c4bf8aaf152a0abc238832918de2ad42a885cd076e3e0c26c8ae896b3048c4648c7e8c5f086c23a853528f218bc0a78441069e3bec96f46498aa6086c3244ae98ff61a4a54dc21b1cf926e60a8847117f524f60918c7f127a26e44278b9493732ba409193c5172623443328c7f0a4a4b7410384f908e22d643538a9b13722e5e9d68b399b6e14f42f54a9b9536077c30d831516720ab419490c50732153c5e28b9896b3234496e931d121e26e65c98a9b172a2ba45cd8b3908e2077c9b5490f873a067c9d64207972e243c63f81230cca14949e28c0f0cda23a44dc92dd097214ac29e853517ea305c0628b5908e217ac5bc862922161acc60f854f0aaa081c6ed8c20990f110c23881511e2a140a640c52509e649ac32a8c7298ff30045254c7398e223f40624c718a7a1532637c151277239c4295838122310ede33682af0aa217341db4c0988d651aa601cf4b1821300635d8a2a97fb4d8c3174bfba7f24e32324ce370c9107660e881d90f2d2fde29a890a97eb0e746db8335036a0f3a5f9c15124f52e460a78151172230725e2d4bd0cfe0a523ebc7c50fae4c1a5c8c47528f10b4e1698aaa971f00943594b79873a540c25d4b679ec644bc5b2c53d0d6924f6464812291d3143c09143b7876e2f7c3aa83ed127a468a2f4c5e9161d0b161628ca88bd3077c55b450f8a5217a4286810309e61c242a680590a1e2b520cfc53d11d1048e091819f16bb0e5c1b2836b079a2d4e98d87a29617059c135820100052c0e4df84dd13692ace29e80c4907714d441d419f833e28fa1a9c3530f2d1fc66378a00804b00943f84481804a12022d7c0250b5d1b9601286e481c3009407045a1804a1682038c02500e1088e012822284f3009413c428d804a0a320d1c02503452ab601291769557009465241b5804a06d24a5c025129526c601294b092bb00949744959804a5312498c025262124860128eb6872700941c9491b804a4fea42ac02510a9))) (q (q (ReplayFast.packedGroup 6 0x32045c445739bb23a0a037c52500dd0d263458a97069214343628afd13522f642b980f30ea61e6c50d46c5869219bc03c86c515f22bdc26e859515e91b162a98a2f13b628c22b9cafd135251cc5ec43498d162a5c29284f30a1a19bc03c81230ae624cc26f86930ffa1f1c3a6875b0d8a03c46b48ae71562195447b8c7306911b1654f8e8912222bd22b9c52509e619bc42a857301e24e646b484a308d611e41f68b7117c626a426f8c7102ce4b346b6457390aa1494332866f16f22ddc2b98be315fa137c83c8731171515ce2a98573212a1b125bbc66f0f9e1f2c3aa880316ed2de6337874b0ff62dde744869309be2be2573c2ad15ce22ac6404b718aa62f7a42ac5250cca41e457340718cb60482007c0711b7e07b400781211fca0ffc42a4ab18aa61f1c3f793b108d63f6254fce8915f91436293850d064a2a7c080837b0322062c99c94f0953f258c286456d89be4042286c50d0ada1c26293870a8adb14342b687090cc6181c348903115ce01e433789370d261ff4518879508da1fbc2aa8bc324c22f42385c37b1dcd1c265bb83710a1d15b64768a2e8a1b143403c866f090e24dc34987fd0f8e1e541c1c48716e24ecc1c1450d8a4e19bc03c8b7915620dec0c5814f267214343848bd9126e15b43498b87153e1ff4158870a8e1313cc22b8708956301e45bc866f0a1a24cc55884df02452ac63378b790a1a1a4c3fe874d11da2ac2286c50d126e414c5b2450d8a4e0df40c8809d0a1a13cc9da870896cb2d945ec4b7b803a04ba5bcc103145d2dde293810309e6062c384933907fe39125b8cbd917c62f049308bce96cb2f244888bba92672be4550893317c52b9e1568ae6869f1aec503434993522e2c55282b106920d3c1c0814f02a22fa4a3c85351f4d2d6e28f806e96b32f242218bd6953f2e1c10d8a9e95cf0ac45734ab197b22a7c9628af681ff199c5ac400f86f203fc13c80610cb6003a54dc335298d25760638a9a8e4b155c3924929872e2de23fcc08f0ff116de2db89288b4b031c2d2435b8cae0d6a060c1ab01811a46348895c912f00c45bb430f810a225a073c30f01cd2a9e03191668537033c14d428d8cce0a32308c0c30c212a6e0229280950f0684a32460f86ea183a17ec19b05f9294e0688c6c837b03440de4a498c0a53d200bc089002d01c66df807084f336fc13c4a478d762bd2521c4ed250614e48e281af28cd289684d90ab085a39321adc65d06b651e2204c05d08110d8e32f91d7092a4a32183c3ab06c60c1a241c48317a9286e5f18ee917b128261b8819093cf052c41d881893b71374236937290db4bfc1e6483b829a03740a547298cde19ac5bd468f86ea18245b2818883d707ac08280028a871a0406292870a8613422e6c09502a24d3a29fc55508861af20cfc6af033d116e335845a894306cc0d784d486570cac50c43a5812a3a9203cc3a50e5201e42e6868f0c0e282451e8a490cde12842aa89db0d7628ac1b984b125f2467428f8a430a7e11bc35e802714351af61588a9a89430e94250468f90760e9639480790b9a0e941bd8ab08c93149c77345cd8722172c2db81ed2166534490b865b0ab6048402e80fb00690e961d285d100f21ca446486bc88b719b43378b70874b2a9c30385d100f21ca48ce89e712f2294c3478a7d07e6025435d8a3725f2147c538844305ee481c22d4079874a192403c85cd29f6300241dc729150d19261d280790cca192430485250d76108c51546498b9a20ec35d860700f214941d2866514564f149dd884f0c9120ee1d28a088b9b20ec2e683a5148920ee1d284a18e52291a1d2c729074a01e42508aa729f6174439486bc894301e41c885cb1076182429284a10a4a18242e986650d76108c51a483b8e5201e4553883b0c0e0ab429285d10cca1ca453e89e712f2294c35d8a3727764f145128a690436321c4278a70907717445cd8a1280f301e4603872910da20ec8ce486d8e520e9241dc83b10da282415683290cd60e444b78a490d7651cc2aa8a2b0e961b142368931148121b641d8aa70e522e6c2e58b5b10da26ec15694730ea61e6c34780f3181e446c1f68c1928421be628f86f8982f2d941324c0f81e63e2241dc0790e5220ec603c37d1563149c7738aa78e5216da41dc3a5233a17445cd8a13055a0ca42708aa680f31a3c39483a5156201e441d83710a4e15b47738a4490771ca48ce8b9b0e5201e4558883b0b9a282452286bb1456181c3318329277625bc28f8a3d28e6290c29f874b08de4444878483b96b621b460389bb01e61aeca398bc30ea61e6c48f883b1dd2446c6284ab18d1e1ca455883a495ff1aec57f4ab180f21ca4558852706e23b9c2db4ab195621ca48ce4ab18ba21ca45cd8a1306520ab4553c5d112f203cc6078f888df3194c37c444b8d762f6a03cc68f0e5201e42db844b0a4e3b9c1bb8c0088971ca41d2807914120ab419485b70c0e46741c885cb12de03cca398f890ea60fb43cd92172842446c629844b0cb2252c02b8001147a2a9c04a86e9156101e639483a5233a16dc5cd85d114261aec51b807912f2149ca7c4079865228942708079181f0fcc5294a0997362822601c2b1190d1486290930a86b714d41ad4bef89e6040c607870886b70d6c35a44a1a166448425086e48e53300c3944aa5954a2fbc10d8b8a8e53305c3944c1b8d76) (ReplayFast.packedGroup 6 0x295c525878d043602547594ad1818608ba087c339021e273e4d484f5801e13d44f549a98cce220e2ef8b0489eb29d4540897b14da285c51484f514ad0fa60978146869729d4531897b142e0d2c514410f939e272c45e810f03b727ac53a8a8114fe285c514890321820fa44d4410f8c0e0ce493584b109e6149432a8659021e12a416b8c71040a03140ed86231105273e19c800f1397186c6e394410ab2181c333889923f243442c782d721a526a62aa86bc87d319041f486710ce62dca0b0c3ab02c1189630586250c591a3631294d70d1a4a54112926c88f711ec792463f8d062fca28cc63f0a3219540d586b4840b07f41028884918f31046258413181521c649d8870891f24ec5a789cb118e401c24787990f261f2c3ac89a90ed6273a37ec6a70dfa163c046894a8a37195432b865305be1a9c354858f0a36470c49043e987d22ed2442c61b110a07424e7cbb5139e319439d8b7e939730dc6348bb313962df46308acf09ea315a1f4c9cf18b6319461c83e915a117f62fe85f70c4e4d6a45ec9651072238c4508927117a254a57ecda107ba494a463cb6d188e31046258c49174a2bf486082b1118d2bf65b68c4d158636445d2465d8a6a057432e865715f92c1617781d9160a194c3434b4f955226bc5a78bd317ce2e345f684f517e12cee6df894a83fb1bac0fe86b295fb304ca3c489f8042007c313822f108f11342fe45fb8bf2211c2fd45c582d206ac2e2489995fa43fa44aca4900aa07fa445c60529e651142fe4885a4da1ac243dd1d71b1111f629c84ed08f91fe641a8122868f3aa43fc888b110a226444f887b068e225258dc1a30bf1276e1d587f290bb076422689da8bff217401a8f530bfd2c66336866b18a92c164208fbb15fb00cc2264ae7a0ae2ae41354abd86ce2a941354ab9818608c45524ab198522ffc2218c1c954b0d840d583669543199c1b6840e91832a8454e88c0954341f4712843120fd2a7e58d8d82953b10dc2148e2694871aec5a049a997422f4c5b18abb1b2230ea49dc93b1352312250dc4ed0a66133a4edc653126d26a61f983f7186d24ee1fa83f7185d24e6450821b11c524de30085ff8bfe17da460ce2b085a42021b9c33906e5075e131826d0c0a075a1b9c93706e518e61fa83f715710dce1b983390c7213b4a38437386720dcc1e882a711820a9419c863906e60f2c27692870295242e7958f592631240e3ad8a80906b2f3416c88350fd90e4e1c98ed2800335c4a13842d1d16000448181731ddd240e77e842d1dfd126e24d86a50b1d10be30c842e91a3435c5e6486d897621b2460cdd90ead101602f84048b37149421145999be210a46f745978b2e16642cd90748b2f405c2cb902090d3045449092528fdf3d64a2085de8f830a44117463986e60ce4434833906e6199c3f7832f283a0f4431c87c08fdf230419c83730fde0f2a460c33906e6507446094ab06e6199c31cc639081d220648a890311a2220441588bd121508fe7eb8ead047e402a488c9111be90a8606782a1239601d249bc37310d124ce49c8c5d189a136c6144911a04e10b48164869a2fe21a2460cc2d0f83279c3e083ce848f091c9284869a4ea0b9a3e0c14b0f82360a42ad39f1ded1fbe17080e7028906fe06681be8fdb0b64833478d94da104c53f475b94ae110c53a46f38a3e145a362c3f32591191e1d680c48c5b2c3428f862d0a6a18fc227851700620592316c3a70ed1182e341884a8b5f19ac3368be48ae73fac28b8abd0caa304a1a7c53f0ff5003e007834e8adb468459d453f8aaa50c2286c10909e6149463884a30a5a115a007c6bb001e28e2250c4dd0b2912762939396801f1aec007411f8c12023c08f400f801e214c24e426784ce02ec24e42678d0214e43168266893b1a0418292830a7213b432391452432290c6d184a087073a8c26a42eb8aaa11bc7c1414f8c16198c9ff400f8d76003a038d2e50d6d01be03784e109be2c62037cb0709ba2c12030cbfd0b5d003e037866f00f21a2c007893700c223a44438a2f08da1a4451b8555082601c487c8f8b0f320bac3e885a280e30fcc5164061801e01bc1c189370cde01e4349806114621ff43ca8a2f08da43e477483ed01e2414403887fd0f2a498451640718f5e19bc5e185550fde10641558b8306da000c87a8ee71772053c28f90bf177d01863fe8795126e2d6c195806117aa2ef424583f3179501860f687fd0f2a28bc49d8ee907da03c40388060801f0e0c03786070a1a19bc27988570a4a04240078d691fca128c235847907da4e54258857306da1bcc0b58f3b093a2a845f28be1179614fc5c4449d893a137c2b6449d93462f0c5c1849d0aaa1fb43c6456d9ada25b224eca9d177e2ee4241c4431e990e0e3458a9700f214343378383126e1a4c3fe874d145e25b4a3989f087071a2c19f84f30a4a31c429689bc869314942798b91094501be03783490d1621a2037c3490d1601bc44380790ada048a037c06f145d0d26037866f00f20d243fe89370d250d2603c87950f8e0e0c5b2432b9182120a037c3490a1a19bc03c868b09e61494084849d094611ac1f6806f06560ac45b8886886570c9488e832a80df042442b806f0d8a23dc5f189a917d232045528b8b18062f3a362c4f3021219bc292849d09460fb4235807927622dc43e582b110061a4c09184df11e2)) (q (ReplayFast.packedGroup 6 0x1214038c10904f100be057800305660cc43418ef5005e0c7c09a813100e105662ef87f880e3042400183ad05660cc431f86830cce03142ef8387005a01c2057c6670c0e02bc0f582dd1606000c159868303e20cc41d6936f057e07a415a810905720c7c098813515564adc31f82d902b215fc4a587ed11010b663338607015e07ac16e800305661a0c0848331075a4dbc15f8b0305720c7c098813503d207c415a863f02b215fc4a5855b11a222020acc65f02b203120f5c003056602bc0f481f10d060cc41d6936f057e2aac33382b5256e18fc0f582e1018a20c40ac82b90cbe15fc8bf888105b21fb472442e180060cc415982e10d521a0c31f83ad015e4dbc15f81650cce07c40f482b50a2e000c34182b306620eb4057936f03d60afc33382b905c90c061f9910685cb1a0c19882bf05ca152479341eb80060cc415986670d0602bc0f883ad26de0afc0f482b5185a2e6442b81ea84cf022c13340af80063bd408483ad015e3b0410740af80060cc4159863f1dea4c7c08483ad185a1a0c18f8135018a20c4125808f0122469c7fc88bd110202bc146c94d09be0d2a0e9c481051904661988ac10e4e4a22017cef5021230b4341866702320c043598b13005e074a08cc3310566199c18e8119005e30aa15ac60305690b9677a81f103d215aca0888131296207442642b98b0221ea15ad4f70bfd09e69ec861284cf3aa4a3042598d4e187c2b88ff912fd07ae74186bb11790586333923482b300a401684848243187c2e4410b875e26ca080c5df12fd02be7549461018901c609190d9106901ae85d8ebd09a1009e1c184cc8007000c1b98266800702bc013800316b601aa001c0af000601ac0808161056a0db429a80710571040630080af00d60db43338b0280e343cc0384003815e000c86d806b028220c2035c101015e0db415a806b2536056433383f10242042c4ad82b8824302bc1b682b500d64a6c33383f10c9d04060358101015e01ac1b682b5253607b432740fb81f6041401a406b815e01ac33f82b506da376447e8307018901f63eb8ef680d702bc15a836d00fa048455e81090452003c03584010bbe048c2db825880d7182407d81eb06da07b413c8b3b0b1618ec966806a843b104c84f4121815e01f43c1800f056a04846ec8c81043a048c2db840104b31094438908f04b2114484942598c56104c632909718d50876057807d056a04842ef4205843a059a03ec07d021202bc15a836d157a081457380330396436c7608141027a10242ef8123084e20d2102c0af056a0db403e8abd0cce4c7412c8f87102901f60578003056a0db41028f8700fa43d458581e921be0ae6172836080fb02bc10280030c3601f2102c2b506da081415c8361154a0b961d4890685730db400182b521ea072c879823115722c2c3118ee722fe0ae2102c36d0cce096498e407d80fa510410242b99b261adc75e8545028d096630d88410a8e1fbc4ed91f8840b0ad41b68367154a2c2a0e6cbd317e2110c5f6418b839a15a2057c0af025a0814057812d0202062c291837b0cce197495d826125350816057810103160dec32e92bb29724a6a0c5c0af031604b61bd8df702020ce409682b907a20f2c12c87bc831702bc33383f105ca02bc102867f0315081605783b1001e23b410243b185ca1b344d442e58e1202ba0c5c10106f6199c29392bb0316304c15c82e504c208021a4c87120d102be0578349271e24c21a4c267015d0c460a88ee285c7177c42042d7873e18a2102ca7f142e28a45408a6314ea240c4f586730aaa11bc35e40af815e08141bc93b91ce206cc151837307610a8e30482a3051e305a15bc68d001d08161b9850d015e4ee433f82051eb2003c295853505ad088e2a9855514ed043e5308a7914aa29f44c28a6a815f0dcc28680af021e003c0ed8b5b16de003c5408a7f142e28a44bd8a3b14ea155415881510add02be08783790cce181458180af0cce043c30283790d56088c09185df08021094177854b106a3c0c22640af821e0de40f68559111608941138373015e195c44240af83da0454090805d01f624840574223821e199c3028379264d043e1b9810e83b7076c5b9867116fd076e339867518b5043e087835b09ea0adc087c37303b6088c08782e30a6a20c42f9800f10ae04d409f81230b6e177c2128401127628948348f69211e12bc44342e3821e04240ed80f105c5076e1b9810f01f6042408282230cce0c440ed86f90a3e3b9c16e86fd0a360d8a0edc00f03b50c462f986030ab2043c333831105ba17f4343889921a647e2188c0fb0212041408a91c3124219ea111c223021e0b6c1888348869729944ba8a6b149e173450f434981e20504084883105c726a4007848f0245088e08782db0622043c0a08831139613d2087c10f05c24bd41718223156e080435483490a6a17cc22785190dd10d2608792f5139e088e08782e105c64bd43548f5b06923a1429a82230be614540078f7529021e344bd434989ea0d240f486670c362174a2080310b6a030c8bf812f02890b5e1a58a3a821f0b5c087467b8c36180493c85f70ca608122dad35b1d8208ba16bc4f9067214d428f93990be6003c28b933905ae109420088710b6e177c8478f1d21363da423281a50b690b5e37c851f0a6a181c77382d7088a163c31890a50cf51e3654089eb1452) (q (ReplayFast.packedGroup 6 0x2e1215ac6bb14710ace08a86630c0e40c407e8683161a08741d690f7225e44ac201802d018909e635d832b0916026a12ccbf50d2508767428535123501c63018115001a198c6c2837106fa143c2f9807083ff04240f6c3ad161a0314094c853065a211208ac0fd161a0454094800d075a031435d88f109be239208cc66d0cd624fa08ac0fd001a046408a8607025218b47a784250c5a13cc5cc86bb1e02239c47a88f111ca23ec221821c82c3250426f891482573a64992411581fa1a0c08c800d0212198ca7b81150ab20ffc1fe82bd0cbe26d424984a915fa089c095412981fa046427481288233042400682b504f20acc0b081ed01fa198c3458ec1166a0e3c58081ff08da0eb410781190d7618b415c879304b10ae688882b9143214fc51b42b995ea135c8ee8afa856b003413c94e50cc603f40f68ec1075a05841078119001a042415a8279013e1aec31685af17ba2e1c5ed8af706560d3c3494161801a058215ac00d04f25394084800d04f2027c15a866d08da1a4c3fe87950d76096208cc68305760dbc1d3908b1e6e41e42848118856b1aec57c8201134d09e623e80fc83db3b040f680fd075a08c4303800d021218b47a7847d084a09e40ff8b350d161aec1958a2b145a09641f987990f1e0e3c5198a2d12da120c4ec42b38cda19ac2d7832d164d09e600694e503da003408480fd05d2027c35d85af06561a4c3fe88030ff61e543d787d10f3e09645ea8bbb17ae2f745e48bdb08262d6485f8555096e168c190904284b3122c2468af301e6268c1f989a4846f3a9c2fb41ff966a137458041ed801a04240f686030cc60dfc581807083db03f41d380fd0c364f8a0c5c6590dfd04a623986890252436439283fd09350436294810d0321062629383770581003679d818901fa0cd46db800d0aba18cc222400d873a36dc3198b13001a11120c4ca9b01f9058e19a83ce829f0df40a740fd81fa0624a7d8162831303f40c4837d0c910626760860701fa198c818864906ee003c08a8559126e17cc86840fd81fa062c505818b03120c940b181091e7607fc4b58a1513da284c46e80f30aaa14748778a0d140a11b47488ee8831703f40c48109065227dc4fa816303fe0ca40848325031613844f9418b82123cec4ff8a010aaa19bc28e90ef13f227bc23682b11f160fcc4f9418981fa062450581ff031203f40c58ec102c608dc51f84df14b1062e0b1818b03fe03f476081ec8317062c0ff8f3b01fa06245b4860712e6027c34987fd149a1f643c587fb14be29844ef85551f0611741f6858f0df2296c22184710bce2dac52c418b81fa062408489f68313062426e84e104b203f40c58ec102c608dc5aa420181e609e20c4c18903163cec04f820104f203cc4c983f3132109e69c28ebb0d2509660c480fd03163cec0b18109013e04541f6872104b24e5410084e113222d446028a94840308043fe86930c8219ac607899884031e5423f896a8313062c084818909c22b5a0c4c10903162b640ff8a011306058c04f81091e762b8c33586930ffa1f642aa86070cc60804541837503122c0c10b938915bd080604f81091e762b8c33586930ffa1e543c58ad707e643ec17b8f4d15ba218456f41ed859e183a0c5c201031604244b4418b82c607b407e8109040219bc760860702c6027c33182790d261ff43ca89f513e649841f989f90316147c95293bb084620b450d428d92521aca13cc10909c2137411b8b0684b34b342dc420182c607b407e8ec102c6080411b809f0cde1a4c3fe874d28e61e544b8897524c225ba100c1630d16138410082370ecd080679d868b28e61d2c10082371265080626e84e109b208dc4188200846f247c8da8623040e08dc0c4420792524a0a100cc1105d63032083c5552189041630d944081fb14940b180fd017f0dd405f40fd81fa0c94292810509e626f489881310945041619284b909e64f1454f40fd9e76149427980fd2262433408384a281fb4f140b186070cc614949dd87572922041c07e894b020a0fb408481ff09723fac07884f30a4202943d3852b013e116c10082070e62468c3a8878f0b7a0d2c26f8a3d08ba25ba103ca27143a287c05b8a20840328044fc89f5016e27ea0ffc16303db04546cf94f7015e12ec29a91f883d7247c3ab893083d309d41dc829c83a71aa413641c9949201640ff418b85ee11fc4fd4163801e058608a8d9f0be602ba095c60329ee198c993883102560dfa038c603022a15648e190f700e2189c44f822f10d105661208eda8257368411686e482430cc40074119840e4fb2084c68b005d0416303858e815f18c4038409f8b96367c03c4071a1a2371a017c0031b2a000c3418331005e37641b683a72116436c7b884cb210a36f40b181c9020a074c9c1402f805e0c140018119005f00bc038860906f24ee433390d280e300bc0018625005e1a4404f8ab700060eb415983310c7e08043418071090a058400d80c4813f00bc001862500060cc434182b30cce00bc94486a7185a0964057831b0d22048c31f8ef5263e042409583ad013e114409080c51ff222f4146834682430ccc01740af8abe10bc2d88120805f000c1d682b306621a0c333802f28220de408482df03da4dbc18f92b7026a04c41c38158805f000c616802f0be618b2017c0af005e2adc100800305661a0c33381d90316) (ReplayFast.packedGroup 6 0x4361fb810c85af136c95342cf88da136c804410d882619c487c91070f3214ac3e8810d0d6107de34186fb03b107b65cc801b005607b42b581f7059e04a48868002859f3654001410d8c1a124204ec09d021907b6345802f064a50740f640c381864a1a0c4c08f0e5904b6011812d021f043c192941d021e0c940118377221a4e440c481ab111d0a5614a8d4c857300cc786410f8ad6043c10ec1f5000d081e1f68576804715ac345802f00460b3ca3a800f040e000c0ee8a43055a1aec1cc821d17a1081e01182cf148d008e35d80230ba628ac1038023859e258c167802300060b5c00781f5038618140ee861b022a17cc22c822303f2016c02f887705ca0ab41cc8bdb05722f92172cb4305722d1216bc9f1059f000c08781f4846f0dd41db40238046174c091402392d2008c194896a804725a400181dd0046263c15683991356003c10ec1c303e9008e4b480230006077410e8237055a0e6497d8837139a0b5c167421d83ba208410e899b1dee1f3c3aa82d1234203c4640898c8047000c0ee80230652263c410899507f224c42bd8997056e1f32011c00303ba008c172898e8047008c172cf730ea21f2c16cc2d90af5008e4ca83f9076a15ec4c687cd123e1e6c0118996856f1e6c01142378006087610e81f48447196411b41ff8cca149498e40038d76088c00680031469045630d91b480070454001822303fd045608a800304461aec4738b9884932c348d38646822b1a2c0178115000607269848b98822b1aec15b82490392088c00182e50aa62e6c0068525278a0bac08a93b10f8a1f3c3e587551006468c07882ef0cda0c1e4788b9885df50c4349846b20690bae4668b9885cb23fc5cc42b78d7609240e480031736088c50c82b712da0b949d887cf0eaa4b4451742e587f228ba15bcbdd135a18b41fc80f30e3e2faa124c6bb0006088c4558b988393178400182231e022e620e1c1c30d19000e111800305ca258a001c00304462162001c0030ba604061118c0080071aec111868b00060b1c19f800f001a281c33786010c3617cc8da8a31094228bc25882b7039204041248796856f25b477989d9014a0e92001c2230d761a2c00189f08393088c00781c9056d0b96345800281871804061828f16350b8e04a84431dbd088e1118163873a36dc31a816285c341344fe4223821e088c4948e708447001c19282230c6a24a41e74223800e0c94006868b16ba4e3c11183a1111e0f0c08042df92fe24a41e642d98ad60452096d2a902590b062ed802e857b023406242bb8c3217b2070c0e120a10ace63880c4854b0a9c3474295885a3512003c00d040e001c34582a5221a0ddc0cf8294854b443425d8222852b44341bb886c844739c415e42078b9601e417788410c360a9c1528aad07421acc8fc86570c961e942a08dd11609081611486c11245001e003810f9d2a01f625d88f8800f001c1ce8769023a4eb42958db70c1a0814345802f001a0c545ae807d021e077c2bc89dd13c22c244f4410f873a0aec6db407d9402154c087807d0d8e27d44fc89fb0efe27ba03ec07d10aa086c575844315d9043e544897d15162a343bf8a84800f2d743ab8c1516ba1d5c111839f059e2d7400382c1040a003434582070566077c9738295021d0b0615682af14090ace4eb89e112ce12d44ef422391ba001c0068b5d0eae0814345802f25060af4160862303be1b1c4eb89e1096a0b3c4ef400796ba1d5c102868b005e27d41118e71000d088e1cf82cf0d1600bc4f6866f13ee165410382b2800f0814345802f13fe15444f6866f16ba27bc4e9800d0eae088c15e800714021834349821b0ffd0b06345800d25060af43118123084a177c80282cf0582100420b90010ffa10a434942cf956612e2160c1230bbe100431c9000857b1adc29e87a302020f3214ac61b044646d414a82e3078a177c7fa4007840e1d5c006868b0566029415e86eb16a6177c00342bd8d6e0af429e862e85671a2c017806e8447186c8da829503a247e4325853511050816006820516ba0acc6db93ad023a18b429b860d0a560b045288a7912ee299c53782230efd0b065d88b9f175e2e9c5d582bf8aaa036a15dc33502c618cc7fa42b396ba1d5c60a800d16ba0acc5118a77057e4f1415d8a66857f25dc52e8207096a299a15dd3c50d1613cc09184250bbe137c85342b38d1600341028b5d005e2a3c58a898914022b84577821b05620acc9e28b25190e213c59542b3801a1a2c1028b5d005e2bbc57082b114022cc42aa8729163a0acc1038b2485671374236944c840b003434591a70c3618048da820505660a5415d82bd896204041e18b528577003415d897714ce12d452e42bb93422e8c5d382b989ba0802159c68b001a00bc4fe42058c36469c1cb91f9252a14f455741c9845229240e48895003a008459b82b30cb6081497842b3889a005210ec665043909e61ac8906843b18142cd411587ea048a07ecddd085a3fca038d131027a128a006cf3b022a003458f800d01360452006c2b300e20c9400680fd0212181c2c783ad0252196c31f80c4813f24845c94071822a149c5fd807101372404287407180e204543318607206203f43418b0d043a149c0068109013e37e415992170b1e3c9c2a794e50a5609643fe87fb0f2a1ebc15a86bb04f216bc195809b237a2bcca1884fd0886))))) (q (q (q (ReplayFast.packedGroup 6 0x498c3bc877d0f521b6427286bf000645fc6f5409f813e147c0709017022e031c8689018822f0674070c09f09321462063c051013e4b34756851f00aa406c22f83d9018e37ac0988f5109563eac20a81970192045c3bc93f502e6437438e8f8d080e515413583850356404a063c051013e4b3475680552036142425385472039027e02a901b00a2038480b8069259a3ab4041809f2032117c128841b1bd61afc06385090d9e1b5425284a709561c7480e8f5103623eac54f85ab1f1a023498f80c5074609bc2499012883709440709017013e406422f8051259a3ab402a901b02623d447d584ab0192045c5208173254a135429d84dc84a303840ced01700aa406c218822e813f038480b8055203644c46f58431226237ac1ee8051259a3ab407090170d7e1b5438e87a9013e121c946409f80aa406c028949909c63d4425380dd013e4072070c519092a433c967868500ba483c77385d701c20e4480f409f84a206747c6405580aa027c80a84970a31027e09f8deb013e3ab401c80c70a9615247d5901d0336106c80c846107ae11541768f8d094606fc22484850f0d112606f901900a23464223844909f205ac13581ab20260ee48068635261e0d5c93844a38e361216369924485db05cc176441b8952015204fc0510495015680b8051027e37ac2a585491f56407402a901500ba4b3424b8ead026a13b427b8f51095e2904219928d080243dc39091c3203e00b42c1809f090a2a84001816b09a2271a02acfab0a92407409f8deb019a405c216803f00ee128c367405180a23ab402a8d1907e2028a117d1311bd5014620d8f8d02fe3eac1178deb00a2405402e8527099a406c24b8ee70801133604680c702de133480b84310d7e1b4436a86dd0e3a06ec7038199203a404c2d087e12016169480644cd8a4e3b9c907441b9f5608bc6f58051202a01742d5871b0da645cc35f841b203610ec218901f202e433c2eb920e8837125c2a4928d203a04d41ed8f51202e03646804117832e0fbc25581170e2d08be028851b2029026681082772019014602880c91f550146028901b01323d4409f804502de37ac7d5819707de385438d86d3238e407c31d822f20190266291805180a23d4404c851704573e3421b86bf0daa1c740cec5ab1f5502d687584cc813301447a880dd07da05bc68c81a902fe3eac04c90170852067422a9019155a04c46f582f50d7e407436786d521a614443b9871d225e11440dd822b0be202d4825841b094a497a0cec0450a7e145a04ccfab011a01140b7819d01321b6c370876f0e3a06ec05a819b0332407480993d70b421fa480c930f0fa5067622a85712031014602884a50956405c022816f033a02642b486e0833b1154908901880a301140b7856f0ef21b842a08099202e115480c90eb09f215c47c6819d00a115c679590eb1a3205fc5a3456f82de15a638e83ef1f5515061ea8429008a346420a9457016a119c80c90211f560fbc70a871b22e618d42d3900d1f1a08f463d900a8a7f1afc06391b28a4704d480d41178ee61bdc20a8013022d1486039814a8a3b092c75642d585aa35e228dc05d2199146602e92368a2f04c46f5450d9736008a284c43123de1afa117c239047a0904805822f1fad13d63618f8c89d305cc27c84dd84d63e32268c1731f19132e0bb9153274912de09c8f50896b10dc21d8431202a407c0759016895313b490844a3870e04d47a844a18a924072170ccc10d55043e094810f05c1126e3f98b8e892706643e1449188de03cc7c7448f819a4552245d4f90bbd12162c28400890717740174481825223a218dc0f3063511fe341800e88e7144422642ed87ae115417693a1013111b67b786951ed51176043926e8837498c20d906b0b3e405222dc4fb150d11160b98ec8885f0abc15889ec8847001c481432d8252108c19694ba884704a459f8329178d105e0d987f28813177499543ffa06e468a1fec7fd03ba3e121f5cb0d0e8603121e5c0d522f50f160948962875f04a454b420b875e0f142ac83b103a219dc01791f90d06198c105833f0a8e14d496e91330899082e0e8868323f2082c2a48a9e878b0ebc2ac91f90c0e528c2c743b594fe292c4bd880d14d90ec6303917f2262163a1d7c44f07ba0fac1d7853508a10ebe3038589074b18c435b43a18b3e119c9f7439d80d2022422f918e873709cc6ea438f8cf2176434b437987360de2173c33b05cd0dee096800e845f149c11781cb06f6198c3038ee70e1615fc818837722662d347ba85f3089908be293822f06e23b9c5e2895a86f70dec0fa422f839608bc9ae8f750c3a180431e437b92b6016c1bd805725750056978865b00290b1616290d6871b16a421243878dee1dcc257846523f634021c1ce03208a10b482043798f5a0e347b3436d8852382a1b3cfc71f9a10b46e743619572059c82b42d38cce0b4a1a7c06300d2386a07ec0fd1fe107b680b8465203904a61608b9903da5034094434b92722592094c12910e907b65cc81ed003600ac1928e9526460d1e0f98339801a21d20f6cb9903da219a199cc3109b62ffa198cc0b0002270a195cae914f50c865808a6c863f2cd4531430188260c0218eca33065a27ea188cb2f13162a4458b8af114022cb418841eda81a07b443a8b9886373d042bd42ef90e2100480042eb82a22cba172c5cf059d) (ReplayFast.packedGroup 6 0x8fc80680130c76407a008c6d1228e1b3c8cd86d3019a0144783803b00c606cc3f9900b0702010480c808b26ee4b343f4893d0fc208e40b79021261e09bc806812708ba088499e8011032a48c2048c80914a61d02026d2031bd501067d5804109520372020c05100823ab406a804d022e024414590148123024c0b7811707c602447c680f9203a06840288f0701ae406c91286f10e06055427c844c812701040498eac822f010475680d5009a028407c901d2036405c06a80511e0e02447c680d702de031c0dc40f980a23c1c07c901501223e340208ead2036045c010804d089a37ac27c84370d863eaa08bc0f9202a010475680a102de3eac0288f07203602447c680d7244a1bd40db81b1022d03e60208ead1a324ddc28390a5259a02b61be8abe81230104756809102de024e95880d4812304c428980411d5a024c80e901b012203e495892cd1f5637ac17a9014812304c4285805126160104756901b1e0e2ab404880a1014a4b347a1801d004240540018165089e12244e1836f0c0a48ca048c13100823ab4049901d203602440ae8fab033602b422780d50bc209bc02694c1006a08e411281c108b2402c10f8a93033902b60288f0707a60f741f19015202e122421484a7015904c60208ead0126407480d80511e0e4344875844d202a405c1e9848908520c22049c0910a2206b42398451006200842b2912f0146068c9754041a0360144783809300823eac064817702ea40740988f8d0a22434480a8489039e03dc7a841cf8a22514464c816c82633eac0ba901d00a23c1c0bb901b01ae065408b81b1036e1bd49128131202a1c648688705164506de38d81b682eb03540288f0720363464064819b02ee06ec0ba871b202a463435c901707c6108498c92111e5643ac44d855f1216503c299851f0cbe0d7c2ea84ce832703340648deb02a7480c75640f580a23c1c0d484f51f550356028814c815347bc03b4013845e014478380410d7e1fdc36786d1047243843b986f70e06451c11a900d00263e3406b83c701ea121c16381cf22ca18d42c380511e0e035c121935d048e0a141a085f7155a064c0a94013a01a017c1c880511e0e035431a90210486483c80b80a907a6004c6c38cf0848740842e585812882429480c8243202e0f6c48c90ce84870f6405440d5a01a08e402f81dd00a23c1c10b895b26ba091c0e59333050a161c2c0834120261e9480e80d501ea090c39c874f1ee60f2c9ee8f5105aa408206ac0511e0e034c06a89211ea217dc16ac1a9036908d611c805f00a23c1c020823d201646ec4ad81cb058e3dc42c3858101ea1f0411a80d3124217da145c3dd0dbe43aa144c0511e0e129426091491ea109ae028814884a31324908418588aa06120f6c19700a23c1c06484ca81c34e947a840dda02e346406e81ed1bd6152480e80e104573ab410cc04d01460fc495841ed81ba405c0288f0700e6033409286cf0daa1dcc38e821902de05dc75680a128924b3405280210a2240549c9844f203a07b41ea8387082a3d4425281a9255e4ce4556822906de412a10cc5490376066c80e412580a21ee478340dda02e01447838f8d01ae05c40ca80dd1bd600ec06682190e361c64369870500ee055409293928433405c06e8deb019a01447838f8d032a488a06ecf8d00a2152480e854b01ba3ab40268ad5014104c60288f0702e2035c80d8131244a37ac0dcc175202906de55680511e0e1c1c90581b7201a20541448344836f014478380d7032a1c1c0aa84f9155a067481081b721d6405a0dbc195010a01a4233800a833b0a2c14b900d0226404a0bac3dd00a61cca098c0511e0e045c0668e0705e2407480a92a321a2405c27c84310d85049627c90d0822f01441dd411381a206e2070cfab0106119403480511e0e066c064817722aa06ec137871b155a45cc0d48f51095e3c4a06ec0511e0e0104041846500d2035c0d081751f5603242d58e1522aa1c6411c826f0e0a055490584f9068208642268ab52015031e35c92852449027e25384af096e406a02ac0511e0e06c40d68f511f563e340b883ee80a301440898f51013e405402a901b026237ac21b80e080a3031c80b81131ea2027c80a80552036014436a87a9022e435c25281311bd610dc27280dd203e2e6c03c80230c42291206ec09f00a2044c7a880c7202e435c27384c501ba34642d682d50005045e36780c7202e044c7a8809f202a015480d805107c60f9480c9325026204446f583731f56018c21b80cd022e407c125863b1d5a18c4806845512ba408413b8bb9036e4b4a08bc0550b961a7404f9015203601440898f51018e405c1f29325026237ac21b83e320320f9c1258ead284221c422a850d17f1044e089811724ea37aa08bc0550a41038602886bf0a39037e01f8950818f015480d809f202a10a4028824b1d5a031c80c845501be3d440988deb12ba1afc28486cf094e1dbc80e83131f5606c427440df818e406422f805104963ab404f901508aa01141ea8055203610a425592630f561dd43bc84f90ee243743d483fb0b4e13947c6802301be09ac092816a818f01441258ead081a015480d80e11ea212ac06381ed1f56045ca6a8f8c822f13fc2d540e180aa406c04f9015085201440988deb0d7e1b3c3b986b9203a514411540c780a2092c75680552036027c80a84290956)) (q (ReplayFast.packedGroup 6 0x2b4c05b8ac8816b025403b84231db1002630686070c7a1774017860d0c0e151c2a4863d0bae177404f8451075e2e6419f800f14fe4e5c29e8425016a00242cf90491f7a41b40e683b920c21fcc81d85e5150102d62eb8211003e433454f40ab815644cc86c40b1919a20a447a919f115502be057800f0d763cdc74140af8722228441c8965124e0b8c4a940aba1b2433c1f3858e81533cec04f860d0bd6003453f8965124e254c15f8946813f027c05480210cc6041430d8dc7089a082c4178b46813f02a42ac86070b1e016402e81d5013e3b84006801f0b1602c400e8115084a198c31880af2882147c5a380ab091617ca055c97b01560d5c56881648163027c05481ef0ab2181c2c7805904c600340ea826d0eda198c1f88e4f1dc2162c010928d003a045421286311b8e02ac9af820a815701dc6b840a9a19a02ac24180a8815702c4054855929ee181c31894411b8e46ec105882d051e24f42fa80ab096102c605485dd0ab253dc303866307e218c401794411b8e37cc10580c3127a02ac5a384b1081e1cbc22640ab8c0e1684417858f21a20f7449784028153027c42040a39c7e118471d409f8c7650ac2ac86071b3e1624105886b096220bc31a944081330e54a004097803a00c462985f48127165c3ea407794fe29b42098a4a80d30e8c811405583960122028d21f06d101361d7800f067e52b407e8a4a809308c486f8e2c80831104707403b82520c948d494b5079100964e38413137d005ea6780b4802700cc01081fa802314d442582970d6900267d58011202a00240cd8041203201447838013030a3ab2009c013002e0044004819b008240640288f07004a405c0c9839d007645cc02640258026005c0209019001211840cd80891a32015426082891ea243740328025017100ee00b80511e0e004480a80490012066c020901903260e748c686d300ee515c01d8dea80ab435c010805501424db46c240558c12028a026d3930272027c0704025819a0132009d01b00224054020901900a23c1c00480251f1a0224230819b002e004c6f5826b00aa13e475e816d06e2480c95d4055a03601447838041203200240089015004a3e3404484610336005c0098deb07ae3464135806905fa1eec3c2805480d306a429580411a3212942539339202e435c21283e50ac23cb45ca80e880ab111c22a822a804b035c0b884fb244a12b434d4017802e12940128deb00764ea480b403b813e0022012c011202a00ec21c8024807700440398017094a09bc02890150012015480b90d7005a031401d814480ab01447838049015601dc36780412032118420692b9070e3d44034900d0c6a165c012c025203d00ee02090190352518c07a4017815601447838011202a0124020901900aa3d4400b8deb01aa00ec80b9393015100ee13784c121ae1094520802d08724a1c80f90130b520a0c810401780aa3d440288f07002e035c01d8f8c802f01547a8917f1fae02c40558011202a00240cd8041203201447838093201609ec13e81c52026408400b925d0e3a02340458e810375024e02a8f5100d240341378011202a00240288f07011e024c8108283202606bc3fa9017012e031c09c901a812f0144783816f02ee1b2c756409380824064004846100a23c1c0da81a91f1a05c422d406984ea09c413b901320164084047925c80ab014478393a500aa37ac0f6815280ab437436a8124804b18ec3188098802301440089131028900468988deb004a3e34031801100824064004846103360224247803b8352023413780c4804b37ac0288f070082406400484fb100d00460288f0702de05dc9668eac8013407425080412032002422f901708c6408413581b10992435c1c68031203e2e6c097400980124084250901b002212d46f5802522624052012c0092042128480d8011096a37ac80e8429086a405c80f9203071a3ab425284c903da3d42008c009204200448098199203a010480c808900a23c1c0348deb007603344a880930daa09ec38e8055004901a600490210022404c250901d00a2037c034809704f60374012406989424074034901700ca3d44264901b00a23c1c95190d7202a127c244890481bf4074250805101920344756900d011606d406ec1b10291025e00490210022404c0cc8041203202243e1871702a606640288f0702ee044c31a900c8127018c04b400981263ab40288f0702ee032400490150022404c141819909424074020901901120524951901700d2455204bd13912a1024e0049015203a34649bb92cd06fa182486940098022404c14181990942406c0209019011201447838489002637ac049800902a6115417940938082406404484a12036004480981990506004c6f580511e0e480c75680c908aa1e04373401380c610dc066913901bd00462508051029a014478384a12036004480a8489203a010480c801320421bbc3f48ead011a115417980d71f19004e0288f0700224054024901d03661fcc8058041203209f400987e1011a022c7c6818705f23ab440784550e45004e0209019201617940288f071a3240348bf8fd7038a1b8c1154011845e40740d987f32016128480d8041203202240288f07019a004421884b5202e408496792a304fa12945b08f50802303340288f07007640740d987f32016254436886dd00223ab40bb80970b4a) (ReplayFast.packedGroup 6 0x444c331837303e60dd42074025805213cc3038049222615740a0802506e6014a012c029028204d4331865b09e60124949855709da055c04f81e10a9e00940c5800e804b00a40a080f109e6181c88981dd09da13dc26c809f14fe2dbc01282c700ae01646238c4d185e231c18f844320d90166163848d0f321e4c3ce878f1f061d5416881290b6609fc3628b8080af0cb44a18c0a804b00a427984f714fe181c889808d005213cc27684f7013e181c331854b0d560b745008b2f162e2c84594844307e6104c8444001805213cc303804922260774331865b2526155c2768157013e07842ae855b0a9e4bf427b84d900a2002402b8059006a1c4c0078a7f03b601a40468f4300020cc44e889c91382009422183f3211102360178b0e80d301a46058c1d137e2f1c2488b5e80d33d0c0008331138226744e383f300bf0ab416b40598aae055c0f0865b0722017c0078119025209643fe874d005e207c00781290722023c16380590fd60b4487188d51049017e0458917000220e202cc08b015d015e32d8607222615742ad92fd06e6015c01a950f1d2a4eb43ab405781de04ec029d41d03e5012602480530c0e164402d801b00121ad4028860700ae0f041e1814524ba18f202bc6070052198c2074049813e014401484f70cb6157400e80530c0e16440f881ef00b6155c18c801b00ae016402f804909da198c034837f081d01a6028836900d22064857405f9d7a05ac0a2836106aa0dac61f40598012181c331805e80a7007400d855b005213cc00486070cc64a3402c805300bf40c45cb81870d32304a029c02909ee017c02c855b09e64a3400e84ed0012027c30386630a961aac0f0860725fa014c7ca838880a700342ab8157076900a6303802900aa194c34b86070052015400480210aae4364765854d0a4a149c0288053001a485c966928d028e3af41da40538c0e00a4004854d0d52014c00d805100b6051c0a6886d067e0c0c79a40559f4a162a029c0210036007c0f880fb273a162a014d4590c0e00a42c480090a9a1494889852700a2198c0178403238607cc3908147029a015419f830b05fe475a014c0510012153429385250c0e444c050865b0ca6156c2ae86970aae43642c0883500a61aa404f8a4b0d2e02840148147011a0dcc090408d83e6015419f83030d69015674a942924ba23e2014c31905b61f940998d79005221b419f832307463b4c0f2826880a720ec0a6814b155600d46bc8ebd122e20ac1b9848100a9014600486070cc601448bf858b242e196c329805309724a4a02acf99088a3f02028c63100120ec432986b08013023402a8051005e14e404985d7084a002404f86630a8e2e6431892dd001e0cfc54b807720e9024e02a808d0c0e14f43ef85eb0c790156204808d0a7a17ac02a802f012e024c29c808d0012027c22880a90c5641dc5cc833e815314ac00480550d2229fc054855514ae036c53a40a9813e01545404097812600bc1d74093811a14f405580930bd60b7a049c631012e02d404685391672027c29580090156500c3318607172e0dcc02a85dd06221a4453f87350a8e14f44948093079e15240588555064a14b40958071028e0fb407880b901520ffa04bc08d0a722ce41b986630c0e2e5c29e863112521acc2a48653012e0ec440883e881633dd405840b58cc6181c5cb80a480ab151c006808d016e02ec303809f00aa1a4405a40bb813e02ea05bc09f016e02ee007808d173102de2eb800d011a027c303866327763dd405ac53d015602c62f580b68153086c55d8981159a05449f340939876319c5db89d115a602540a88e92811b14e4047808d013e024c054910d054a36dc7c0938e81530144017801b00560d1c028802f075e024c348852b013e02a419c95051ade077405840a9805e1a4429580a906de031a054c6630c0e434a049c0bb00a200bc01586910036002429580a90d5e07740f980b50c6a23e41d78dfb0722023c046809f2a0a024c31880c3017a229c45688b509be2c42061c3910ea21d543ee880504b2058443786bb0aaa546c2f340bda3424e2a05ac0bb00a200bc015801b0a5602a40f986af11f237ec33183af03ba1ab405e8691041e0e4404f860709b215143558093001e09643fe8c450e9a1ebc15582cb0169002600480518bba541a004c0090c1a023c046809f018601449848397001e21d2061c0090186183406a94871ff103560048539005e030c348852b0c0e198c74a83af21a6031e12b800d0125030e00485390d22006c015860d0a56027c30386630c7a17742a3923d005e0ce40ee81f31ade02c61ba837d005e0ebc049800f27c60e0435d80b0816b280445888b5273622e2049c02d21ae022c046895f12a6251c48b88bf0eda238c23884131d1a2422004c60d001202d406189590c7614f48f185390d2200bc5cc8a7f084a0ebc19f8092818702ac00440b58156027c5cc800e815714f43d140098c1a027c30386630c7a175c2a38009277602fc05580c3001902ae04f860d0c0e18f400485d7016a198c2a393bb017e02ac061cf750a7a02de5cc89290532031205ac32509760f3a055c6070c1a18f42eb800906e6151c05f80ab0bba122c0528549013e4e5c29e80c5016a0e7c35983ed102d02d629580b5138227444e380b7139102e65db8ba1175202dc5d640b594ea11442958a57016a))) (q (q (ReplayFast.packedGroup 6 0x4c01c809703c6028c028806501920d0c02a904e81473edc1a18e9a812f2aec7078ace809b14d4029884b0caa51e428f85150c96182c7b38181262a3a8405185f304320132046c5350d6e182c029884b0caa51e499a81ab0a3e1454329808d02ca00c404b80a38a3e14d432a85151c463a8204bc6a70bf2113a046c5350d6e212c32a94790356147c28a83a9155901de28f853500a60824046807700221bca03bc8310a6a147c32a86770a2a00bc04b844e802314d435a801100ed025e2798110811b20c409f85350a3e023432a86770d021a0c28a9479290205fc7508097214a113c000804c813f3a142f5404d805e014c30480130099025e02985f2812735442168d48811b004429a86b500d201de0d582bc80d3014c2f986f280b300bc19f4055834a119425789452435014e41884f31d0a014c49485351362147c710802f0c960e2c8fc800880a73a1429a837510d900a673d8f050ed5002629a854d0a6a4ee431684f70002177c2db800925ba07d400194ad05dd0026200800f075e0cfc1a440018cc6181c04f8001160600a400485dd0a6a00bc74286f90c5a0d6c31883b108f61bcc35b933906aa06ac25d93cb215d01467688ed70b3e3aba01cd029213a167c84640098012000428f8607007214d428a40098c0e3b74004403988ea4bf2014c607000203fc04f88970cc62c0c1bb814f2062147c29a8e850d3215ca004c09f089d00060008009005200e449483a48073027c01c80528053027c029802900730164007402980a600340f38029013e00042ee802f14020024034805503ba172c9d683a5283a285476983250cde3dcc0288ffa80530154029800d0002002404f8069005201440e586311da61ada014c0010bba00bc02980290bae172c00480770cd600e446e8129275a2bfc100844a80ef027c004800100a601a42ee802f00aa00340ee80290b961aec01c807702524eb434987fd0e9a1ebc0468af515f62bdc26b91dc811b46841008b8680ef027c004800100a601a4007938f09760e92034cf37001e500c1cb86330d6d00e600085d700aa25e400085d700a600340ee85dd005e0154014897300b201a42aa89690072104c04f8053001e015400681dd0002172c03b8325283a07ac4ba40778cd6138434987eb00ee267c48f89c480ef1ff43ca87fb08de0bdc7c183f3132501a64db89bb130e2644237810680b3000400486831e4d015602980010bae1774004809f0a4e122c23f8f2680a700042ee85d7007201dc024800080a300042ee802f00a2002430384d90a9a18c431d86a90d621adc8da8c170d0624a419f89e6809318c48da40398072012400085d7236a1092024c631000100e60008009013e00e4228863100a500e600086310002177401c809f08a218ec024890320a9012604f8451007200042ee80090092240c85040498092018c02880010c76011404f84510052177401c85cb00aa240c851827714c621cc5258a5707e610f46eb404980a2000431d8045013e114401c80290bba172c0048dcb1c7e390c71d8e0d00aa09dc558875b011238fc61d896118ce31348aa84fb07e610f40b78db5299a18ac75e84d909a9011602c8dcb01a2383201cc0010012011402486310c76014c01c8059819e03347dc405380a6118423490a280a7428423190ac8073198c006804900d2000431d804500c6175c004803900a63f3c8179059226a420c0cc83b914a61c5c0df40398cc600340248069008a002400085850c6218ec01c803f013e016405980551f9e41641868199032e0a8483890831eda0ecc181800e80d3020c04480851db23e847a194b90306098202cc29b154e0a0482e40558c0e198c0cd81a1034e06947bf8fc31e7e03947b190311d79014e004800d0002161402280490c6218ec01c85d700a64dbc1d68daa80a700fc8158faf201e40cc044819b04ee2a9a01cc063211242348278fc52122022423080d1033609dc969848f0e2e05bc0df8f4307720ef4768907d20c600e48db829b2049012604f8450808b027c22880010c760144706800d00a238ec6e580d10092022400480a31c7e066c00085851c5e00a42eb85dd013e181c33186310a96103c7218277008a05bc24580ff22aa3c9c00783af069e0c2ca65404583363d0c6bb8045030a0bb46c78db500b60b7470f404980a2372c0048e3f033600042c28e2f005215342938f431aee01140c282ed1b1e36d402d8ebd1c3e0b6c0a54029801212e2012c9d11392110c4e04001805213dc0178029000213cc30386530b12470c02a802500a613dc341833e804b0004341809f005213cc30380010ca6162c2c490f700aa100c012800f238613dc0288663005e07cc1d783f11af225ec0a28ebd1e860be2012c37300910006303802909e600042c480552386014c0124049a83a44ca012c6070002162401484f300aa100c01690f72386162c01282d30052181c0008025009213cc97e84f70cc6197c17d833e8093002435a402580121ad430380010b1200a427980550806162c97e84ed09ee00bc87b80510cc600946bc80490289015e35a804981ce197a012c02d0012181c33190310d32522a000c02909e6181c2ae8049222600042938bfb01fe07ca000c02909ee00bc2ab855d0c0e0c64014804900a200940008ebd028a014c32d84f700120cfc62281ab1e6e05a2029c4f30c0e) (ReplayFast.packedGroup 6 0x15442aa8c68804f1a0429c8027250501f6000807c819b13cc868932480fb03341ba82c1023e01f2066c0cd05820872066c2c100a503266da81731aed02d660b94b30143007c05080b4818f480c2dc40c38d7628ba05fc03f1da1027e05f86bb173604a406183ad013e1a4c12c866d277223c455940c3860a11f205fcb9b02520b0418a853728d2047400686930c8219b43358bf7158e316400092e7163102467d18f9d085a36e2009c013012102f600983a0807b004c01e40bb80264552005c013001502e60098aa68163004c8ad40a78026096a044c013129d021e0098e40810b004c3bb408380261bb203bc013101501c69598e0c809300042ef402f858227ec041804901120b0401789b9010a00442e78087265e1f3c3aa8071064a4b14507407180223eb421282c1005e26e42b581f5010a107c33b8a651186104c7f9807700e10226a0b80830d2a218a043c02f13c5020e160802f1372508c1928011010a173c7d6883f01061f3c3aa856b03ea0b2c1558087200a104c2778a64810f19dc3308da2810b3eb453840839dee29ca035c1ab035a3882017c56b005e01ac27b853d098501ae33b82c10cc213dc42d887d07e25034a2c80490c7618c43d687f300d6098c901824b01422dec002406b9b5a45fc6bc8819028d00be3048011058219842f48563278a021420e833711864d2c192863b0c621eb47b390d30a8e0154297836f005e1fcc002824b04c6077404187cf0eaa01ac4fd40858a7a12f2041cacb01060fd461a4083a6ae2b2c63140818d762bea035cf730ad901a611e82411fc100d619583f7063d005658b898b012a2a42009c0130d7600044328013006a01e4034885101020214043812d002a04a41608db7275a280474e88df06d6067a01ac851002600d405840698002004c4288069025a2192034c1dd001221440428089010e0cbc0358069116e36dc9d683150c1a14ac50093df260d01ae000800910a202140448087129236dc9d683150a6e18342958955069a15549ef85ee80d3077c4289469107900d618a812c802b3bdc20592e28027004c00a883c802721cc0418087006a1c44395800110ca2474122884303ba004a01ac035010a020c034885f25de0b044214069806a01a404280830012030a009c4f7067610fc3548012806b01a440d401590e60b04004866100d2021404480a7002a149427888c30a0a1534192852b00d61edc28088b711b202e401a406b8582029c00a88730cc21494282800900d201ac04287150ec602fc05d87910e02503445140bb810a020c0618822802b21cc0048069010a022404380bb0e1e1c44386874f0fba44443ac80c725b6140428180bd0a56190c23887911ece24ac469860d09d600542f78934818f21cc160800900d201ac41988f3116e24b40798e73281a231205dc2c1001201a40428083018e02ec41988b725de24b2063c06900d60214041882711524bbc47540bb80d2206c43984f70102021404480bb25b61404281852b08d611c49a18e210a8624aa05dc873281a217c3db87630582002443980850106021c97788a3216e229445780bb0f061fc2061c17b017303c405c40bf91521e4446540bd858222ca05dc001117502e629284f30c2649ac96690d10a9a1cf4187406990e6198403580850112021c29380b906fa038c05d826104aa02f47c8817d06fa0b9c03440bda90a02fa05dd4850176185444680bd08a2223205fc00908a102ee27b85270a9a020c04480bb061e0df40718253049a3afc11c80bf1d9a05bc0448083037a3a7a05fc66104060a3c99a835d0cfa075a05dc37d0a4e0634a4280bb02be114205dd485017602f6288932c81773b54788912e81730b0442184f700d2020c04383710a1e249405d80bd11a6233c46b84db017219e41c7869711b6172c1fb873e817b020c04387910ebe1cac48e80b081770214044888910f21e443b087b525b6002444940b986e2233c46b808501060d3421284131db606047d140b180022192035c41f10e501a605380e2806b4bcc3c8401788f211d423b80b100d200d200ac2290c0a1a0439382050bf60eac357806b002e005205bc2eb15e102d68df826c816300cc3028567016102ce04788468163089c42340ab819e09cc873839a815332cc35540a39222166421b84312049018603090a9213210b4725406180c242442188e3880c310a421b8e42801b0184051800d09be02a429280bf024502a60588100801b02ac1bd80a9001a299a054c0a301520dd403080b1919202be00081f48157058c05140a981463bc403080a309b21494638852d0cca1aac4de80a910920b0c3048928815312e405584bb0799028e007809f813e1aec183409f89be0042030d4e5000201840b1837a813b280403c8ef6812f4acc562408d8b6236aa03bc4db021901c6094832680d30df404e406580122d9a02ac00906c9014e08783c480a304a456d403d807a2a9a026c08f04cd00e639a80ec805f050c0384013a70e13dca06854d153e43344de801d036204ba008c001024500260048535277100262e1851f002601dc9cc802f00a617cc034815b0022192c0044013813e000429a86b700a6212c32a9479035601dc04694090d920a4c137860b269205749cc9335236a4ce428f85152902194c7b3802f09f2048c02687bd0d4e0df42fc800f14fe4294220844f10e2)) (q (ReplayFast.packedGroup 6 0x4bc069809300e2011c21b84311f8a3c5c7fe8d731f35011e0238dcb1b1e36d4717848902e225ca023c067085237f47188dc91b1a377c6d981c707b2117c0688047032a02c2038c07125660db2049c09106ce0e0c5ce877b038e065406883b911820a5c03080bd1e3e1d9471e408d811a0efc14e408d832e06547974089833207a2043c6a503a502069d192c88017002c5514079801602b202bc00b00ad01be00582c480db002c0fb406380160d8a02ec00b03b1014e00592b680a3002c581404f80160fc201ec00b291500ee005949a806f002c8184035801641e2017c00b081d00ae0058260803f002c869401980161aaa009c07d0d7628d2007c019005e004c476801f0032004c0088001188613dc492932d221e003c2958c5f186619d426d8300803f007ca068019802629d4476805e802700045378013005e29d2009c05f0582004c18e80190046027c5cd87fd00060774040874d0f8e171c16580f10c8a081c309401f80022dd200cc6bb002600045f4401380fa107c53a400f8002313a006c1c9001e000c084805f03ea186c3028009076e093c2fd400b80de002c09e80130022003400c90cd026e480c01b801f1a16325c6648cad19ea032c061817701ed007e351806f001604f400c869f24061a840c8801304da198c3308667000652b2006c00b001a04e400c800b0022003409b86650cc634e42dd803501250036005917f0022002c00c86a10cc61a8c34f866724064334898826d003e013c01d8143001a344c651802b1a0500ee34f80190d4609b433186610cce00f40948053075e014450b8a7b295a00ec036403d8d3e0064351826d0d42198c3338d0d0152326c67d802b832253b2006c00b02860032009d17f0015003609e8cbc8017002c33186610cce00440318079086e10ec009803d005606c426492a32496094486b91ed00ba185c01980310042346c960800d025e343c5018a7b05d2077c0554013802601e201ec063002201e421d843709b2198c332802b080218c402e8cd51a9633fc0678197007a109490890d723da164c6a18033028e052c68d92cb08c6029c687403d80c6004403c84370cc619942008cd5001633fc0cb805d087600ac3188d4b04ee033c26c864b094a14cc2698d4308c60224043803d1a360ba40468d0e80c7198c33280dd00c6024e2008d4480e7017c49d40138022198c33284010026018e2a4800a80270a5421b84311a81002ea6f86630cca1004037809300f20374005801308d211846a582131a85004e67f800b003234ac03180731a9618c46a48391002634fc14b80c5035633bc2c68d4309f6201c0a08cb680e7066c00c8d2b019e198c3338277007a343c15c950c801733fc0cd80191a56004403180731a8218c42328d4b001645cc09d8cd5095e05047898cb6812701bc03c80b919ba024c09d8d588127004403c86630cca10dc04940b99a0a065c00c8d2f01c235743188d5f04ee033c00886610cce54746a3803f085a02e41508d4f08c60ecc6aa93192422046c2c984a51a3e48e466740e18022198c33284390125037e02f8c4080df01bc331866508020c5c699406f80321a8c1e8806e8187136c0c740358cc6198433286670069024e2008d4680f3199433086630802036c641405d803231f421b8d2a80571a84351869f0022038496791df094a01740c782e0803318d4015801129b6198c33086670032177c2db8c8d1ac244c48668d49003e008412e84271a4235442cf842914fe356c02981431a79006631d802b29b6198c326864b0cc21a7c33385c11f9248442fb8093191a01e400c81f5295a31da049d0cd00420832015c0930056536c326864b0c76435c2128033003218d42e082872352030c15440938c7600443318665080201ce03980df0125038621d84371a91037e06f825f1909037e21584331905037633186610cca036e02f887080571a8c3288f1b0116006c047802b1c263fe43ab83350036023c015808b1c261a8c3288f1b1ff21d5c09483910c7634f2061c6a3121d01be3308667075d017e061800900fa00a4000805f013e200c3ee80db0d7601bc9848f01119a23dc43f88e7271a23d206dc3ad161a0004160837d023e031202fc00900bd035e29e849a81ab00ac00d94f703f502be16080ae81870b04000806f2a32000a037cb99001200a402fc0d703a2186c358853d0fe61e5a014c00101aa01f402f867f05822bfc02f80d501b601f416080c30d0219a4091806f1836291c0148b010b29036e2e8812281ab017c061867705822c5c0008677058219fc53f868116522ccc0148b0e80bf000402f80d501861a0c33f86810c960374551800303ba036a06ec00100be01f406186830cfe1a0416086bb1de6036e35d807d01b603745a08b45130a2d2a06ec6bb06520ab47aa83990ea62f4415b8a6881b701f40048bcf17d22d247aa87530f36131c091405f800219dc00486810cfe035430086530c3617dca4086830d0e42d406d8b6f14fe030c09188710802104c81290fb212216743c98f8300be00a45b140db8cee1a0453640d58d06035c000812301b619dc33f8a7f01aa00243408b6f018619a443880dd00bf2df402f8c5681b719dc34180d70cfe29fc000868101b6030a06ec5cf17be0ab450a82cf16e5036e1608b29166628041728b0e81af01f400740c38cee298c03e80c281ab) (q (ReplayFast.packedGroup 6 0x15439d803080ff0b040058553001e00942b5848708de01cc03b805f00b6004403f80db05ca0b3c73d890d010e1e6c0ef82cd07d64d64011407388860fe496480110f12383c888808723e24a3a012c08d002215ac1608009022a46d418293c5001e002c306808700e6173c63a885500ca017c486831b09b21274012408d822a00e600581dd002215ac1608009236a0c149e2800f0c1a021c2e7803900e631d402f81df00c100e60088305010e173c8da860d0012003c9e286810a724a0c005856b0c121c9c02780370072114403984011e32227410b863304c901463b5801080933efc7cb403780920eac304803706de0a8c13c8c16809300041b782c10756047c3ef402f91f2013c1ba8e95054e182460b828f250e00bc0508392805f0dd4304804f011e014411b8373005e023402481470c2e0444226408f8c120dd4028800f009e08dc008800100063a541539429182e036c2008291018a0f3404c80c1082e02d47728619010e173c44e408da2fe031a001c00314f5006e001801a802b000c00a408b8006295a044c003016d00960018024810f000c53f4085800652b2041c003069501fe001833280fb000c5b7407b80061db203cc00312ad01de001892680eb000c45f4071800620e2037c003128d01ae0018ba880d3000c594406780062e32032c003185d018e0018b6280c3000c55d405f80062c5a02dc0031861015e0018bd280ab000c4e0404d80062602025c00315e1011e0018ae4808b000c590404380062db201fc003158500f60018aa88067000c450403180062e82016c003167900ae0018ba4804f000c471402380062a62010c003135d007e0018ac88033000c4c540178006271a009c0031339003600189c28017000c54040078c0a089430e85fa8007000c00080128007006400181290015000e00680071736027c3fe87c7002e007c00140178032182400c929d00bd001e02f800708ea11dc32c801906f6008c30280b3002d001e00c800b00be00840018103004e017c0108003000e027c3fe87c7173652fc1f693b10569009e02f8021000614a403c8018800f001c010c00d1736027c3fe87c7003f077416c400d8d76017c00c82c100fa2bd42b1800d003e2e12006c0190ad6158c006401f8046000c1fe809e80170dec0058022803301f400c809b00bd006600c82c106fe008c04f87fd0e9a1f1c5cd81290006077477b85750c8a0b2c50081ff00bd006600c80030582007c00c802301aa2e6200fc2c10032008c04f87fd0e9a1f1c5cd812900060774208809c8033007c1b886bb0a4e28bc5f78018803f121c02f401d819a0b2200dce710d6a1acc53f852b0c1a2d5a002c4f70cee0b04a0c90d528b2006ca0b801d003e00cc016803100420f7c1f08027226200ac29385250a8e339402b80048057006ca0b801f005a0b0433b8c730079007e25f801b003e0004200401f80363d9c29e87ad236a5164a0c802b0cee0b04292809b0a5e007c2be858300320dfc1a8806308ad007e00d93d3003646d47b3853d0a5e115a00ec01b28b203ac1ed80671ecd006ea2c801b0c621eb200dd459003618c48da910f0849006e261853d0fe60044a2c863b0086006c00e85470566004400d86af00c214e429594590c76010c00e801f012e50342e5802b0012003c16083a90526028c4eb89d513c210bc2388675007e00044f280451c5e37f45b8859f0fcd011600883f513b900fe33a80cf008a10dc216803f0706400c25980750f421b3c20c919b0bc64cf2022c0cf009a015403d86d70e9201fa00fc01b012e010ca2c90d5283219dc00f80470a9a035c022804b009a08ec02acffd08623ffa026d03d08620e0a025c045086e10b41c1823b2005011602580450476380c2148dfe8097377c11d8dfc803f025c00f804b1bbe09046ba404b808a09046bd84291aed01166f084291bc9007e00f8437085a0564801401f912210c47fe82411da1007604b808f01160134a308d6b086210dc0348ed080374354a2c9419005619dc16090cd027a480c00d801d008a061c31886370f5a3d9c49e801f11fa0dfa022c0090cee01aca6180651412059a021c0af0057011427b941921aa5164021808b008e00aa021c05500de46d47b387ad0366011427b90d528b20b040008dad0a620ae403380090c7646dc0258453080a004404b804300b6051a021cde90022028c03082811b5a08e40fc81c10396013c0b38071053e1d14369919700ea491402180be80e337a414094cb100201c403b808301761efca1680c880ef118c2338e3a80e337046e685bf1b9501be27b84be80cf14e486b404ba2fe011602284f70c765162022c677008a098c04380d70465011627b945921aa50640228189008f149c95886770582092c2a386b51ece49740858004808b13dc0278189001219dc2a6853d018a011c0228010808f0dbc3084045a59a50340c4833d058219dc2a6806f28b250641bc80090b8a480c29e85cb21aa08e40519449093603140238133008a02441b38383032a071c3bd826f01a20224460829700c202f42368e3d213e400c2318076808b09bc038808d100201142148e311b9236cc6d2845f01a203642558084808b2004038826f00ce01146e58dff1b6a38ec6f08da71c5e02240e380d907ae2a7402580b1052e118c030408d886e10c40468fc4808f09bc0048613028e) (ReplayFast.packedGroup 5 0x140458009000a003401480010c02186c003822303a217ec0178397007500060068029000a0004004800f0016110c008807d00061ac429584fd0f661e3c06d92c880070014004800f0016110c00080030c1a187c39b8013010d0046002800b0002000c18291b5002200e4043860d0b9e2152006c009001e00140008003001a183430f861b010e002c221873700271f6c3e48050801b004c00b860109e600140058001000600240068014802f004c304828d002618040008011000a19fc0438009001e002c2218e0f0005004e00480050002000c25880130016001c1ba836b00ba1b3400b4013800a178400c802f00250066004800f000a0004001801107ea0b04042808126ad004e004800f000a002c22193c50a4a000400182c10ac600c401a801908a21714008801307ea0b347ae83af0092009c02c4019800a19fc009c0870002000c7078010800f000400186010c36004c12481c3000e005e04386530bee010400840138c3604540048001058201b400980290d6601743cb83a906b208b415d821500a6021c1d781f5010a016450840138c36180400484b100261acc1a9805c80271804004861b04460072003c0090f0609240038884801b000400180250012003c2a98073001a004c00b802900fa006c00c80370055005e009800d0002000c01280090bc2003c03980550aa6149401a802c802700340b780010006009400485e1001e01cc02a84430aa60b04009802d014a114400b801f0066008c01e84710cea3e3c0788c80802f00040ef80951225004e000800300fa037c517804311de00fa006c0010006009400485e1001e01cc02a8553002601f406f8a2f00860034477804f007d004e0008003004a00242f0800f00e601542a9803111da008400b80131eca0132018c07b076d00b6160802d14620c84035817918120062016c44308e20064033802d055a19d4a7e8f8f25221834078852b0e8e35a200cc2af02a242fc3d887b70fc61d8c33490e50702006a00ac02500fe003c018805500160b042a98045008e01a433a847111da006400a804b01120ac48844015804a002c007807f0062110c02a82c1008a23b42928451006a029400a8059075e3b1a02ac00f00aa009e160800b173201d4013806e80ab2c341d686830016003c2218055003611c403780c480ab15ac1d38057001a149402a40578d06114458683ad0582013c06281fd00f2020ca8c8fe280ab0eb403882b2804f1a0c238801b0702154c01382af0efe49644704027874e009c5cc40318016154c012807700ca015c02d852500622e64031403188e20b0402f932911de1d740308563006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33045 : (runProg 6 (evenMask 217) (s33045,get4 s33045 0) p33045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h100 h104 h112 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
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
  have good : Claims4 f s33045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7544,(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R Z5084 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5663 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6823,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z194,(R Z4208 u100 100),Z7778,Z194⟩,⟨(R u7 Z1148 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6919,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4470 u100 100) u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1372,Z5348,Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6322 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,(R Z7076 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z686,Z4935,Z686,Z686⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨Z2596,Z6731,Z2596,Z2596⟩,⟨Z3656,(R Z7301 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4064,Z7596,(R u65 Z23 65)⟩,⟨Z1047,(R (R Z5107 u20 20) u84 84),Z1047,Z1047⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5694 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2858 120),Z6846,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4248,Z7820,(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5238,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6942 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4535 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,Z5380,Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z6442,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7155,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),Z4973,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),(R Z5540 u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2634,Z6753,Z2634,Z2634⟩,⟨Z3718,Z7377,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4126 u20 20) u84 84),Z7663,(R u1 Z40 1)⟩,⟨Z1088,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1088,Z1088⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6867,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4318,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z5273,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z588 76),Z4608,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,(R Z5432 u102 102),Z1447,Z1447⟩,⟨(R u127 Z2443 127),Z6602,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3545,(R Z7198 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z5010 u102 102),Z811,Z811⟩,⟨Z1633,(R Z5592 u100 100),Z1633,Z1633⟩,⟨Z2661,(R Z6781 u80 80),Z2661,Z2661⟩,⟨Z3757,(R Z7451 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4154 u20 20) u84 84),Z7734,Z88⟩,⟨Z1121,(R (R Z5153 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4408,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5321,Z1337,Z1337⟩,⟨Z2256,Z6230,Z2256,Z2256⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨Z641,Z4713,Z641,Z641⟩,⟨(R Z1495 u125 125),(R Z5454 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2547 121),Z6710,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5064 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5617,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6799,Z2719,Z2719⟩,⟨Z3809,Z7505,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,Z7563,(R u1 Z9 1)⟩,⟨Z956,(R (R (R Z5090 u20 20) u84 84) u100 100),Z956,Z956⟩,⟨(R Z1763 u102 102),(R Z5668 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6830,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,Z7797,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5197 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z6923,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4480 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1376,(R Z5355 u100 100),Z1376,Z1376⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨Z3446,Z7099,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),Z4946,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1574,Z5512,Z1574,Z1574⟩,⟨Z2607,Z6735,Z2607,Z2607⟩,⟨Z3671,Z7309,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,Z7609,(R u65 Z28 65)⟩,⟨Z1058,(R (R Z5113 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1820,(R Z5703 u100 100),Z1820,Z1820⟩,⟨(R u127 Z2869 127),Z6850,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4263,Z7829,(R u7 Z304 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5245,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z6955,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4554,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1398,Z5388,Z1398,Z1398⟩,⟨(R u126 Z2393 126),Z6486,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z7172,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4985,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1594 127),Z5557,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2645,Z6760,Z2645,Z2645⟩,⟨Z3729,(R Z7405 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4132 u20 20) u84 84),Z7690,(R u1 Z44 1)⟩,⟨Z1104,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1104,Z1104⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6879,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4356,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1302,Z5283,Z1302,Z1302⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4627,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6622,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1654 u128 128),(R Z5598 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,(R Z6785 u80 80),Z2665,Z2665⟩,⟨Z3778,(R Z7465 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4170 u20 20) u84 84),Z7746,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R (R Z5160 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4430,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5328 u100 100),Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z6246,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3385,Z7056,Z3385,Z3385⟩⟩,⟨⟨Z649,(R (R Z4905 u20 20) u84 84),Z649,Z649⟩,⟨(R Z1499 u125 125),Z5468,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2556,(R Z6716 u80 80),Z2556,Z2556⟩,⟨Z3610,Z7270,Z3610,Z3610⟩⟩,⟨⟨Z899,(R (R Z5069 u20 20) u84 84),Z899,Z899⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6807,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,Z7515,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3903 u20 20) u84 84),Z7584,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5096 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1771,(R Z5675 u100 100),Z1771,Z1771⟩,⟨(R Z2848 u56 56),Z6835,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4222,Z7802,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5206,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6030,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),Z6928,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z491,(R Z4498 u100 100),Z491,Z491⟩,⟨Z1381,(R Z5363 u102 102),Z1381,Z1381⟩,⟨Z2336,Z6374,Z2336,Z2336⟩,⟨Z3455,Z7130,Z3455,Z3455⟩⟩,⟨⟨(R Z704 u80 80),(R Z4954 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1580,(R Z5522 u100 100),Z1580,Z1580⟩,⟨Z2612,Z6744,Z2612,Z2612⟩,⟨Z3677,Z7337,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,Z7616,(R u65 Z32 65)⟩,⟨Z1072,(R (R Z5118 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1827,(R Z5723 u102 102),Z1827,Z1827⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6857,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4272 u102 102),Z7838,(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),(R Z5250 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,Z6122,Z2208,Z2208⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6967,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4571,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1423 76),Z5403,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6534,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3519,Z7184,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4991 u100 100) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z5573,Z1600,Z1600⟩,⟨Z2649,(R Z6764 u80 80),Z2649,Z2649⟩,⟨Z3737,(R Z7419 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4139 u20 20) u84 84),Z7708,(R u65 Z64 65)⟩,⟨Z1108,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1108,Z1108⟩,⟨(R (R Z1921 u102 102) u103 103),Z5791,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4376 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5305,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3352,Z7009,Z3352,Z3352⟩⟩,⟨⟨Z609,Z4642,Z609,Z609⟩,⟨Z1474,(R (R Z5443 u100 100) u102 102),Z1474,Z1474⟩,⟨(R u57 Z2509 57),Z6646,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7217,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5603 u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2674,(R Z6790 u80 80),Z2674,Z2674⟩,⟨Z3789,(R Z7472 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4182 u20 20) u84 84),Z7751,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4436,Z440,Z440⟩,⟨Z1349,Z5338,Z1349,Z1349⟩,⟨(R u112 Z2280 112),Z6278,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,Z7061,Z3412,Z3412⟩⟩,⟨⟨Z653,(R (R (R Z4910 u20 20) u84 84) u102 102),Z653,Z653⟩,⟨(R u126 Z1536 126),Z5476,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z6720,Z2576,Z2576⟩,⟨Z3633,Z7288,Z3633,Z3633⟩⟩,⟨⟨Z910,(R (R Z5075 u20 20) u84 84),Z910,Z910⟩,⟨Z1714,Z5648,Z1714,Z1714⟩,⟨Z2748,Z6811,Z2748,Z2748⟩,⟨Z3837,Z7523,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4050 u20 20) u84 84),Z7591,(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5102 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1789,(R Z5682 u100 100),Z1789,Z1789⟩,⟨(R u120 Z2852 120),Z6840,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z269,Z4232,Z7814,Z269⟩,⟨Z1177,Z5220,Z1177,Z1177⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R Z3119 u128 128),(R Z6937 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4514 u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1388,Z5373,Z1388,Z1388⟩,⟨(R Z2345 u125 125),Z6410,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,Z7148,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R Z5527 u100 100),Z1584,Z1584⟩,⟨Z2620,Z6748,Z2620,Z2620⟩,⟨Z3712,Z7360,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,Z7641,(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5123 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1834,(R Z5745 u102 102),Z1834,Z1834⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6862,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4284,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5258 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6142,Z2217,Z2217⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6980,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4584,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1432 76),(R Z5419 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6554,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3530,(R Z7191 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u12 12),(R Z4996 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,(R (R Z5587 u100 100) u102 102),Z1614,Z1614⟩,⟨Z2657,Z6775,Z2657,Z2657⟩,⟨Z3750,(R Z7437 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4146 u20 20) u84 84) u102 102),Z7715,(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5148 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5807,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R Z5316 u102 102),Z1326,Z1326⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩,⟨⟨Z628,Z4695,Z628,Z628⟩,⟨Z1484,(R Z5448 u100 100),Z1484,Z1484⟩,⟨(R u121 Z2538 121),Z6690,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5060 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6794,Z2694,Z2694⟩,⟨Z3803,Z7493,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4199,Z7764,(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z6906,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4451,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1364,Z5343,Z1364,Z1364⟩,⟨Z2295,(R Z6302 u80 80),Z2295,Z2295⟩,⟨Z3424,(R Z7072 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4916 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5486,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6725,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z7297 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5079 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1729,(R (R Z5657 u100 100) u102 102),Z1729,Z1729⟩,⟨(R Z2767 u125 125),Z6817,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3854,Z7533,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7548,(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R (R Z5086 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5664 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 Z2803 126),Z6825,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4211 u102 102),Z7779,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5193,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6920,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4472 u100 100) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1373,(R (R Z5352 u100 100) u102 102),Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6334 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z7078 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z687,Z4937,Z687,Z687⟩,⟨Z1554,(R Z5509 u100 100),Z1554,Z1554⟩,⟨Z2598,Z6732,Z2598,Z2598⟩,⟨Z3661,(R Z7303 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4067,Z7601,(R u65 Z25 65)⟩,⟨Z1049,(R (R Z5109 u20 20) u84 84),Z1049,Z1049⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5696 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6847,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4255,Z7822,(R (R Z296 u72 72) u102 102)⟩,⟨(R u120 Z1212 120),Z5239,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,Z6086,Z2188,Z2188⟩,⟨(R u126 Z3206 126),Z6947,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4539 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1393,Z5382,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6446,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z7156,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R Z4979 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z5545,Z1590,Z1590⟩,⟨Z2637,Z6754,Z2637,Z2637⟩,⟨Z3719,Z7379,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u20 20) u84 84),Z7667,(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6868,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4328 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6166,Z2226,Z2226⟩,⟨Z3322,Z6990,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z592 76),Z4614,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1458,Z5433,Z1458,Z1458⟩,⟨(R u127 Z2446 127),Z6606,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3546,(R Z7199 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,(R Z5593 u100 100),Z1634,Z1634⟩,⟨Z2662,(R Z6782 u80 80),Z2662,Z2662⟩,⟨Z3763,(R Z7454 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4160 u20 20) u84 84),Z7741,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R (R Z5155 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5828,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5322,Z1338,Z1338⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6234 u80 80),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3378,Z7045,Z3378,Z3378⟩⟩,⟨⟨Z644,Z4714,Z644,Z644⟩,⟨(R Z1496 u125 125),(R Z5462 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7265,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5065 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5619,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,Z6800,Z2732,Z2732⟩,⟨Z3818,Z7506,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7568,(R u1 Z12 1)⟩,⟨Z961,(R (R Z5092 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5670 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u126 Z2816 126),Z6831,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4216,Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5199,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6018,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3071,Z6924,Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4484 u100 100),Z483,Z483⟩,⟨Z1377,(R Z5357 u100 100),Z1377,Z1377⟩,⟨Z2330,Z6358,Z2330,Z2330⟩,⟨Z3447,Z7100,Z3447,Z3447⟩⟩,⟨⟨(R Z701 u80 80),Z4950,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1577 u63 63),Z5515,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2608,Z6737,Z2608,Z2608⟩,⟨Z3672,Z7311,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4076 u100 100),Z7612,(R u65 Z29 65)⟩,⟨Z1064,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1064,Z1064⟩,⟨Z1821,(R Z5708 u102 102),Z1821,Z1821⟩,⟨(R u120 Z2905 120),Z6852,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4264,Z7830,(R u7 Z305 7)⟩,⟨Z1235,(R (R Z5247 u100 100) u102 102),Z1235,Z1235⟩,⟨Z2198,(R Z6110 u80 80),Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6957,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z531,Z4555,Z531,Z531⟩,⟨Z1401,Z5391,Z1401,Z1401⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨Z3505,(R Z7173 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4986,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1595 127),Z5560,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2646,Z6761,Z2646,Z2646⟩,⟨Z3732,(R Z7413 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4134 u20 20) u84 84),Z7693,(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1105,Z1105⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6880,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4371,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5288,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3328,Z7002,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4631,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6626,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3563,Z7207,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5599 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2666,(R Z6786 u80 80),Z2666,Z2666⟩,⟨Z3780,(R Z7466 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4172 u20 20) u84 84),Z7747,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,(R (R Z5161 u20 20) u84 84),Z1127,Z1127⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1343,(R Z5329 u102 102),Z1343,Z1343⟩,⟨(R u112 Z2274 112),Z6254,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3386,Z7058,Z3386,Z3386⟩⟩,⟨⟨Z650,(R (R Z4906 u20 20) u84 84),Z650,Z650⟩,⟨(R u126 Z1530 126),Z5469,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3611,Z7274,Z3611,Z3611⟩⟩,⟨⟨Z907,(R (R Z5071 u20 20) u84 84),Z907,Z907⟩,⟨(R u65 Z1704 65),Z5628,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6808,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7516,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3931 u102 102),Z7588,(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z5097 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1773,(R Z5676 u100 100),Z1773,Z1773⟩,⟨(R (R Z2849 u56 56) u63 63),Z6836,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z247,Z4223,Z7806,Z247⟩,⟨(R u71 Z1172 71),Z5209,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6038,Z2164,Z2164⟩,⟨(R Z3095 u58 58),Z6931,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z493,(R Z4499 u100 100),Z493,Z493⟩,⟨Z1384,(R Z5365 u102 102),Z1384,Z1384⟩,⟨Z2339,Z6386,Z2339,Z2339⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4955 u102 102),Z705,Z705⟩,⟨Z1581,(R Z5523 u100 100),Z1581,Z1581⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3707,Z7349,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4091,Z7617,(R u65 Z33 65)⟩,⟨Z1073,(R (R Z5119 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1828,(R Z5726 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2911 120),Z6859,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4275,Z7851,(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),(R Z5252 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6975,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4574,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨(R u112 Z2428 112),Z6538,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3521,Z7185,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z4992 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨Z2651,Z6771,Z2651,Z2651⟩,⟨Z3738,(R Z7427 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4140 u20 20) u84 84),Z7709,(R u65 Z65 65)⟩,⟨Z1109,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1109,Z1109⟩,⟨(R Z1923 u103 103),Z5794,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4383,Z387,Z387⟩,⟨Z1316,Z5308,Z1316,Z1316⟩,⟨Z2239,Z6198,Z2239,Z2239⟩,⟨Z3353,Z7012,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨Z1475,(R Z5444 u100 100),Z1475,Z1475⟩,⟨(R u57 Z2512 57),Z6650,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7223,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5057 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5606 u102 102),Z1659,Z1659⟩,⟨Z2680,(R Z6791 u80 80),Z2680,Z2680⟩,⟨Z3799,(R Z7484 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4183 u20 20) u84 84),Z7752,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5966,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R Z6902 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,Z4439,Z459,Z459⟩,⟨Z1355,(R Z5340 u100 100),Z1355,Z1355⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6286,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R Z4911 u20 20) u84 84),Z654,Z654⟩,⟨(R u126 Z1539 126),Z5479,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6721,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,Z7290,Z3642,Z3642⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5076 u20 20) u84 84) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1723,(R (R Z5653 u100 100) u102 102),Z1723,Z1723⟩,⟨Z2757,Z6812,Z2757,Z2757⟩,⟨Z3839,Z7524,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4051 u20 20) u84 84),Z7593,(R u65 Z20 65)⟩,⟨Z1032,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1032,Z1032⟩,⟨Z1790,(R Z5683 u100 100),Z1790,Z1790⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6841,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z270,Z4234,Z7815,Z270⟩,⟨Z1182,(R Z5223 u100 100),Z1182,Z1182⟩,⟨Z2183,Z6062,Z2183,Z2183⟩,⟨(R Z3120 u128 128),(R Z6938 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4530 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,Z5374,Z1389,Z1389⟩,⟨(R Z2346 u125 125),Z6418,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,Z7149,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4962,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z5528 u100 100),Z1585,Z1585⟩,⟨Z2623,(R Z6749 u80 80),Z2623,Z2623⟩,⟨Z3713,Z7370,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4122 u20 20) u84 84),Z7645,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5125 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1838,(R Z5748 u102 102),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6863,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4291,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z5266 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6146,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6984,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4602,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1436 76),Z5423,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2434 112),Z6558,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3531,(R Z7193 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4997 u100 100),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u64 Z1616 64),(R Z5588 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2658,Z6777,Z2658,Z2658⟩,⟨Z3752,(R Z7440 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4148 u20 20) u84 84) u102 102),Z7716,(R u65 Z69 65)⟩,⟨Z1116,(R (R Z5149 u20 20) u84 84),Z1116,Z1116⟩,⟨(R (R Z1949 u46 46) u54 54),Z5809,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4399,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1328,Z5317,Z1328,Z1328⟩,⟨Z2244,Z6218,Z2244,Z2244⟩,⟨Z3372,Z7018,Z3372,Z3372⟩⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨Z1485,(R Z5449 u100 100),Z1485,Z1485⟩,⟨(R u121 Z2541 121),Z6694,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R (R Z5061 u20 20) u84 84) u100 100),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5612,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2697 120),Z6795,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3805,Z7497,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4200,Z7768,(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5982,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z6909,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4452,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1368,Z5344,Z1368,Z1368⟩,⟨Z2310,(R Z6310 u80 80),Z2310,Z2310⟩,⟨Z3425,(R Z7073 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4919 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5494,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6727,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3649,(R Z7298 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z915,(R (R Z5080 u20 20) u84 84),Z915,Z915⟩,⟨Z1735,(R (R Z5658 u100 100) u102 102),Z1735,Z1735⟩,⟨(R Z2769 u125 125),Z6818,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3858,Z7537,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7550,(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5088 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5666 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 Z2807 126),Z6827,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4212 u102 102),Z7780,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5194,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6002,Z2131,Z2131⟩,⟨(R u121 Z3058 121),Z6921,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4473 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1374,(R Z5353 u100 100),Z1374,Z1374⟩,⟨(R Z2321 u61 61),(R Z6338 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z7089,Z3443,Z3443⟩⟩,⟨⟨Z695,Z4939,Z695,Z695⟩,⟨Z1558,(R Z5510 u102 102),Z1558,Z1558⟩,⟨Z2602,(R Z6733 u80 80),Z2602,Z2602⟩,⟨Z3663,Z7307,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,Z7605,(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5110 u20 20) u84 84),Z1053,Z1053⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5698 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u127 Z2862 127),Z6848,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4259,Z7827,(R (R Z297 u72 72) u102 102)⟩,⟨(R u120 Z1217 120),Z5241,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u126 Z3207 126),Z6949,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4546 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1394,Z5384,Z1394,Z1394⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6462,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3500,Z7157,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z4980 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5549,Z1591,Z1591⟩,⟨Z2642,Z6756,Z2642,Z2642⟩,⟨Z3725,Z7393,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4128 u20 20) u84 84),Z7669,(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6872,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4339,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1282,Z5277,Z1282,Z1282⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨Z3323,Z6994,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4615,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨(R u112 Z2481 112),Z6614,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3547,(R Z7200 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),Z5021,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,(R Z5594 u100 100),Z1637,Z1637⟩,⟨Z2663,(R Z6783 u80 80),Z2663,Z2663⟩,⟨Z3775,(R Z7461 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),Z7744,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R (R Z5157 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4424 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5325,Z1339,Z1339⟩,⟨(R (R Z2267 u12 12) u48 48),Z6238,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3382,Z7046,Z3382,Z3382⟩⟩,⟨⟨Z646,Z4716,Z646,Z646⟩,⟨(R Z1497 u125 125),Z5464,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2550 121),Z6714,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,Z7268,Z3606,Z3606⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5067 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6802,Z2735,Z2735⟩,⟨Z3823,Z7508,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7578,(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z5093 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,(R Z5672 u100 100),Z1765,Z1765⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4218,Z7800,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5200,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6022,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3078 64),Z6925,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z484,(R Z4490 u100 100),Z484,Z484⟩,⟨Z1378,(R Z5358 u100 100),Z1378,Z1378⟩,⟨Z2332,Z6362,Z2332,Z2332⟩,⟨Z3451,Z7120,Z3451,Z3451⟩⟩,⟨⟨(R Z702 u80 80),Z4952,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1578 u63 63),Z5519,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2610,Z6740,Z2610,Z2610⟩,⟨Z3674,Z7322,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4078 u102 102),Z7614,(R u65 Z30 65)⟩,⟨Z1067,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1067,Z1067⟩,⟨Z1822,(R Z5709 u102 102),Z1822,Z1822⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6853,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4268 u100 100),Z7831,(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R Z5248 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6114,Z2202,Z2202⟩,⟨(R u127 Z3254 127),Z6961,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z535,Z4559,Z535,Z535⟩,⟨Z1407,Z5393,Z1407,Z1407⟩,⟨(R Z2423 u48 48),Z6506,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3506,Z7174,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4987,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1597 127),Z5564,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2647,Z6762,Z2647,Z2647⟩,⟨Z3733,(R Z7415 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4136 u20 20) u84 84),Z7698,(R u65 Z62 65)⟩,⟨Z1106,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1106,Z1106⟩,⟨(R (R Z1919 u102 102) u103 103),Z5784,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2951 121),Z6881,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4372,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5290,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2236,Z6186,Z2236,Z2236⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4634,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5439,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6638,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3564,Z7211,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z5047,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5600 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2668,(R Z6787 u80 80),Z2668,Z2668⟩,⟨Z3782,(R Z7470 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4174 u20 20) u84 84),Z7748,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R (R Z5163 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6899,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4432,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z5332,Z1346,Z1346⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6258,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨Z651,(R (R Z4908 u20 20) u84 84),Z651,Z651⟩,⟨(R u126 Z1533 126),Z5471,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2563,Z6718,Z2563,Z2563⟩,⟨Z3613,Z7275,Z3613,Z3613⟩⟩,⟨⟨Z908,(R (R Z5073 u20 20) u84 84),Z908,Z908⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z6809,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,Z7518,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3935,Z7589,(R u1 Z17 1)⟩,⟨Z969,(R (R Z5098 u20 20) u84 84),Z969,Z969⟩,⟨Z1787,(R Z5678 u100 100),Z1787,Z1787⟩,⟨(R (R Z2850 u56 56) u63 63),Z6837,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z267,Z4224,Z7812,Z267⟩,⟨(R u71 Z1174 71),(R Z5210 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z6042 u80 80),Z2171,Z2171⟩,⟨Z3117,(R Z6934 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R Z514 u12 12),(R Z4500 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,(R Z5367 u102 102),Z1386,Z1386⟩,⟨(R Z2342 u125 125),Z6394,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3458,Z7138,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),Z4956,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R Z5524 u100 100),Z1582,Z1582⟩,⟨Z2618,Z6746,Z2618,Z2618⟩,⟨Z3708,Z7355,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4102,Z7628,(R u65 Z34 65)⟩,⟨Z1074,(R (R Z5121 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1832,(R Z5727 u102 102),Z1832,Z1832⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6860,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4280,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),(R Z5253 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6976,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4575,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1426 76),Z5410,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6542,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3524,(R Z7188 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z754 u80 80),(R Z4993 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1611,Z5579,Z1611,Z1611⟩,⟨Z2655,Z6772,Z2655,Z2655⟩,⟨Z3739,(R Z7428 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7712,(R u65 Z66 65)⟩,⟨Z1112,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1112,Z1112⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6886 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4384,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨Z3355,Z7014,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4679,Z621,Z621⟩,⟨Z1476,(R Z5445 u100 100),Z1476,Z1476⟩,⟨(R u57 Z2518 57),Z6662,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7224,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5058 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6792 u80 80),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3800,(R Z7485 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4184 u20 20) u84 84),Z7753,(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5970 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z6903,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4440,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5341 u102 102),Z1358,Z1358⟩,⟨(R u76 Z2284 76),(R Z6294 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3415,Z7064,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4912 u20 20) u84 84),Z657,Z657⟩,⟨(R u126 Z1541 126),Z5482,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6723,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,(R Z7294 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5077 u20 20) u84 84) u102 102),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1724,(R (R Z5654 u100 100) u102 102),Z1724,Z1724⟩,⟨Z2761,Z6814,Z2761,Z2761⟩,⟨Z3840,Z7529,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4052 u20 20) u84 84),Z7594,(R u65 Z21 65)⟩,⟨Z1044,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1044,Z1044⟩,⟨Z1791,(R Z5685 u100 100),Z1791,Z1791⟩,⟨(R u120 Z2855 120),Z6844,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z290,Z4239,Z7816,Z290⟩,⟨(R Z1203 u20 20),(R Z5235 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2185,Z6066,Z2185,Z2185⟩,⟨(R Z3123 u128 128),(R Z6939 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z519,(R Z4531 u102 102),Z519,Z519⟩,⟨Z1390,Z5376,Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z6422,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,Z7150,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),(R Z5530 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2626,Z6750,Z2626,Z2626⟩,⟨Z3715,Z7373,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4123 u20 20) u84 84),Z7660,(R u1 Z38 1)⟩,⟨Z1079,(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),Z1079,Z1079⟩,⟨(R Z1839 u40 40),Z5755,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u120 Z2926 120) u128 128),Z6865,(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4300,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5268,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z586 76),Z4603,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5429,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6562,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3533,(R Z7194 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z782 u48 48),(R Z4998 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1623,(R Z5589 u100 100),Z1623,Z1623⟩,⟨Z2659,(R Z6779 u80 80),Z2659,Z2659⟩,⟨Z3754,(R Z7446 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4150 u20 20) u84 84),Z7717,(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5151 u20 20) u84 84),Z1118,Z1118⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5812,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4403,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5318,Z1331,Z1331⟩,⟨Z2245,Z6222,Z2245,Z2245⟩,⟨Z3373,Z7020,Z3373,Z3373⟩⟩,⟨⟨Z632,Z4703,Z632,Z632⟩,⟨Z1487,(R Z5450 u100 100),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6702,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7249,Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R (R Z5062 u20 20) u84 84) u102 102),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5613,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2703 120),Z6796,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3806,Z7502,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4202,Z7769,(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6913,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4454,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1369,Z5346,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6314 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,(R Z7074 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z683,Z4921,Z683,Z683⟩,⟨(R u126 Z1546 126),Z5497,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2589,Z6729,Z2589,Z2589⟩,⟨Z3651,(R Z7299 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5082 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1746,(R (R Z5659 u100 100) u102 102),Z1746,Z1746⟩,⟨(R Z2770 u125 125),Z6821,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3859,Z7539,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7562,(R u1 Z7 1)⟩,⟨Z943,(R (R Z5089 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1762 u100 100),(R Z5667 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6829,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4214,Z7792,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5196 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6922,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4476 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,(R Z5354 u100 100),Z1375,Z1375⟩,⟨Z2323,(R Z6342 u80 80),Z2323,Z2323⟩,⟨Z3445,Z7097,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R Z4940 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1565,Z5511,Z1565,Z1565⟩,⟨Z2605,Z6734,Z2605,Z2605⟩,⟨Z3665,Z7308,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,Z7608,(R u65 Z27 65)⟩,⟨Z1056,(R (R Z5111 u20 20) u84 84),Z1056,Z1056⟩,⟨(R Z1817 u103 103),(R Z5700 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z2866 127),Z6849,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4260,Z7828,(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),Z5243,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,Z6098,Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z6953,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4548 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1395,Z5385,Z1395,Z1395⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6466,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),Z4982,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1592 127),Z5553,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2643,Z6757,Z2643,Z2643⟩,⟨Z3727,(R Z7404 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4130 u20 20) u84 84),Z7683,(R u1 Z43 1)⟩,⟨Z1103,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1103,Z1103⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4340,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨Z2232,(R Z6174 u80 80),Z2232,Z2232⟩,⟨Z3324,Z6995,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4616,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1464,Z5435,Z1464,Z1464⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6618,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3548,Z7203,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z823 1),Z5027,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1643,(R Z5596 u100 100),Z1643,Z1643⟩,⟨Z2664,(R Z6784 u80 80),Z2664,Z2664⟩,⟨Z3776,(R Z7464 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u20 20) u84 84),Z7745,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R (R Z5159 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z5833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4428 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z5327,Z1340,Z1340⟩,⟨(R u112 Z2269 112),Z6242,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3384,Z7055,Z3384,Z3384⟩⟩,⟨⟨Z647,(R (R Z4904 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1498 u125 125),Z5465,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7269,Z3609,Z3609⟩⟩,⟨⟨Z897,(R (R Z5068 u20 20) u84 84),Z897,Z897⟩,⟨(R u65 Z1701 65),Z5623,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6805,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,Z7510,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3898,Z7581,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5094 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1770,(R Z5674 u100 100),Z1770,Z1770⟩,⟨(R (R Z2847 u56 56) u63 63),Z6833,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4220,Z7801,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5202,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6026,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),Z6926,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z486,(R Z4492 u100 100),Z486,Z486⟩,⟨Z1379,(R Z5361 u100 100),Z1379,Z1379⟩,⟨Z2334,Z6370,Z2334,Z2334⟩,⟨Z3454,Z7121,Z3454,Z3454⟩⟩,⟨⟨Z703,Z4953,Z703,Z703⟩,⟨(R Z1579 u63 63),(R (R Z5521 u100 100) u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2611,Z6741,Z2611,Z2611⟩,⟨Z3675,Z7328,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,Z7615,(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5117 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1826,(R Z5715 u102 102),Z1826,Z1826⟩,⟨(R u120 Z2908 120),Z6856,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4271 u102 102),Z7832,(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z5249 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z545,Z4566,Z545,Z545⟩,⟨Z1421,Z5395,Z1421,Z1421⟩,⟨(R (R Z2425 u48 48) u63 63),Z6522,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3517,Z7181,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),Z4989,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1598 127),Z5572,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2648,Z6763,Z2648,Z2648⟩,⟨Z3735,(R Z7416 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4138 u20 20) u84 84),Z7705,(R u65 Z63 65)⟩,⟨Z1107,(R (R (R Z5139 u20 20) u84 84) u102 102),Z1107,Z1107⟩,⟨(R (R Z1920 u102 102) u103 103),Z5790,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u121 Z2952 121),Z6883,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4375 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5301,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2237,Z6190,Z2237,Z2237⟩,⟨Z3351,Z7007,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5441,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z6642,Z2507,Z2507⟩,⟨Z3566,Z7212,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5602 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2669,(R Z6789 u80 80),Z2669,Z2669⟩,⟨Z3783,(R Z7471 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4176 u20 20) u84 84),Z7750,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5166 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4434,Z436,Z436⟩,⟨Z1347,Z5334,Z1347,Z1347⟩,⟨(R u76 Z2278 76),Z6262,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R (R Z4909 u20 20) u84 84) u100 100),Z652,Z652⟩,⟨(R u126 Z1535 126),Z5473,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2564,Z6719,Z2564,Z2564⟩,⟨Z3620,Z7276,Z3620,Z3620⟩⟩,⟨⟨Z909,(R (R Z5074 u20 20) u84 84),Z909,Z909⟩,⟨Z1713,Z5639,Z1713,Z1713⟩,⟨(R Z2745 u61 61),Z6810,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,Z7520,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,Z7590,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5100 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1788,(R Z5681 u100 100),Z1788,Z1788⟩,⟨(R Z2851 u63 63),Z6838,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,Z4230,Z7813,Z268⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6046,Z2177,Z2177⟩,⟨(R Z3118 u128 128),(R Z6936 u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4508 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1387,(R Z5371 u102 102),Z1387,Z1387⟩,⟨(R Z2344 u125 125),Z6398,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,Z7145,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z4957,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),(R Z5526 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2619,Z6747,Z2619,Z2619⟩,⟨Z3710,Z7356,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4108,Z7639,Z35⟩,⟨Z1075,(R (R Z5122 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1833,(R Z5741 u102 102),Z1833,Z1833⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6861,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R Z5256 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6138,Z2213,Z2213⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6978,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4582,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),Z5413,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2431 112),Z6546,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3527,(R Z7189 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z761,(R Z4994 u100 100),Z761,Z761⟩,⟨Z1612,Z5582,Z1612,Z1612⟩,⟨Z2656,Z6773,Z2656,Z2656⟩,⟨Z3741,(R Z7436 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7714,(R u65 Z67 65)⟩,⟨Z1113,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1113,Z1113⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5805,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4387,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,(R Z5315 u100 100),Z1325,Z1325⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨Z3357,Z7015,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨Z1481,(R Z5446 u100 100),Z1481,Z1481⟩,⟨(R u121 Z2535 121),Z6666,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5059 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2693 120),Z6793,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3801,Z7491,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4196,Z7758,(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6905,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4448,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1361,Z5342,Z1361,Z1361⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6298 u80 80),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3422,(R Z7070 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z663,(R (R Z4915 u20 20) u84 84),Z663,Z663⟩,⟨(R u126 Z1542 126),Z5484,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u58 58),Z6724,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3645,(R Z7295 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5078 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1726,(R (R Z5655 u100 100) u102 102),Z1726,Z1726⟩,⟨(R Z2766 u125 125),Z6816,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3841,Z7530,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,Z7595,(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5106 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1805,(R Z5693 u100 100),Z1805,Z1805⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6845,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4240,Z7819,(R Z294 u72 72)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5237,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2186,Z6070,Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z6940 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4534 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1391,Z5378,Z1391,Z1391⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6438,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3473,Z7154,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),Z4971,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),(R Z5536 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3716,Z7375,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u20 20) u84 84),Z7661,(R u1 Z39 1)⟩,⟨Z1082,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1082,Z1082⟩,⟨(R Z1843 u40 40),Z5757,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2940 57),Z6866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4308,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5269,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z6158,Z2223,Z2223⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z587 76),Z4604,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1442 u84 84),(R Z5431 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 Z2439 127),Z6570,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3534,(R Z7195 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5000 u100 100),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u64 Z1626 64),(R Z5590 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2660,(R Z6780 u80 80),Z2660,Z2660⟩,⟨Z3756,(R Z7447 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4151 u20 20) u84 84),Z7728,(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5152 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6891,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4407,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5319,Z1336,Z1336⟩,⟨Z2250,Z6226,Z2250,Z2250⟩,⟨Z3375,Z7025,Z3375,Z3375⟩⟩,⟨⟨Z635,Z4704,Z635,Z635⟩,⟨Z1490,(R Z5452 u100 100),Z1490,Z1490⟩,⟨(R u121 Z2544 121),Z6706,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7253,Z3594,Z3594⟩⟩,⟨⟨Z882,(R (R Z5063 u20 20) u84 84),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6798,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3808,Z7504,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4204,Z7772,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6918,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z476,Z4456,Z476,Z476⟩,⟨Z1370,Z5347,Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6318 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,(R Z7075 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z684,(R Z4925 u100 100),Z684,Z684⟩,⟨Z1547,Z5501,Z1547,Z1547⟩,⟨Z2590,Z6730,Z2590,Z2590⟩,⟨Z3653,(R Z7300 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5083 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R (R Z5661 u100 100) u102 102),Z1758,Z1758⟩,⟨(R Z2771 u125 125),Z6822,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3860,Z7542,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33045 ok33045)
