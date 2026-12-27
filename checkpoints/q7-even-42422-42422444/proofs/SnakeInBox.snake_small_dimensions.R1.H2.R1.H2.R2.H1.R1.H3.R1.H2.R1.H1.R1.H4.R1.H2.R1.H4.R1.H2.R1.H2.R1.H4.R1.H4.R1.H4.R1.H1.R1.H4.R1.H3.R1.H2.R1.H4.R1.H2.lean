import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s33960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 9150620974244193681436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 1103509463866605616) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 7674674288259443916838) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 98959670804491) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 123151745237046) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681647172) (lf 6494019600652427411464) (lf 186922681647172) (lf 186922681647172)) (lf 2007229)) (node (node (lf 10403094675) (lf 116557561593940) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 8486529211176512684116) (lf 31339772813337) (lf 31339772813337)) (node (lf 105784551419033653416149022) (lf 7453250294686092181516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089)) (node (node (lf 119857237680266) (lf 1035926877187244056) (lf 119857237680266) (lf 119857237680266)) (node (lf 12027664488512300269574) (lf 1103483073171226636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 56631493189671) (lf 6789122477532624715798) (lf 56631493189671) (lf 56631493189671)) (lf 3244369))) (node (node (node (lf 1597573) (lf 119856096296984) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1103509465611436106) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 7674674293757002055728) (lf 7584211025) (lf 7584211025))) (node (node (lf 112710479093893) (lf 1116991671687872523) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 125351842578486) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 8191246156226359771144) (lf 14967038103) (lf 14967038103)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 1026940571136852058) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992669) (lf 9150621006130030886998) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 6493929535256949604372) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 103914654638221) (lf 1117004865827602456) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277897) (lf 1103512760522489876) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394310) (lf 8560117995003019984918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 1116987273641852972) (lf 15637880999) (lf 15637880999)) (node (lf 16040714439) (lf 6493920521460625080328) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7674755370644922777670) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 116553870163979) (lf 1695889) (lf 1695889)) (node (lf 1369155862660497424) (lf 1035951066443415610) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 136354475983060) (lf 7231790286609372577804) (lf 136354475983060) (lf 136354475983060)) (lf 3244301)) (node (node (lf 30238650343447) (lf 1117015860944044043) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624729795) (lf 1053965465624068192) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 6493974571253223391252) (lf 15772459235) (lf 15772459235)) (lf 3424567)) (node (node (lf 53328528793625) (lf 1117018059967332376) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979623499) (lf 1103483074513403936) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 6272640667264605274138) (lf 15638257893) (lf 15638257893)) (lf 3178857))) (node (node (node (lf 188423) (lf 954857684640038923) (lf 188423) (lf 188423)) (node (lf 1044936280432230536) (lf 8486466143189543338036) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 8781325793804024987656) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 10805715085) (lf 1026932871938015243) (lf 10805715085) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 1008918474234003532) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 990912328639266970) (lf 5903651734897633214476) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408153)) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295802051) (lf 1103473177297993736) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 8560081965106489327636) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591)) (node (node (lf 2885984291) (lf 85769423634460) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478226456714) (lf 1103483074916057126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 8560118000500578123808) (lf 131407411962027) (lf 131407411962027)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 94567328481304) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 810742498443296812) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323533) (lf 1103492971728814136) (lf 130306155323533) (lf 130306155323533)) (node (lf 110620845065368920025317422) (lf 8560226090190170095654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 954862086377865268) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 1117004865827602486) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916693) (lf 7453277314084833198088) (lf 14295916693) (lf 14295916693)) (lf 134156258083004)) (node (node (lf 12013723795) (lf 981902372551442443) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 9150621005030519259220) (lf 1515701) (lf 1515701)) (node (lf 123710025195735) (lf 7231952416195958210572) (lf 123710025195735) (lf 123710025195735)) (lf 3309861)) (node (node (lf 18143888236557) (lf 125351036895256) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893165251) (lf 1103512759985618956) (lf 13893165251) (lf 13893165251)) (node (lf 135805726957799) (lf 7674584207470803320854) (lf 135805726957799) (lf 135805726957799)) (lf 3375445))) (node (node (node (lf 1597575) (lf 125353654517784) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 9150548925446248644652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 1103512766159634536) (lf 7449731147) (lf 7449731147)) (node (lf 7584161841) (lf 7674728341350577111096) (lf 7584161841) (lf 7584161841))) (node (node (lf 7527046280383705464964) (lf 116553870131211) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 128650377510966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804653068487) (lf 8781559980984648679432) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 99516339626117) (lf 119856096477274) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515697) (lf 8486511200076538052698) (lf 1515697) (lf 1515697)) (node (lf 15101321425) (lf 7674521155976508391444) (lf 15101321425) (lf 15101321425)) (lf 3211569)) (node (node (lf 8117288054694580748428) (lf 1117009263874179096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630345) (lf 1103483073842315286) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266164902) (lf 7674755344256643710998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 4630683653) (lf 4630683653)) (node (lf 15637815461) (lf 1035926877187260468) (lf 15637815461) (lf 15637815461)) (node (lf 12396644407632502292496) (lf 8559955857719852957704) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 8191291228506517274698) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 119856096297018) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 1117018059967332410) (lf 1450129) (lf 1450129)) (node (lf 1558297154224275530) (lf 8191020978444014092300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 125353654616164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 1053967664647323748) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7674566191972782178324) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 10625473221738958618640) (lf 1117021358502264856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 113813212455107) (lf 1103509462792863776) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908965) (lf 8560054946807259938842) (lf 1908965) (lf 1908965)) (lf 3359083))) (node (node (node (lf 1237127) (lf 981879282806915083) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 9150566944242804670516) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839151123) (lf 8559982879317617229832) (lf 5839151123) (lf 5839151123)) (lf 2040055)) (node (node (lf 11879456905) (lf 112159515082828) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 9150611993433217990732) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 6789095450437302304780) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 10330320810210796666888) (lf 85765531074584) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132901) (lf 7674674278363839266836) (lf 130307766132901) (lf 130307766132901)) (lf 3342663)) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1103503965637296166) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690218) (lf 6789149506826970382372) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3624075275) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 1116987273641377836) (lf 11611185285) (lf 11611185285)) (node (lf 8117504253868195217548) (lf 1103512762938409016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943847) (lf 7305739408983605051434) (lf 16040943847) (lf 16040943847))) (node (node (lf 42334217805837) (lf 1008905279020367883) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 1035945568885194806) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 7305739390291907379208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1958111)) (node (node (lf 7748434236364146507923) (lf 1053959969877868630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 172627285393434) (lf 981902374027870294) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321423) (lf 8560117989505461846028) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 1279039888305635340) (lf 123151745237016) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15503843527) (lf 1103473178103300116) (lf 15503843527) (lf 15503843527)) (node (lf 128108608413863) (lf 6789194535126662774806) (lf 128108608413863) (lf 128108608413863)) (lf 3490133))) (node (node (node (lf 1335443) (lf 9329049624) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 8486511174787770613804) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 7231754255613330292744) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 8560181064089500958776) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 126453166161974) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1117004865827602490) (lf 3288719399) (lf 3288719399)) (node (lf 1761493) (lf 5534689831825006821388) (lf 1761493) (lf 1761493)) (lf 3178761)) (node (node (lf 810733704834072708) (lf 1026943867054456843) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416589985) (lf 9150612001129799385178) (lf 12416589985) (lf 12416589985)) (node (lf 15101304993) (lf 6051225691885624573972) (lf 15101304993) (lf 15101304993)) (lf 3375413)) (node (node (lf 8117414157133615890572) (lf 1035947767908483096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15637979273) (lf 1103509462121775126) (lf 15637979273) (lf 15637979273)) (node (lf 66527500755045) (lf 6051252716781923729434) (lf 66527500755045) (lf 66527500755045)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 85771236016156) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 1035926877187293236) (lf 12416589961) (lf 12416589961)) (node (lf 14027448525) (lf 6272568599774962565128) (lf 14027448525) (lf 14027448525)) (lf 1108019663920054450)) (node (node (lf 5435957261) (lf 128652189450298) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 1117021358502264890) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350219) (lf 6124994649384040972300) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 117657878806662) (lf 126451354222603) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042086981) (lf 9150639029324633423974) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 6789167512429386874900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 10625756950164750401552) (lf 9150359765465805717532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206375243971) (lf 1103478676735262756) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098570) (lf 8191183115727181119514) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539))) (node (node (node (lf 9739988966106397196292) (lf 1026915279751708683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 8486529193584326639668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 14027202705) (lf 963886874261880843) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 9150639015030982262860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 6272613637970259607564) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 10330428900450345582600) (lf 918828887084204056) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15369674949) (lf 1103503963624030216) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041039229092) (lf 7674755343157132083220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342667)) (node (node (lf 12013854883) (lf 9150548916650155622428) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 1103483075184492586) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726117) (lf 8560081973902582349860) (lf 15906726117) (lf 15906726117)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 112155286503435) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 94565516656684) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898083468) (lf 1103496271203270726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877774) (lf 8560199070791429079082) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 86321394720901) (lf 98965107114036) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 1117012562409111606) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419007622332438) (lf 7305793433487435923464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 925793)) (node (node (lf 46732801155093) (lf 1117010363385823243) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548461) (lf 8486529212276024311894) (lf 1548461) (lf 1548461)) (node (lf 14967038159) (lf 5682272796012252938260) (lf 14967038159) (lf 14967038159)) (lf 3244331)) (node (node (lf 88521223397517) (lf 1008918473160097816) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 1103489670777962516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 7231952421693516349462) (lf 135805726941383) (lf 135805726941383)) (lf 3424599))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 9150611975841031946284) (lf 12416589991) (lf 12416589991)) (node (lf 13893198023) (lf 5534689829625983565832) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 8560226100085774745656) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 9329049654) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 117655261069370) (lf 7449468967) (lf 7449468967)) (node (lf 1843413) (lf 6124985642184786214924) (lf 1843413) (lf 1843413)) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 123154362925152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033730115) (lf 1026943867859796064) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 2080595991) (lf 1117015860944044056) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476048404616) (lf 1103509462390210586) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1621361843598311524) (lf 7453205266386399789082) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 810742500255236140) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 9150503893848021368884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432081) (lf 7305586267904576503816) (lf 14027432081) (lf 14027432081)) (lf 2007221)) (node (node (lf 3288604689) (lf 136347495383051) (lf 3288604689) (lf 3288604689)) (node (lf 98968060313746) (lf 963882477960216652) (lf 98968060313746) (lf 98968060313746)) (node (lf 122610245001371) (lf 7305586270103599759372) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 31337759301653) (lf 128650377510923) (lf 31337759301653) (lf 31337759301653)) (node (lf 11953940561512599404548) (lf 1103463281693196296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 8781415872393642328084) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 15100813457) (lf 9150395794262824747036) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 1103496268921569316) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245347) (lf 6789167519026456641568) (lf 131407546245347) (lf 131407546245347)) (lf 3285391))) (node (node (node (lf 1188963496839159814) (lf 94567329038380) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 128654404575370) (lf 9150620987438333214772) (lf 128654404575370) (lf 128654404575370)) (node (lf 14698569923) (lf 6789149491433807593480) (lf 14698569923) (lf 14698569923)) (lf 1693419988264484920)) (node (node (lf 1812111379) (lf 1053958868151468043) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245968695318) (lf 981901274516242516) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8265136760400524181660) (lf 6789140486433576091660) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 1116987273641295896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 1103472078054785036) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 6789095455934860443670) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 8486529180390187106332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 1103483075587145776) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 6789194543922755797030) (lf 15906676909) (lf 15906676909)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 1053928082228723740) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793849485) (lf 1103512762401538096) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897071) (lf 8191183122324250886182) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 352267) (lf 98965375074356) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 7516667958) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647124) (lf 6789167505832317108232) (lf 186922681647124) (lf 186922681647124)) (lf 1941725)) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 1026937270790029396) (lf 66524279136309) (lf 66524279136309)) (node (lf 12913153249393756454942) (lf 8560054939110678544396) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326241)) (node (node (lf 119857170497674) (lf 98963563118616) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027736546106338197510) (lf 1103490769752735756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 7231844335302459260950) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 1138823) (lf 123151744958475) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 954857686519414828) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1103509466014089296) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 8560118009296671146032) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552966797) (lf 1116991672963498036) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1117018059967332406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577650887) (lf 8781541966586139164680) (lf 16577650887) (lf 16577650887)) (lf 3293443)) (node (node (lf 99516339626131) (lf 1053962166686400523) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548473) (lf 1053959968065929302) (lf 1548473) (lf 1548473)) (node (lf 6510223393) (lf 6789077440436839301140) (lf 6510223393) (lf 6510223393)) (lf 3506477)) (node (node (lf 121506840682637) (lf 1026937269984591896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1712327) (lf 1103472078725873686) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266394278) (lf 8781478923887937257494) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 963869282075590708) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 6789068426640514777096) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8191264204709729747014) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 116557561364538) (lf 1695883) (lf 1695883)) (node (lf 1369155862660481040) (lf 123152819290170) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 47830836387863) (lf 1117015862219309152) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161600707) (lf 9150639026026098540640) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 6789122476433113088020) (lf 15369789635) (lf 15369789635)) (lf 3473719)) (node (node (lf 18143888220177) (lf 126451354222616) (lf 18143888220177) (lf 18143888220177)) (node (lf 99739700883462732043010058) (lf 1103489671583268896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016103) (lf 6789149501329412243482) (lf 16712016103) (lf 16712016103)) (lf 3228009))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 1044936280432214152) (lf 963869283820683316) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 5903651732698609958920) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 11879456909) (lf 1053954470104891403) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 9150593979034708475980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 6051225687487578062860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490073)) (node (node (lf 31338296188949) (lf 136348502524016) (lf 31338296188949) (lf 31338296188949)) (node (lf 15369543875) (lf 1103475376321282056) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425541) (lf 7231952420594004721684) (lf 128108474425541) (lf 128108474425541)) (lf 3227975)) (node (node (lf 2886000675) (lf 1116978477548388380) (lf 2886000675) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 1103489671985922086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 8781478929385495396384) (lf 131407411765419) (lf 131407411765419)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 98959536357383) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 9150395803058917769260) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 1103496270263746616) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666798638) (lf 6789194546121779052586) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1400971) (lf 963869282075574283) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 1026937269984591926) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 117112149942421) (lf 7674638242969750470664) (lf 117112149942421) (lf 117112149942421)) (lf 16577847519)) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1053958868554301524) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 7305739392490930634764) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 15944730714125) (lf 7516635160) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 1103466581033435156) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777095) (lf 8781388851895389683734) (lf 131407277777095) (lf 131407277777095)) (lf 3391829))) (node (node (node (lf 1204363) (lf 126453166161944) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 8265123224305089069100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 8560172056890246201400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 123151745204235) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 1117021358502264886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976533143) (lf 8560226073697495678984) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 117108525670533) (lf 1117012563415990362) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515681) (lf 1008926170815397978) (lf 1515681) (lf 1515681)) (node (lf 15101321377) (lf 8559964871516177481748) (lf 15101321377) (lf 15101321377)) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 1008923970718318616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1712325) (lf 1103489670912180246) (lf 1712325) (lf 1712325)) (node (lf 9076870067985174806694) (lf 8560199059796312801302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383))) (node (node (node (lf 4630814725) (lf 1053928084040663068) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 98963563135028) (lf 12416491657) (lf 12416491657)) (node (lf 12396716465226540220432) (lf 5903633718300100444168) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 8560226109981379395658) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 123154631229498) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 126451354222650) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 8559955859918876213260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303)) (node (node (lf 84023517546408279848181766) (lf 1117018060974129252) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8338874188302428700867) (lf 9150639028225121796196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 8560009907512451268628) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 87046200935750735069642768) (lf 136347495825432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416455883) (lf 1103512761327796256) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040041) (lf 8781415875692177211418) (lf 2040041) (lf 2040041)) (lf 3391851))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 8634085131775761973300) (lf 32438613270563) (lf 32438613270563)) (node (lf 14430150867) (lf 6051252706886319079432) (lf 14430150867) (lf 14430150867)) (lf 16712130791)) (node (node (lf 14026940553) (lf 1117004866834595916) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 1035940071998275660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853149) (lf 7231817308207136849932) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 10330428900450345598996) (lf 1026906483658555416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14295867589) (lf 1103490769484300296) (lf 14295867589) (lf 14295867589)) (node (lf 128108474179749) (lf 8191183112428646236180) (lf 128108474179749) (lf 128108474179749)) (lf 3162443)) (node (node (lf 12013838499) (lf 954848890426392604) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1103509463195516966) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458493610) (lf 6789167521225479897124) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 9328574488) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 1008900880973905964) (lf 15369347237) (lf 15369347237)) (node (lf 8707800064226900869260) (lf 1103490773510832196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411994831) (lf 7453313361573549899818) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 1026919680415924276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 117655261069366) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (lf 16510730462)) (node (node (lf 1220629) (lf 117656804786262) (lf 1220629) (lf 1220629)) (node (lf 172627285327898) (lf 9150566962934502342742) (lf 172627285327898) (lf 172627285327898)) (node (lf 122610245099727) (lf 8560172032700990390284) (lf 122610245099727) (lf 122610245099727)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 7516667928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503909063) (lf 1103475377126588436) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526599) (lf 7231916392896497319958) (lf 131407143526599) (lf 131407143526599)) (lf 3539285))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8634085127377715462188) (lf 12416508069) (lf 12416508069)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 8781541992974418231352) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 128652189450294) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 116555749425210) (lf 7449485359) (lf 7449485359)) (node (lf 1843415) (lf 5682263784414951669772) (lf 1843415) (lf 1843415)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 1035951066443415563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366442483872) (lf 9150621008329054142554) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101206689) (lf 6272586620770541846548) (lf 15101206689) (lf 15101206689)) (lf 3391797)) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 1908945) (lf 1103512760656707606) (lf 1908945) (lf 1908945)) (node (lf 66528037642343) (lf 6272613645666841002010) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 15637881009) (lf 98963563167796) (lf 15637881009) (lf 15637881009)) (node (lf 123709085573325) (lf 6493929528659879837704) (lf 123709085573325) (lf 123709085573325)) (lf 2040053)) (node (node (lf 2214731785) (lf 7516667915) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 136347495825466) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 6272568601973985820684) (lf 121510733373595) (lf 121510733373595)) (lf 3195157)) (node (node (lf 14362534022) (lf 1117019160485757030) (lf 14362534022) (lf 14362534022)) (node (lf 46734412128261) (lf 1117019159479058534) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 7453250299084138692628) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 10805813393) (lf 810733698457960476) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 1103483074781839396) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 8560289133987883630618) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539307))) (node (node (node (lf 9739988966106397196292) (lf 1053936877918584843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1026919678603984948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 7674566185375712411656) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 981901273039798283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772698647) (lf 1117004865827897420) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 7231844329804901122060) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 1269787) (lf 981879282806915096) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 1103509461182251016) (lf 14295801989) (lf 14295801989)) (node (lf 9003056068993060733092) (lf 8560226080294565445652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375437)) (node (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1103490771766001706) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 8560118002699601379364) (lf 15906726093) (lf 15906726093)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 112159514787864) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 1116987273641410604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 1103509465343000646) (lf 1695823) (lf 1695823)) (node (lf 7584211049) (lf 7231952435987167510576) (lf 7584211049) (lf 7584211049))) (node (node (lf 95118293082253) (lf 98963563118603) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 123152819290166) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248573974) (lf 7453367386077380771848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162371)) (node (node (lf 29139004465157) (lf 1117010364661170262) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548445) (lf 1026938370301657174) (lf 1548445) (lf 1548445)) (node (lf 1008928926708973774) (lf 5903633724897170210836) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867)) (node (node (lf 86322065875085) (lf 1026932871938015256) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 1103490770289606676) (lf 14027382981) (lf 14027382981)) (node (lf 135805726941351) (lf 7453313350578433622038) (lf 135805726941351) (lf 135805726941351)) (lf 3490135))) (node (node (node (lf 872488965) (lf 810733704162213916) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 9150620983040286703660) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 5682263782215928414216) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8781587028970692018232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 136348502523958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1117010363385823290) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 6272559594774731063308) (lf 16711950549) (lf 16711950549)) (lf 3326217)) (node (node (lf 954862087519248516) (lf 123152819290123) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 6375596059) (lf 1035953265466703896) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 1103472079396962336) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098150) (lf 6272631660065350516762) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 94567328563244) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432230564) (lf 8412670159695316156468) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 123709085556881) (lf 7453160220494521352200) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 5436088337) (lf 136348770959418) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 9150548943038434689100) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 7453160222693544607756) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 18143619768329) (lf 128652189499498) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953940565910645915652) (lf 1103466580228128776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603338648727339076) (lf 6789194534027151147028) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227973)) (node (node (lf 123156108116112) (lf 1008892084880850972) (lf 123156108116112) (lf 123156108116112)) (node (lf 129207314768067) (lf 1103509463061299236) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 7231952427191074488352) (lf 131407546245323) (lf 131407546245323)) (lf 3309935))) (node (node (node (lf 1187977) (lf 1116987274648551468) (lf 1187977) (lf 1187977)) (node (lf 1053936882281627786) (lf 1053941276368257076) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 7453232278088559411208) (lf 14698569875) (lf 14698569875)) (lf 1121531563521933496)) (node (node (lf 3422724115) (lf 1053958870366240852) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 9150566961834990714964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826911) (lf 8560027917512914272268) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 120407060603027) (lf 98959939239960) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1103473177566429196) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 8781343815899115896854) (lf 61029942616135) (lf 61029942616135)) (lf 3539277)) (node (node (lf 1351717) (lf 1026906484464451612) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 1103489672657010736) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 7231952430489609371686) (lf 15906480301) (lf 15906480301)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 85771235328024) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 9150638988642703196188) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871693) (lf 1103489673193881656) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 8560118003799113007142) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 614411) (lf 98965375107124) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 136347495383094) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 7305676339897124077576) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941693)) (node (node (lf 14161191059) (lf 1117009263874179083) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 9150611997831264501844) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913153249393488019486) (lf 6789194529629104635916) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195173)) (node (node (lf 1286173) (lf 1116991671687872536) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 1103496267310956556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108608643271) (lf 7674566193072293806102) (lf 128108608643271) (lf 128108608643271)) (lf 3293521))) (node (node (node (lf 1204359) (lf 123154631229464) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 9150539918246993887276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 1103512764549021776) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 8781478938181588418608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 3892756491) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 126451354222646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430036119) (lf 7674755336560062316552) (lf 14430036119) (lf 14430036119)) (lf 3318163)) (node (node (lf 117108525670547) (lf 1053962168901124186) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548465) (lf 9150639020528540401750) (lf 1548465) (lf 1548465)) (node (lf 123710025212113) (lf 7305586274501646270484) (lf 123710025212113) (lf 123710025212113)) (lf 3522861)) (node (node (lf 103914386137229) (lf 1053958868151468056) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638077639) (lf 1103473178237517846) (lf 15638077639) (lf 15638077639)) (node (lf 8781695141208057757862) (lf 7453367393773962166294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 1008905279020384308) (lf 12416589989) (lf 12416589989)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560199086184591867974) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 117657073008698) (lf 1695879) (lf 1695879)) (node (lf 1450157) (lf 1117015860944044090) (lf 1450157) (lf 1450157)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 47832447000599) (lf 1053967664244621323) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 1117015860944175200) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3506487)) (node (node (lf 53328528777241) (lf 1117019159478976536) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 1103490771094913056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908967) (lf 6494019610548032061466) (lf 1908967) (lf 1908967)) (lf 3309929))) (node (node (node (lf 581639) (lf 963864884028997643) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150548929844295155764) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 6125012661583527231496) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 14026940557) (lf 112159246647372) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 8486529206778466173004) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15101305051) (lf 6125012663782550487052) (lf 15101305051) (lf 15101305051)) (lf 3522841)) (node (node (lf 31337759285257) (lf 136347495825419) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747289283) (lf 1103478674856214536) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 7305739396888977145876) (lf 128108474425509) (lf 128108474425509)) (lf 3260743)) (node (node (lf 3422904355) (lf 918820093407363100) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 1103490771497566246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 8560199065293870940192) (lf 129207851638955) (lf 129207851638955)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 98965375057944) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 1008900880973873196) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886822541) (lf 1103503966845255736) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143398363182) (lf 8560081977201117233194) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1663115) (lf 981883680853491723) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 116555749425206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832803989) (lf 8781442887394336833544) (lf 14832803989) (lf 14832803989)) (lf 2023663)) (node (node (lf 12013756563) (lf 1026938372113596502) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 9150639019429028773972) (lf 2039993) (lf 2039993)) (node (lf 15101321435) (lf 7453313345080875483148) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 18143888187405) (lf 136347495350296) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 1103469879568367636) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 6789149499130388987926) (lf 131407277777063) (lf 131407277777063)) (lf 3424597))) (node (node (node (lf 1335435) (lf 128652189450264) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 981879284283686956) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (node (lf 7583965233) (lf 8781532985775163473976) (lf 7583965233) (lf 7583965233))) (node (node (lf 7527046286980775231620) (lf 123154631229494) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 136347495825462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 8781587002582412951560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 117110136348821) (lf 1117012562409111563) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450145) (lf 9150593986731289870426) (lf 1450145) (lf 1450145)) (node (lf 123710025113761) (lf 8781325800401094754324) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 8117414157133615939724) (lf 117655261069336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908933) (lf 1103490770423824406) (lf 1908933) (lf 1908933)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 85770967580700) (lf 9463472261) (lf 9463472261)) (node (lf 15637880997) (lf 1116991671687888948) (lf 15637880997) (lf 15637880997)) (node (lf 12396716473473078771728) (lf 6051207670890045292552) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859763) (lf 8560289163674697580624) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 125351036928011) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1117019159478976570) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 8781316788803793485836) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 1117018059967332363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 1117018059967430756) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7453223277486374420500) (lf 15772442819) (lf 15772442819)) (lf 3473723)) (node (node (lf 10625756950164884652048) (lf 8264916049926136627228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206509478091) (lf 1103473179177041956) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 7305739400187512029210) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 1630343) (lf 1008900880973791243) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 1008905280094470196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 6493974564656153624584) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 11879587985) (lf 1117004865827602443) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 9150621000632472748108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305045) (lf 7305604284502109274124) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 10330428896601853558792) (lf 85769423388696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15369609413) (lf 1103492968507588616) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 8781478922788425629716) (lf 130307497435301) (lf 130307497435301)) (lf 3195211)) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 8560054952304818077732) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3892510731) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 1035922479140782124) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132620) (lf 1103496271069052996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 7674674290458467172394) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 1035926879670681652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 1117010363385823286) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232641372183) (lf 8560117987306438590472) (lf 52232641372183) (lf 52232641372183)) (lf 991345)) (node (node (lf 29139004497941) (lf 117657073221718) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 1008923971792142422) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070935) (lf 8560226075896518934540) (lf 14967070935) (lf 14967070935)) (lf 3162411)) (node (node (lf 1279039888305586188) (lf 136347495383064) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127008023044291) (lf 1103478675661520916) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 7674638250666331865110) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 1597603) (lf 136347495104523) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1008900882047959084) (lf 11208532105) (lf 11208532105)) (node (lf 14966989007) (lf 7674476113383164837896) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7674755362948341383224) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 9060614198) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1117009263874179130) (lf 3154468903) (lf 3154468903)) (node (lf 16711950551) (lf 5903624713299868942348) (lf 16711950551) (lf 16711950551)) (lf 3227913)) (node (node (lf 954862087519248530) (lf 1053965465221333003) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1597507) (lf 1053962167089184858) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 6493947549655459119124) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424565)) (node (node (lf 2214846487) (lf 1117012562409111576) (lf 2214846487) (lf 2214846487)) (node (lf 1712265) (lf 1103475377529241626) (lf 1712265) (lf 1712265)) (node (lf 66528037642341) (lf 6493974574551758274586) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 1116991671687921716) (lf 15637815433) (lf 15637815433)) (node (lf 15101206735) (lf 6789077433839769534472) (lf 15101206735) (lf 15101206735)) (lf 2007269)) (node (node (lf 3288473609) (lf 9329049658) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 954875278705459276) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 6789077436038792790028) (lf 122610245066955) (lf 122610245066955)) (lf 3227925)) (node (node (lf 18143619768341) (lf 1117019159478976523) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505150469) (lf 1117021358502314090) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139264581) (lf 7674611227969055965204) (lf 57731139264581) (lf 57731139264581)) (lf 3547567)) (node (node (lf 123705863938193) (lf 8412526031313100505116) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416439491) (lf 1103489671851704356) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545428901930) (lf 6789149504627947126816) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3162479))) (node (node (node (lf 1188959098322862084) (lf 1053936880133685292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 9150611980239078457396) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134467) (lf 8560009900915381501960) (lf 14430134467) (lf 14430134467)) (lf 8121147497)) (node (node (lf 1204243) (lf 1008922871206674443) (lf 1204243) (lf 1204243)) (node (lf 11437233557518980268054) (lf 963886876006727764) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14832803997) (lf 7305631306099873546252) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 50031738724379) (lf 1008900880973791256) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543813) (lf 1103512759717183496) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 5903651740395191353366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440973)) (node (node (lf 12013887651) (lf 1008892085954936860) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 1103496269324222506) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 8781587017975575740452) (lf 15906726061) (lf 15906726061)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 116557561364504) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 918828889500385324) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1103512763877933126) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 7305739412282139934768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479126669) (lf 98965375549492) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 1117015860944044086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134471) (lf 7674728314962298044424) (lf 14430134471) (lf 14430134471)) (lf 3187075)) (node (node (lf 46732801187861) (lf 1008926169741606923) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 9150611998930776129622) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 6124994653782087483412) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 88521223348365) (lf 1053954470104891416) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630405) (lf 1103496267847827476) (lf 1630405) (lf 1630405)) (node (lf 131407143297191) (lf 7674674279463350894614) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 1053936878321745964) (lf 15637815463) (lf 15637815463)) (node (lf 16040714443) (lf 5903624711100845686792) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 8560289150480558047288) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 136347495350283) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 119854284357690) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2040021) (lf 6493920523659648335884) (lf 2040021) (lf 2040021)) (lf 3178765)) (node (node (lf 1237015) (lf 123154631360608) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1035951067114553440) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 6051252713483388846100) (lf 7181492323) (lf 7181492323)) (lf 3359031)) (node (node (lf 6375596055) (lf 1053967664244621336) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 1103473178908606496) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835916005) (lf 6493992588950267789338) (lf 136904835916005) (lf 136904835916005)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881714614408) (lf 954862084565925940) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15101206673) (lf 7674521149379438624776) (lf 15101206673) (lf 15101206673)) (lf 8121147495)) (node (node (lf 5436219409) (lf 954875276826345483) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869924) (lf 981896876469731404) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 999920078253867162) (lf 7674521151578461880332) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293463)) (node (node (lf 31338296188951) (lf 1117021359509012586) (lf 31338296188951) (lf 31338296188951)) (node (lf 11953940565911115702276) (lf 1103469878763061256) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1603338648727339044) (lf 7231916391796985692180) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342661)) (node (node (lf 1335331) (lf 85769423601692) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1103512761596231716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900334283) (lf 7305739403486046912544) (lf 130307900334283) (lf 130307900334283)) (lf 3342703))) (node (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 128654337392778) (lf 9150639001836842729524) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 1812127763) (lf 116557293158484) (lf 1812127763) (lf 1812127763)) (node (lf 11437512781245968597014) (lf 1008922872280514644) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332690034775) (lf 6789149493632830849036) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 85772310036618) (lf 1008905279020367896) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412670172895966150788) (lf 1103475376589717516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 6051252714582900473878) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 55528894275619) (lf 9150611967044938924060) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323595) (lf 1103490772168654896) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 7305739406784581795878) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 94560952975371) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 1116978477548830748) (lf 12148056227) (lf 12148056227)) (node (lf 114912724033677) (lf 1103490772705525816) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995278) (lf 8781478932684030279718) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1155211) (lf 918833289358835764) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 112157702848566) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681532436) (lf 6789194527430081380360) (lf 186922681532436) (lf 186922681532436)) (lf 1810621)) (node (node (lf 10403111059) (lf 1117009265149542484) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 1035944470044786772) (lf 66524279119897) (lf 66524279119897)) (node (lf 12913148743045081579550) (lf 8560081960708442816524) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227941)) (node (node (lf 18143888236565) (lf 123151745204248) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 1103509461450686476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 8560009908611962896406) (lf 128108608643239) (lf 128108608643239)) (lf 3342673))) (node (node (node (lf 1335431) (lf 125351036649483) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 963864885774172204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 1103509466953613406) (lf 6375989323) (lf 6375989323)) (node (lf 7584161873) (lf 7453367412465659838520) (lf 7584161873) (lf 7584161873))) (node (node (lf 7526974222789667537028) (lf 9328607286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1117019159478976566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609976631495) (lf 8560199052099731406856) (lf 122609976631495) (lf 122609976631495)) (lf 3326211)) (node (node (lf 117110136283283) (lf 119855828041818) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548449) (lf 1117010363386036310) (lf 1548449) (lf 1548449)) (node (lf 123710025212065) (lf 7453160227091591118868) (lf 123710025212065) (lf 123710025212065)) (lf 3178801)) (node (node (lf 6936696433977169445004) (lf 116555749425176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1908935) (lf 1103478675795738646) (lf 1908935) (lf 1908935)) (node (lf 9076843046387410583718) (lf 7674728322658879438870) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 1026919677798301748) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192781) (lf 8191020976244990836744) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 8560226107782356140102) (lf 2023635) (lf 2023635))) (node (node (lf 113259362467974) (lf 119852807700491) (lf 113259362467974) (lf 113259362467974)) (node (lf 11879686289) (lf 125351842578490) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 7674512144379207122956) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 125351842578443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 1035953266137808996) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 7453205263087864905748) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 53328528777233) (lf 128650377510936) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385788735498) (lf 1103496268653133856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 6789167515727921758234) (lf 16712016101) (lf 16712016101)) (lf 3342697))) (node (node (node (lf 1122439) (lf 963864887586111532) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 981883682330198068) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 7305604282303086018568) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 10805715081) (lf 112157702848523) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 1026932872743518284) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853205) (lf 6272586616372495335436) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 31338296188937) (lf 136348770959472) (lf 31338296188937) (lf 31338296188937)) (node (lf 125907840311491) (lf 1103483072902791176) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 7453313349478921994260) (lf 130307766132933) (lf 130307766132933)) (lf 3293511)) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1103496269055787046) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690250) (lf 8560289137286418513952) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473779)))) (node (node (node (node (lf 548875) (lf 9060139032) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 94565516623916) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898132676) (lf 1103509464403476536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 7231952432688632627242) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 981883684142137396) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1117009263874179126) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295802005) (lf 7231952413996934955016) (lf 14295802005) (lf 14295802005)) (lf 2023647)) (node (node (lf 14161240211) (lf 1035945571368353878) (lf 14161240211) (lf 14161240211)) (node (lf 172627285393450) (lf 1117009263874408532) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321431) (lf 7674674273965792755724) (lf 15101321431) (lf 15101321431)) (lf 3227943)) (node (node (lf 1279039888305635348) (lf 112155286781976) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14430101703) (lf 1103472078591655956) (lf 14430101703) (lf 14430101703)) (node (lf 135805324288199) (lf 6789167513528898502678) (lf 135805324288199) (lf 135805324288199)) (lf 3473749))) (node (node (node (lf 1597579) (lf 9060614168) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 9150566939844758159404) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 5903588682303826657288) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7453376419664914595896) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 125353654517814) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 112157702848570) (lf 3288719403) (lf 3288719403)) (node (lf 15101255893) (lf 8560289124092278980616) (lf 15101255893) (lf 15101255893)) (lf 3383707)) (node (node (lf 117110136283269) (lf 1117012563684425818) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685025441) (lf 1026940569324912730) (lf 12685025441) (lf 12685025441)) (node (lf 15101305041) (lf 5903651739295679725588) (lf 15101305041) (lf 15101305041)) (lf 3326257)) (node (node (lf 8117414155484147122316) (lf 1117010363385823256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613961) (lf 1103496267982045206) (lf 1613961) (lf 1613961)) (node (lf 62129454243941) (lf 8781587010278994346006) (lf 62129454243941) (lf 62129454243941)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 85769423388683) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 1008905279020417076) (lf 15637717129) (lf 15637717129)) (node (lf 12396716473473078755344) (lf 6124994647185017716744) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1728691)) (node (node (lf 3288473613) (lf 125353654517818) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 128650377510970) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 5682272791614206427148) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293455)) (node (node (lf 10134634630) (lf 1117018061242564708) (lf 10134634630) (lf 10134634630)) (node (lf 55530505150531) (lf 1053968764158951526) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 6789149498030877360148) (lf 15772442787) (lf 15772442787)) (lf 3506491)) (node (node (lf 10625756950164884619280) (lf 774704905331245084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410282221763) (lf 1103475378200330276) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 7453313352777456877594) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 9150593965840568942644) (lf 32438747488291) (lf 32438747488291)) (node (lf 14295916739) (lf 6789122469836043321352) (lf 14295916739) (lf 14295916739)) (lf 2023639)) (node (node (lf 14027071633) (lf 1117004867103031372) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 1053954470507790412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 7453178237092054122508) (lf 15101305037) (lf 15101305037)) (lf 3326235)) (node (node (lf 10330428900450345598984) (lf 1116978477548142616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13758931077) (lf 1103496267042521096) (lf 13758931077) (lf 13758931077)) (node (lf 9003074085041039229124) (lf 7674728321559367811092) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244363)) (node (node (lf 11476983971) (lf 963856089681149980) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1103478677137915946) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 6789194542823244169252) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1053936877918699564) (lf 15369412773) (lf 15369412773)) (node (lf 8707854107422429315212) (lf 1103509465208782916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 8560118005998136262698) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 1053941278180196404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 119854284357686) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672278) (lf 8781478916191355863048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 991329)) (node (node (lf 46731190542357) (lf 1117010364392734806) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548469) (lf 9150593984532266614870) (lf 1548469) (lf 1548469)) (node (lf 14967070927) (lf 8560289126291302236172) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 88521223397525) (lf 963882476215304216) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023109831) (lf 1103483073708097556) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 8781442895090918227990) (lf 127008828350631) (lf 127008828350631)) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 136348770959384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 9150593961442522431532) (lf 15637733541) (lf 15637733541)) (node (lf 16040730831) (lf 8559919828922833928200) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 8560199078488010473528) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 7516635147) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1008923970718318650) (lf 7449468971) (lf 7449468971)) (node (lf 2040023) (lf 6051198665889813790732) (lf 2040023) (lf 2040023)) (lf 3260681)) (node (node (lf 954862087049461892) (lf 1053965467436007520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4765294659) (lf 1117012562409291866) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 6789095454835348815892) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 6375612447) (lf 123152819290136) (lf 6375612447) (lf 6375612447)) (node (lf 1908873) (lf 1103483074110750746) (lf 1908873) (lf 1908873)) (node (lf 1621357445551800420) (lf 7305631313796454940698) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 15637880969) (lf 918833287546896436) (lf 15637880969) (lf 15637880969)) (node (lf 15101206733) (lf 7231799291609604079624) (lf 15101206733) (lf 15101206733)) (lf 2007253)) (node (node (lf 5435957257) (lf 136348502523962) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 9150539935839179931724) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 7231799293808627335180) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953868503918561476612) (lf 1103458883646619656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 55531981545509) (lf 8560054943508725055508) (lf 55531981545509) (lf 55531981545509)) (lf 3178821)) (node (node (lf 15100813469) (lf 810733702350274588) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461699) (lf 1103490771363348516) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630361895557480490) (lf 7674593220167616217120) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3244399))) (node (node (node (lf 1188963496369373188) (lf 94565516541963) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 94569476931722) (lf 1035926877858742324) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 6272640657369000624136) (lf 14430134419) (lf 14430134419)) (lf 8121032761)) (node (node (lf 1543675923) (lf 1026937269984591883) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968695334) (lf 9150548947436481200212) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 85231410240267290920763402) (lf 94565516541976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377247941) (lf 1103463281961631756) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 6272586621870053474326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 1103509463463952426) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676941) (lf 6789167522324991524902) (lf 15906676941) (lf 15906676941)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 119852807421963) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9150503889449974857772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 1103496271471706186) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 7453313364872084783152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 1116991672695062580) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1035953265466703926) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967038151) (lf 7453376393276635529224) (lf 14967038151) (lf 14967038151)) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 1026940568519524363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058205) (lf 1035945569556414550) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 6272568606372032331796) (lf 6510338129) (lf 6510338129)) (lf 3440941)) (node (node (lf 121506840682645) (lf 112157702848536) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 1103509461987557396) (lf 15637995717) (lf 15637995717)) (node (lf 135805189808295) (lf 8191183113528157863958) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 9150638997438796218412) (lf 12416508041) (lf 12416508041)) (node (lf 14966972615) (lf 6124985639985762959368) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 8781695115361749106744) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 136348770959414) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 1117012562409111610) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2040033) (lf 6789068428839538032652) (lf 2040033) (lf 2040033)) (lf 3195149)) (node (node (lf 30238247673875) (lf 1117015861950873696) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624713411) (lf 9150621011627589025888) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 6272613642368306118676) (lf 15504023779) (lf 15504023779)) (lf 3408183)) (node (node (lf 1318945) (lf 125351842578456) (lf 1318945) (lf 1318945)) (node (lf 50032947060803) (lf 1103478676466827296) (lf 50032947060803) (lf 50032947060803)) (node (lf 15638257893) (lf 6789140494130157486106) (lf 15638257893) (lf 15638257893)) (lf 3539301))) (node (node (node (lf 73735) (lf 918828887084204043) (lf 73735) (lf 73735)) (node (lf 1044936279761125512) (lf 9150539922645040398388) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1008921229322190992) (lf 8559964864919107715080) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147479)) (node (node (lf 9731940489) (lf 963882476215304203) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869908) (lf 9150566957436944203852) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 999920078253801626) (lf 8559964867118130970636) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 31337759301641) (lf 1117021358502264843) (lf 31337759301641) (lf 31337759301641)) (node (lf 13758931139) (lf 1103472077786349576) (lf 13758931139) (lf 13758931139)) (node (lf 1603336999258325028) (lf 7453277320681902964756) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439)) (node (node (lf 2617548835) (lf 1116978477548355612) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 1103478676869480486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 7453313356075991760928) (lf 131407411962059) (lf 131407411962059)) (lf 3482023))) (node (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1116991671688364084) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 8781397851398063046664) (lf 46734814781461) (lf 46734814781461)) (lf 2007261)) (node (node (lf 10134659219) (lf 116555749425163) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9150593983432754987092) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 6789167508031340363788) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 981870491076804746) (lf 1026919677798285336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1630279) (lf 1103478675124649996) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6493974572352735019030) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 55528894341157) (lf 1035913683719208988) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 1103496269726875696) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7453313359374526644262) (lf 1957999) (lf 1957999)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p33960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c13d415380d2054a053c087014d029604380a48157021c055415180d205422b7c6550add15de32a85768ae719542b945758caa15d2248c65709210bb632c82ec85e3196417842eb8cb20baa33dc6530cf539660448e5882ff02240bf417d811205f2729c06b1ca53cbe14f86888e2b1c5413940719e5e01c27c4c08101f2061c0bb4f878a9a00da7c2c5f30d113e0e39b87218fbe1c8277dc5410bd906a62fb8688834f06a434381a69a8f17ec1524cf799ee06240c38cc499ef33dc0c58d468e2f3bec38b4f818bf6103a73dc52d1cf53dfe34c81ce80f3035403c4f7d8a56076a1ccc06d07311c4617987108ee31d4c3b846e78ffa1b9a7bdc07f019e0a1c02280929ef300cc1be4f77806a0df27bac43f0b553dce2ac8b46844f018c11346cd8a66076a05dc6cd01753dc60788433018d3dbe0788f6d886a031a7b5c05f1dd53da6312844a9ebb01b47ae4f678ebe1ac2746c05f1d193d9628f844c9e8f0cec7a34ef39de602ea76ac2b51da93d8e0788f5e9ec31d843b6c7ff0ed93d7e04580c687c302341f04f5d894a0542363c05f01761b1c3fe86b100ea001c76b4ef58a3e140a3b1c0bb1dea0522365c0bb0d8e1b2c3fe87ed0d621d8c039800907013d5e05d86c70d961ff43f686b10ec63d5c1c043e5811a0f927adc06b018d3d6602f8f57801201d2014c02907c93d5601d80969ea7035421286a09d1b0b047468ed49ea3107402f833b07053d3e02f83829e9b1df422540298052031a368c6d101753d2e05d86c70ffa1ac403a4f4980be056c0a44f478b9e0f1a738c5211ce13d1635a87808d43017c3504f438d8e02ea76bced7044d1f8e40087e30c753ce602f8f389e831ad43954ecf9d9e01e279fc15b1e7b034c79dc05f00f13ce601f80709e6f056c06982b10e213bfe02f804100e53b86290844c8e23017c77f87af0e22089400880071dc13bfe02f86b90dba3bfa779cef304553b8e00b80bb1dc61a7a38dc7af0e353cd603484a102a11d6e3f6875a9e6703fc0a747698ea61da2798cec31e411b2636480ba9ce302ec2268e710d8d3cbe78b81c89e5b017c065809300e63cae35a86c09e53119c27e84ca84e3020c138474990021d22793c7870ea61b12786c08701c60a6c7864f25872612b23cfc8010f3d1fce3fa87f28d9f1b3c05d478b90021e2a791c2cf05bd3a2e16783108e2b1c5474582bc9e430b3c16e4f1f86663b360708ecc9e3b10dc063470b81be1c2a78dc1751e25053e034814e9e270b3c7894f198ffa1c52387c7ed0e1d3c5e37f86b58fda1ad278ac06101763bd40a64f1385ba3afc188474790061d1a788c7171df60afa35fc7ff0d7d3b4676882be9e1f157476dc63b1db61ed2786c05501493c2e3ff87169de73bcc3874f0383ae0cca777c0631e051c2e043804d01491aa6026804f035d1a963b480bb0d521b4234ec70b0e221a7435286b10ece3bba784c6cb01751a8605d86c70d961a7435086b10ec63bbe77780749e0f1fb43b14f058e221ebc3b34f0383c6089a780c33b092a0e1a77fc071000a051a77ec093057a1afc77dc7ff0e513be60468ef78862031a778cef101751b663f686d89deb1b64779c7ed0d953bc636686db028d1cb6352872c9ddf00241c14ecd810e067476646d78ffa1b5a776c061007e034c0ad8eeb80e23b3e05d8ecf0d611bb63ec86ec9dbb3b743854ee98372051a773c7fd0e151ba63ff86e88ebf1ff43af4ee582f202ec3748ee38ffe1b220c0c08903013b860a380711dbf1b5c76ec7fd0d611b4e3ff86d29db7200c3f04279811609e2740c08d1d013b6635287108f9720043e54ed78e2202ec35286ce830702240c14ed583c608920c1c10703053b4e15e8ed181761c9c767c7fd0d8d3b3602980a49d97085c5764ec98112060a75fcebf0e8d3b1e0f881f30ca13a7e18d84f71d3d3b160ba818e9d871fc4399c8010e653b060f680368e7b200c39e4ebf90061cc275ec46509053aee0a282f88fcb1f9431d4eb98dea1e363fa878c8f3b1e7440186f09d6f0514355c4cb0f3e1aac75ac797092d1b8e07783328d5b1ab437146af8d5e1e742644eb38f4a1ecc3a74eb18f123abe401879c9d5b13c40d64eab8f121e5640187949d530b7c753c7390d5a1e442414ea585be3a8e37a87358fea1cd2750c667092d154601880330aa13a7e0e9809d03593a763338145092d39a631f8e689d370c6c3444e9989e617dc1bb840e9d2f0d5c00b87570ffa1a6a74ac46309010a560f4829504ed3a4e25584a702213a4627781da9cdf0d047374e8f811a10e41a083e495db1964184831705d52b965728ae995d216bc2da8aec95d32bcc2d88aea95cb2ba457385b315c9000600380010562089c15f8e8d8e163a2e3fe87269d130c643444e878182076a742c7650db71f6436d458f8b0a163c3284e838186031401b41ed83d607b43284e8188760f9273fc443018d39f627784149cf710d428d4e7981ce076a3d4c7fd0f5139de07f81329ceb13bc20c4e7388921d7c738c7fd0ef939be046843907b9149629286889cdb087410680369cd717ec32084f706421a22734c31b09ee1a22733c1ef04ed39961e085d48f6f20043db4e638c8217ec730c4ef0d11397e1e084ce9cbb16747294e5b88aa11740634e59821e05fa72bc46f08e200da72ac2d3061d394e0f7822e9ca313f4727c4670991) (ReplayFast.packedGroup 6 0x2a284cc0ed018d0a46148909783d209da84ac53b0abd424e729825ca1230fac1f48cc09fd73fac1c0508f8bde17cc1ee508d88821a4a845c0ef01c2331a17ec41f1ff20e1217ac2f50c660bf2724c5cf1c91422601d83eb0129421e26283c2a10b016409b50838b3a08ba840c5cf078941fe37686c3012941f67a2844aa0f73d5436050798be617a283bc10d20eb1454764507381ee03f465950718812117a837c10d1d9141b634f86b28ec701843b14717858e0c642fd809f055109c615782bd0e2e09c2835c2af03c20a041395069885a15ec1c150678c4a0b02832c4a520c7041c0a85061853a417e07180a8a0bb13dc05181b0a0b71e3c3dd90598a72157282bc46309053c3e29c8f0ea0ab11cc26e413b820205f209ac13b003a04d2829c55b0f721f32828c0e50151413e39d82dca09b1e8c3bb83f4a0971e2c3db855b0c6a1202824c46d0921411e18b821705e141163c68480a0870c5c3445041862e0bb281fc3770ae940f675f8f22a0771e343a5503989d20f4c26d50378a8a00da81ac081010a403423290338f4240c63c68482a05f0db420c502d8eb21dfa815c5450a8600da80ec46d09b507560ea80c692ab06fc29a4951825a0bba499c951203a24cc25f8954a05304740c950278e4a0a32812c7470de1408e2a08570a0431ddc3d1501f859e0c5280ec69912a1406e0f4827aa033021403f9012a02f02140419010a02b0c241785013888e0fca4aac69512a9404629d85d6a01f0c3433d500d88ca133a805c0630ece3c1c76c8f09001a089a804c08701c2031a74fc4f71d3e0c6c06380870359401e3428687081d401627484e0a007015c053500187c20f9419f8e749fff1afc3b04ffd86763fee1c18ff99ece01d272cc43f094e396426b81d50a353fde0778f6c829b018424a87ed1d0a05327fac0411fe7035403a4ff18a8e179a7f7c4f103613fb602083831fd73d9c0394fe9809a029a7f3c4370c313f96083814e8a27144c23984da9fc7041c0be4fe18bf6105a72cc4d71cb1142623984e50a12136a7efc101032e05f27c3c0d1008e0fbc04b4efb8be23bea788c17d0302043c26d4e49850207847884e438a9e3e1a720ce43084210ac7204e439c92107c7214fdd8066040c08283990b27164c2cc8650865f0cbc19880ed1d9a0674029829d0536029c7dd84f30cae3f6a1a2c4f50d110d0e1a283430ca11c2618f82ea8d471c243514edd9dba089a7edc32f0d113f6609b84f503593e4614e8f909faf1f543d084c89fab10fc1cc4fd388421eca7e8c02b029d3f3e34c89669f9b00ec1f780731f973cac04a4fc98be617b27e3c6150d253f162a0856e9f8701a40634fc18a72157a7dfc0cb007601ca7dec6b500ed3eee099813b02060baa7dcc5470bd93ede19b83809f6b124c0a84fb380d23c727d8c03b031201c2774c2f31dd13ebe113801507051826158857d0c3e182278bcf1703953eb6167830e9f570fbc04a4fa98ca61a227d3c49502993d363d98f4c9f4b00c410f4fa38f5e182a7d0c4a102a53e7e2f685410a9e087a7cec4f30d113e6e0f6821e9f3300fc03a4f978ad609827cac6a70e613e4e19b83829f2310240544f8f8cde1a4a153c441018d0a8e153868505453c461578f1104e53e363be8448853f0154070829f1f1706840524f7180620424176821e9ed30db42fb8e690add3d5635a80729ea7039420380a89e9f1ad479d4f498bea0aa27a3c0830502078438a4f4380aa0a8420680a89e5f0a847974f3783761eca796c66f0a1e1a4a780c73d0e611c6606a82af007e0a040f082730e323bf635a80749de73c141c1407980be01e238ac2af0e293bb603f8efc9daf018c76b4ee180c63bca748c0dd1ed13a360428f5290070ac4746469d80ca1a72400c1b51dd91ffe06b84488ffb108477047f5810a3d1a3f6c4271e011fae03f8f2c8fd313dc74847e580da3dc23efc1b51e911f760da8f368fb7107c7a747d980fe3d5203ac05f00e901de02f807680e7017c0394177810205da112c0630449025e03f809684e7020c1394179810205e21c1c0650705024e03f8092878b02141e2438180ca0e021c3c065070d0e1603283848453018c114422b80c608aa0a6c061029905260308148829701840a5414780c2051a1e1c0850785025603f8094878f02141e347d58fea1f923ccc7f50f311d063fa87408f731fd43dc46f390021bca3e1c7ed0f851c1e3f687068dab1fb436a47b38ffa3d0a34dc7fd0d351dae3fe87d48eab1ff43b547518eaa1d4239dc7550e751c963aa87248df71d5437d46e58eaa1b923d2c7b30f491e6e3d9879a8f231ecc3c847798f661de237cc7b30df11f3e3ef87ce8eef1f7c3bb47bb8fbe1eea353c8030d4d1f2640187c88ea71d4c3ee47c78ea61f1a3d8c7530f611e1e3a987868ebb1d4c3ae47af8f5e1f6a3e2c7af0f891c263d787088f5b1f643d647018fb21c0234fc7ff0d3d1d663ff87588e0b1ffc382463b8fd618ea3f3c7e90c751f863f3863a8d4f1f8431d40178d4e005a351c6a3002d1a7e34f80168d371a6c00b407181a6017c0384ed580c63b52774c0fd00c23ba27c4c1b31f110a56045829487bb02341ee40ad810e02b2054c087015115c632a857085df19641774e5d80d639721efc08d07bd0f8e04683e2845f01ac117427d811609f213bc08b04ed399e0458e6684f7)) (q (ReplayFast.packedGroup 6 0x2024497817510c608bc66ec5470c2217ba66bc087011602246738175101224ba456c1c7115a3f3a49bc5bf0add2496451811d10ad248618b82ea9223044c24148fb91f633741f48cd691f70fac1f68da6916706cc7d848ad82362216334885b8b9619ea41cc839115a1a6445c4839838e12fc45f41c7838e1a5445c41c78236071c42d8839124a207432b88b3110a13b485c4885910a1a22459c695103a021c044892902ea23ec136895b0be623a404888b319d123ee34a808b011223ea442c685062e244434a8885011a021c00d808b011224a444e895b02ea0c0c7cf8ce9050a36fa442c6950116022444249118d2a022c044826d110b22741818dc702ea24a242dc1c71072216c49290b902363f4469f88850d2a022c04488671252256c0ba826d11f7371c459c3051061221634a80c3011a021c017808b005a02244748929012205d4673886304da08bc4ad86110a8e423c2f5486f84da371a433c08d010e17cc442485b838e20e485c84e509de216c492826d0d2a23a434a808d010e022c0488d01078224a242dc1c7107242e427784e510b5218e6748ccf05e6339242dc08d010e00bc00d808b01121a54428895b120224a44748efb02ea02441be894906a233aa3f3c7e710971e44240483984ce42e2416c7910fcd209627b841490371d440ba83109013139469f41c78d2a21e208dcfd105fe0c34699811b1036209442d8309105a202427a81c69013216440482d310c6046416f87310e721cf43c888431096120a416c30910b2202416982ff105a218c4598fd8905b20b40e3c81d10d60c2442c8809011220e40e3811502ea34640a288670d2e12bc43748b3811a0224230846509c221aa442c4570829212e23288670d2e42f2416c26721752096162831905fe021c04582a9054617ec2fa85f903f61a544a4895b11d214ec184889d1e421cdc3dd855f0d2e0d4449e84b9120120863dd873690370c348548d32877f084c15143bd859a045416f426b859a0b7a0e3c02b00360c24098411b861a34cc7e8811b038e229a133c31b010e022486b41c78cc20bfc046802b0036022c1848817110a0b340e38131107e045416f87310e721e543c886971196099c461881d119212bc462814508ce125c68f8d27098a34c2133c08d0906415c23288c50a1223220e3c31b1b76075c853411b8612046c18d832b1b75046e195830d1a662494015801b061204c413f8fd1011a021c045802d011233c4136811b1a6234d46678ce102aa20b44068efb043e20a40ff8ce282370c346998309023600ac00d813119e209b40ba8267038e223a133c08d011242cc27084df103a436c488846109f623ec4598eab1059071e0ba802b003604c4678826d04fe0234043808b005a212c4108efb022a087c49081ff1a7a062465b411b8056006c0988cf104d6099c1368fd1011a022c0448683023624dc0ba85eb0bda1a4432584e321b9046e015801b026233c4046808700fa0224698880509da13cc69a8cef199e33848398061036a0554412881b101a071c08d83bd103a20821dec3bd077e3b8a69ac283050a06346da82451b6134c6043808919660a0c1428d35048a34c249bc84b09ca24da86fc69512b5437634a8928a1b70234045808909c2137c32586910bdd36ce29d855c9a7f0234044850d09bd33c60458db319e206240c58d3e99e336cc043808b1976061c67849258d2a2142425c9251095435e27881d7035943561e085d091130f04264484385a63aea40ec08d0112139c86a4805900a210c406811d1039210e08b811511112016402883b0232210a867cd191962062468d4ebb8cce3aea699c2ff11b622fc69990d710ae05d449790db09ce241c86782d3023a0b7c39c879120ae430448d50db91b634cc86b885702ea24bc45f808d011242cc26f84e1123613ec230846d120e3aac41b50d98e721e4482b4eab8cce051408b84971d56120a86bc08701120c6c86c90d7035943662788fcea1af075c7e750d188ca3f6608c8ea89e270b7c6dec73b0f2536ee043802b003602246de4d33810e00ac00d80891a66215c18d830911463c4c868887f1b760cc46decfd9034d36ee0468087011602246dd81ff129e3bec4b0826d19ce0a1c6e24dbb810e022c0448ce31b760a0c6de4f138612228c17f81fb1e25435623684e0a1a30c6c043808b01120a8c15583310d0606b2699d0d121aa0614043802b0036022c0448309106e04c44518115196634c41428d32a1ab0614043802b0036022c0448245061220dc09888a3022a32cc69a82831a65434645f82d321a221fa869c4671cbd434617f808701160c443a58735058a0a8c0fd8f21219f0c2445150cd8632021c04582c50551432e13683150ba643263e7874c9f9f3f3c4a150c78f76156a6d9c087011602246738db3031a34ca862c7cf0ba5430e01d8ffd884a3ff2818c46520621d2a492c17512494306046808908e642fe28a84e2a17b0234435850910dd24de34b8936a1771a5c43750b98d2e1a5449e50b78a7a1f5285ac7490e7d410e32c90429eab3d5437f50b3811a022423984e0a16300ec0398f2b0fb142be33082d3060642b616f90ab9e020be2854c69511a9429e34b88caa14b015c05441f783ea07dc32850a3a0a20c8405350a181e2117a84fc4290676160c1c3509d81fa1d8a84dc085084e1eca149c0e30526) (q (ReplayFast.packedGroup 6 0x1fc041885f0c460a2a42fc08500fe1c8c3bc862107e5170e2e185f711ce1a5447685c72165170e2e1808100fe020c47085fb0be621c44a3894510be0a2c89e87d30ea20c4c466485f81020214041871d1d5e1f242ea8ce30bae1a642ff89330c6a24c469f84cf0cd7143448f45c380fe020c2e1866b11ce17cc4ac88771033405c0ff90270fa519ae2fd88e68b87170c42f85f50bf6238c80b87cd0f1a19ac34a88ec8cd712dc46f84bd11ba16e440c45c380fe020c0ff828d0e3e1c7439a87c9202e19ac31b853905ba24cc34a82ff0b862192335c08300fe07fc146871d0f92405c38f87b90aba16b42d785b512662194335900e90cb257c2f988ec90bf217c2f98873202e1f343c6886522871a5443e4865897a218425b88650b72201a8a0c95f22730c342e1c5c32179224689c913b112144e644d84bf227144fe31683f2a27b021404186230ba944ee34c889aa2731a5445046cb8d96000c0078fea9f1703847c551378c9a169a89ac5410be215c2899c0e5015544c621e85e30c311a767fd869ca25f145482a512d80b204e271bce371c7e173c70b512b86a24252894c9bf133e0d444d347eb80761faa26bc10f09ad449e03380df1cfd3fa606f8fe8a24b11b426e51238a9600da890c33907d20f0a88fc1ef04f54476025855906b1446e0f3822ea233015c0524ee3810203f40dc8ee2a22f3c1c1c04efd8b063bf288ac4f703611c1e36087070401444e2798490a223190431e84aca21f0664053510d88ca1202386c70d044d442e2868534a21313640bf452f8a5e1a22883c1bd092a0522882c18d22091a7e04181e30d3d44160668094a20715bc880c64b09213ee62bf82b101b2402c1c3800f002a3ee2640c2b1056a320287fcf1700e543f63588072a1f70a1c04b47f78fee43d272ac26d1ca943e60ad8d44a1ef1e4c39d82e4a1eb142433c50f387ce1f62777c1e31dad376e15a8eee986b32941f68c34927f3c5c79c4939927e1a5449c4db78cf21a9c3f7400b8eca3c1c36d8f09001605222d4c53f0ae116962d486450b4936662fd8e8899eb36640ad8dda99db33b46db818b19e933b60c6818719d943c61e985e6a1df17ec0518418a1db077c7dc509d86760f0a631c1b9213930be43d889f03fe252a616cc2d187a30ac0c48c3a985b30b4617818b18c530b60c6818718593fee00a80071ff543ae020807306b243a63ac86b2a1cf14e42ad4d1b80d2019c68d4d8f84da363a872c6b10ebe0e02871c5cb216543863c390dd8892436e34c844aa1af17e474450bd8cd219ea85dc5f90d1142ce334900e9fdb0cdc7f64f959f2a0b7243fc87f20b1350e7a082be9a37059468d8d43188636060ae8c389a8701a4033816318ab055462a4d1b80d205940338c4b187a0564637416582ca059c0ad81611a4505960b28d4302be346a0b2c15702ca360262ecc5d02aa3112854c48d0d114176190905c9a53056c0b08d28a14f13dc0ed508f89d61a22839c1190b72414e6de8f22a09f01b4035853f0b4d16e608c90568407077c3b087670e0a3b643e2820304520c0c2dc4fd98d6e1d941c0800900e53f462f185e50b413ee61588ed68e23057c388469d8d3a089a7d8c10d020606aa7bcc1df1dfb0ae41134edd88923ab677e87809b97151c2f74dc78c26151c2d04dc58802370619f83dc9b7f0acc0678f0889af135c7644db580c206f43674db1869219426d3c4d91cdd296e02d848f06f927a60ec845b0a69275619081ad1fde268e0808ec8903710f42ef834907bd1c5e3e787a28c671f2439845098cba197c33086330c6218bc34b86950a121f4c3a88a9b1526143c38b8a971506139482a817306211c5e7968aa5117222d454186170c220c3c18880c7155209b40b9817503b2283c4ee832101363ab2284ca9b15263cb428785ff0a122a9445c88b50c2e18440638aa90e2e07642e883c113ba2a1c22d8d328e2f2a0c38b881b0f4d142679685ff154a2a5c308850915520eec2e847178bfe2a9445c88b51506185c30880c702ea2aa486585d31cbe283c1328717150d1556398873b0d4e1fec2aa867892d727544d1896b023227a24d1c115023a268a4eac97f13aa045c52d479d89961e740c84d3f8cda1a4a69ec53b0ab534d631886331d5134ce27885349a6318d423f855e9a4f1a143418d1f835a06ac02980a8852b0a5477d4ceb87a6105a49bc53f126d339629d90530ba1338e300853d0ba1338619085fb01460aa25dac36306ea00da465c01d1ef1231602b80ac918702340458fb8915b37dc6ff85cf1c0d229e29d855d10ff413c3df421b810e022c2fc821b0555218e043808b058a12ee10782a2896b235434a88db096a1a6446541c7838e12ec85488da907f3b7403a48179c2e34441418e228977071c25a88cb0d32235225ac8a71fa20234043802b0036022413384b5107e231425d88c30266205c2318117028a3aac68c8d27219e13ec262853109be23220e3c8ad097e071a41cc11720ad071e45682671072071c08d8fd110fe215c43184ef176a34fc4974bb590fe259c277826710ae0b4c045802d011205d4433896104da371c6bb82f31b8208bc5da8dc90b1a08f46e586231b892ed6045808904da2ed4314861b1b8a432c192853b0d1217dc4a7486789de219a66bc4571cf9218e7e8808d010e022c016808911de024466b826d12c2) (ReplayFast.packedGroup 6 0x467e16f919f092d481e35387b51b6500a604680289d6b1f8c75a5205859a0c0408c82dea4070b3433387d4a40305cc0d54fa580b23e928ffc11303f60bba8fec34d0abd47ee29d85d2a3f307fc45348858e661b82185c30b110947de21d851aa3eb10f46d883e4a28f11448a351f380da0a9a8f8c485224234f28f7c3c107e13ca60ff91768f33119c27e87991e510d0e1a18398a3db0d4488691210ac1212e1a8884a9d530b342328ea8a3d7014c09b51e9823245ba8f3c4430a35479623a9150a337466c72851e388760f828f0c2170ae5477e21883e0a3bb0eec1a6840ea3b73abc26551d98f421e348864e9d88ce13f474e51d78466169a8eac3750ae53c4e08c8f12a3a710ec1ef51d1a35e29ba8e7c697235947362ff8692a397046475e51c9823226da8e1c6712385471e29f8572a38b0e4c8ab51c38726169a8e0c7f10cf146fe3bb878ea37b1a0c8ddc1ab035e038405451b988ca397a8dbc2190aed46d61b691b38b9215ba8d8c2cd0cc20bda8bac43b087a45d28d7c69914fd46b634a8a6ca35714f430085d29487198432f8a42a353030428d51a78112021c0d7514fa29e105a8d2c33f07bd468e1818307130d452623086392292124287dc5f721f5468638583b8a33f1ccc3cb47998f421e6474e519d867e0f8a8cdc7990f4146660a784aca32f07140c75195833612424c4c303060e26228c9c70b08314646166830105b93a96166811506023a940c9518f8a8a08242b8518d89ce11b402e80590921212e69e884b0f79462e232918988c62c4a8c3c5ad21793f361a88fcca30b1ebc3b351838232120a8c0c351209545fe0488194a2fb0384052517b8c7a18fc2d051798f8a1d9a8b0d1610f7940de16686650d4d0de62bb857106f240da8bbc2cd05b93c4e78985b8a2eb19a4349517380aa02b28b8c2cd06060b726d8c3471b6145be16f91610e7145b604883f4a2d7191c26e516980aa029a8b3c82105c5459610982a4a2c718e424251618f22121a8afc11d06a2121a8aec73d05ed456e21883de9a630474698515986a23a528abc6710b4145561a0843907bd454e812867aa2a319bc3285145863245128a7c3e5086210627d4c3191f5145368a686990d2a2bfa8a6cafd0d2e2c3a8a5c033004204da8a4c11305bd451e22c80c6a28b0b14156514388ea00da8a0c34907c944fe75f8faca24f1214890c7910f79441633685aaa1f70db449b50f7820e05fa877c7f10e661e2c16f90a38c72120a838c4570a69419e87b8482a08f084c2bb5027858a084c15649d58cca27527eecd6d0c4a35a27ecc4770ca13f36232900d1d6212027d5c0dd1e993e4639a87a09ee318f43444eed858e0ab276ecebf1e413aae3ea87cd0bad36fe1b6857486df0dbc20c4d318e7609aa675ca07023a2c3a4eac7d50f9925660f7827c928b09f4018817c9277040409c49358b5e21fa498c0d71db9248e27889d4923f03fc7b848f9819e3bb238ac0830e2923de06b8fd891eb01fc6df48e781ba419a17ec0d705f905360de814c91c711047ee48e188463a42401c0d51005237e043912691bb011487d469f80c61a7a466c4e919d52246072907090e303447d5486d88c63aaa434c0d11f991ff606d87fc8feb10943fa47ed80ca1fb2432c41d22412186021910490bf13dc87748418b5e41623ecc0e521451dee18490468b8703947c845bd81961f6210dc31d04350646448807f010606442de85f50be221dc4a381ff051a1c743a385c28ef3015410f477587c20f7c236833f092117562c1869c8b8719ec46945bd912206444ac85c307ce020404185bd10ee17f446985d5059e1d3418a45bd92b216f42e1467b8102020c80f45d5810a01fc04187210eee1f3c14683f50bae07ec1a685370a7a15cc2e089328b7b021403f85f9128e405c3e8877907ea0d4447f84b9097a24ec34b8964832322440c885d50b7a020404284fb0eea133449186990a1a19ea3bac5bd0b861e8c3bb9019108219ea2eac19109f6020404285d5099a1e8c3bb87748bab17c42fa8191112216f403f80830eea1dec39286990cf614342ea872310d11dd644885c30be201fc04283f50b7a406433d885f0eea12fc34a890490bf170c2de9019097219ea420c5bd10811dd61a88774832322442de81910d3219ea0c8c19111211c8e0ff828c832316f425c81910e461dd42f88841897e217a3bac4bf10c91c8e2de85c3010a01fc1a883f50eea1ee43c684870902046431a8d310ab607fc2d785b51266201c2fa91408323170c3418081010a01fc04188f90bea17c443088f703fe0a3439186f90ef20fcc2228535037e075c0c8884090cb1a544a6485f8d2a257a33dc5c30d06021403f8083126a17d42f8886d126207fc146871f0e3a1c8c39a8eaf0ef20fd41a6835111ea19ec248887102262504411830705c919ee040808508c211b4267891c8cd7075c69945d58cd624c22dec5c310be0204042807f0106219480b85d519c6175c2ff89330a6e18d469f85bd0d32188449883f30a1a1dcc48f8eaf099d16f633685f9228616f433d88738b4616841ce82330ae521962e1808500fe1f443bc83f50d2a406442f886510e625344a0835109722412439c08500fe1f443bc83f5203221c625f893106a212f447a48658bf221b425f887c90bf021403f808310be17543e987d10e4a1de489f828a90bf)))) (q (q (ReplayFast.packedGroup 6 0x14840e6532b80be035415780baa6531a0c34281ac93f316d44fc53278cae139c344532589ca13c40bf53238d061a1c1545279809a49e2990c05520a11abe232853b06a2156c1e086aea63f119c444531d8bee15da98dc101020a137298cc4f509214c5e0459288a62b17c48d9531385624c462bf92e29e0b3c146ed4dc9810602046e44d45885a175269cc0cb00e91c1e6618d45031234e2022c045050e1c1c46e48f9807623e2987c03102614c3601d8092a61703f40a4530981fa05e2983c31b03594c160fb8276a60710ec26c8dc0994332842628c9ea603130c28141d19eaa074297fc4c325fb10ec6e052fb836a056c03852f99e820af297bc33b084a0e0a958c43123493606048897886230b4c1884d1994123c8c50c416382c63602629d2b118a6310261dcd1902b630ea6c0c1bf02ca360462a52f581060204673470d856a1c32979c1b31af14bc64ee869513bd4bbe0aa815d197d4bb604182af05023b4a975c2af05814ba63ae86c4a5cf013c09b52e588720d041cc42038afe080c1c152e3a0160e0c970c00f002a3b5a96fc33f23a54ab62f892aca59314fc964470d8d3e1c3296ec3d320094b6e272850d09b94b6608e826aa5a70c349698a1ea5af03546a18074a5ab0b341818f129eef01747bb821ea5a71a5450e52d1883a112a8c3c05d043d0c361869186a15b0514166866721594b3e7f284ac8693192c26e84e10692474a966c66f0d261454965c43b07b94b262e08570a58f44e418685c71ca6096a962c0dd08423b4a961c05d24c54b0628a863089973acc26552bf8b0615f47184ef7811203bc77b4f4b80be3d2a95ec0dd057e112c95dc7870e5d49de01e80f9030e034c0bc927700e54ae61f4911c9dab0bcc76a4f6d81d6019c7b652b7884a0cec1c052b5864e1a227d3c1bd1f4d4ace072843107fe029c01083dca56305840ad8d20a04717c42e49022a55f17d42e48541042615c2956c5410bd144962739124985f30bc955c2c504b94aa61b885f9126d4a9e35b8072a54b1d6c1ac52a382ea24aa950c1731d15063e751818e9de710b40ef8ef2a53f178c1ef529d89ea3a6a94dc9390d32258a94cc473253124e68718938a5331454256529782ae055463a506da0da01d2780c2cd1e020bea94ac4950009409e18c902691ef107c47b48e78566239a3efc1550fbd390627d8e40a493028c924503f8bee40fa46ec0cf11b923362f988cca48f13ac923420b8bf2082a778c0ff02a124fe0308ef08827034c49f400b80c2002a208c4130d0610427f5c007002a10947fc83809de7160c7798efc8fbf06d4930400582b623dc36d87df002600147f55293858e031a885c4e522154a4618482eca5072aa425f9282a51f0c7410782eaa51b15bc8c78bb4a5170474791528981de3c72943cec51d463c8a942c1d9018d3ae6232811709063ae476252838d2a2aaa776c09b1dd94a062f48e670b55105e043808d082d49fe044808d09c149f621384c5213949ee3238649022149e606f80a886d3150c1b4856e8a2713ac28950c38196430a629c16102aa314a93bc6e90d6549d62cd8650a4e70c6c0eb8feea4e31194242526f856a1a72289c513018d49b623684711d91082e2a2820b0ae149ae0d881ad02024212736c05b026d37ae23a834a98df08747364123863e06c40d681231bd50a26136828898ab05946378c55188549a631985d2a4cf1cec3fd86789fb30da423784909c1719c47ec4deb811200da67fce0b1bd60a1c67f5263811a498a923c17b248d4996136830e90e3011c4385235962648d45925263867e00da930c0f7029139062138e40868f0d1c1ee4e6d863e39b2631c49518c5496e275847b02f6496c92fd1d309c1496e2758a8109ba0f7c0bd8e82a313291c8c48afa9cdb39b4928925aa4bb0abc746525b82460bb292cc03d00e5495e3e485d2a4ab042c3285253824600da928c2d505ae00da7a9c0571ea518c62398a80890318c4240524f82f61382412c0a310491b2e03286caa49b040c0828650a49717d4344502f89ee40ba924c4f71fc12a0627584da92470b3c1668a8083ab0754063809b1245491e23d84dca48b13c4344524388ce133a920c32101360b1c15450019cfa40041e48e80a47f00ac9155229a4521ed291ec5b10b6a29da91dc69514f548e61f48930a46f14ec2e84029887a00a291ac3c115b548ce2328463162148c629d87e6a45f0b348fc522da4320baa915c01b026e469a914c4670d4d489e2fe9042a04329040ff8a7e9d6f4084886491188c6199c0a28eb7092e05cc3cb81ab0f162442912c76d0efd481e29d81ff059a481a911c5110cd525560b584fb12a9488676d8840948f11942338af69313116c22980c68e2f1c5c72f497f9312291c182897ea243448416e521f875a097290ec6710ca2448e2a491228fcf19843f3454b8a9608b42d3436586ca124290dc7870e05473627d91cca3fb1ee439a82e505ba044c31b91fd092148661038215006d485e1c885a6a42b0d448b0912aa4272cec908c6991699483e7938448a41b18bc2ae520b8a321a4a3f3c2cd06061a9c3f385550fde0b742ac86789f2b0b341818f94a3ff1edc3c58db323fe120a75bc6671d6d36f66de8484a3b7476c3985209859a0c047894f019e020b7a355c4670d5544864109094a043448484a43f1a0420fc2357c6af0f69) (ReplayFast.packedGroup 6 0x224c44a93a90a7e225c99e83c110b2075c098883b097202444028cc4877f24bc431807d03ae313c43a880d077d21d643184b9100921ae418811510a10efe00d802b10c624bc0eb813112360cac1968087197e02346b3808b1aa24ea46ad83bf050621d443583c125a5313e00d802b10c624bc0eb8131123601f40448883106224a44288307022a0cac69b8175119d220e34a807c902717e4813480d91062034181881291070c1c1828882919f01f446785b511a924be85c807c923702f448d8089011a076c2728f7d09bd246e275802b103a0c6c431922a91f320740118087005e00ac00d802d026604dc275812291b7186434948af811a021c1b6841080fb01f44578fce80fb01f4061802f227212dc1cc48af897e22ba461c36b1fc122be46188af0c221c1a457c96111f2246c404892f04ce215c23388bf11b6071c0ba8311115e3acc26748af915e0f042fd88ee91f3230c1c9807c918701f4061802f09660e6203ec07d10c7218c0e34707811a022c6e5430d8c9219342d0413f851209b492b871c82370c640e3407d82360c3445188bf059a017c046808700fa00ac00d8837029e0c0447c88570262045413587310e7a1c1c195813f1a46359465f8d6701fa3142383c08d010e02240b28c4f0e0e33c486788c3065233dc0dc815b24ba350247cc18502360c3445188bf106e0c04015814f00de021c045802d0b5a0c6c6dd832b065a0984117857918b2384470e8d0b055e0a0c47c4c598b5a046c037826303f60c344518837060202340438c591b36430c66a4c59914620dc18082cd0056055c0a282e112361ce42588791120e48ac75e84eb125d04fe02f808d010e01f40448d791b9e33a46e6813f18a3051419d80cb00763fac8364c4f80de313c0ab81611ae9313e61d8d2e92af199c0a290aa921f14f4486c467206d230e33282f705f215fc87c411b9056046a458c64d0ae51c1e67687068237046c1df81c6896b08fc2d343bf810e022c1df411b82360c344a784b52772255a25ac30d0b5a12d4415c2c5038d12d6015814f129e24544b0853b0cda20dc45f808d011220ac2d285a70d22192c27184ad125e246c2338667028a12d40e382d310c61f8c451873f06020be2415c087011608d415181c69053192489b4349996e1564660411b823620a4016822f011a022c486882b18ee31ec4618c7f084a0cec2bd82b70c1e0d243eb482b811a00ac045857f12ae22c4487849302a220ac0a28c5118b6318415a84250676173c307918520d1243e2bf890e921b24342bf8957189e243e25b890e989f15fc458808d0056022c2498151105605146288c5b084a0cec7828382921b00b4117802b121a053c627490d805a08bc486869118f924360448c650372023463d833b084a12542628507222e1eaa461cc770b9e31fa45cc18903950d267838382823716b448a811b217a2584043808b038e0c644b382c505524c8c2fd88ef06921a4445c892f07822434461434991de16b448a89610cda023404485a1069224bc1e08c890c3e32a24adc87912b609b446a48b9811a022445c84de922b19b42a39340921b12e44778967018602f4046894308be111c65248c3920e253c046802f003623bc1be83510782326a45cc0c3017a00bc00d84e5103a13a422f837d077120a6046808b011216b464f8c8518ce20a489c894f121a1a0c46189610b9e328c3488ca1125e207427488b9120d243648a866d0d22243248ac08918ce02349d9490d811632140468c9f194616842e7854712c122e647793b7193122be0468087101224bc1e08cd711dd20a69d893bb005620a401585af029e20c445c8c59028a12dc48a4829896e20a40a7890d115e051462c53bb929e4ee62d78966a76f00bc00d88ef06fa0f0440e892e99330d4464c53b588e6138a9d9c4df194224ba9d8c957005612dc4158151121e31640a288b086f317dc1bc53af806a00cc16c53ad8bee15ba901c4670782480c3e685d0a20313cc1bb9101207d4016019847902fa40129d5c3cb0a16136a9d4c08b011a3bea9d3c2ab01c6029a9d2c5151f1d4e8e34b869515354e8629081b7039d4e7e34c89b8a73b1a645375391a722297a9a8c6530cae196453f9351161d4e6e1e685e6a73318f490580c6a72f16c44e14a71a47a29c42d98a72a72b03dc0de8148a727075c260539186a229629c7c4d90a354e3606b80d517fd4e2e21d84430bcd4e2631b82dca70f1a644e5538580ee4e0e7b392b6a703037415e537f8a723b6e76d855aa6fb1a544c1537b8562089a9bccf6700ed4dde3af8756a6eb107c73992b6a6e710041be5371880e400a9b7c11d14b14db606b8efea6d70fac498536993ee047457f53678caa194c32b935ea6cb16cc4df5363930a07fc4e0536193da04644ec535f960a2c3c2d78b08a6bb053c9adc031045d4d6632a865726b22c062d985b516014d6632a865726af2c0c9aac5b1160d2496089867f0d02194c32b8659234e24944835353940216bc50353518232272a9a7c2cf269b09b418a533b936e44e499d534b8a8e4d2630885e8a68f195c1a2c32106894d162718fe309594d0e9268036a68318442d0533f80a602b299ec2130bf215c299dc69513714ce62219098a66f110c21d8ff0a66b19b430885a2a66712e41be533180be01840328c58a65f06e40d98c4aa5d7035431592eaa65b)) (q (ReplayFast.packedGroup 6 0x20046588d01892a20fa400c15102124952253c05f10021ecc65881b31a0112760788cc7007e339c2bc81fb0d621ae477387c503e632e42ce8591199a332c30e85b7073a0d220f9c1e1056a089a0f8c0e9185603b465a80f1198e3ab465c81f1094e08ba0f8c0e9185603c466380ed196a3ab465c81f3198607c411741f381da32d40748c2b02b606d4041805f01e2331c0648005092a3ce466486b10f660adc69741f181d230ac0788cc701da32d47568cb903e207cc01a80c116ee12741cc44a796ee107420f8421198a330c66484a725c93ab604182b518b62002753c15b1d23053c6584e71892612546764c3d80f6032461e4e1d8ebe39747298cc30af20e126e7c4211ce137361d18cc69b970ca465f4dbb997e08cc65b4db98b9a09f26cdc06701d2031a6c1c2b1056a32f47b18cba9aeb019c07383a9076a330c66383b71996008c73f8ca89ae33c246a8c1b7036a06cc6648cb1196634ee0838f349a5f1a446664d0b85620374221843d19923314042841f00ca342c7838f09129306f40dd89491961342e19d83b7070615fc66544ff80ca32f406e803f00ea1ac43af84ff19720ac46448ccd088610f46648cc521364adc0de81bb092632c4680d063196513fe65e80dd007e01d435d87870d621d7c27f857918963334221843d1992331495b849526ba32c227fc41b01ba3d44662843d199a189427f844c99eb039c8458c2b19e300fc6734cef807e3ff2676c151196131f62158c7d199133a619b80231952080c65e80dd0c5633a421e8cc510d640b495c4ce981ce019c0634ce781ae01d2652cca50705080e1d78cc1066e107c1238cb70692012c1288cbf040608ec65c4ca9875e330419b8ccd0e4e187465e82471951335e06e862b0899182e1d78cc08a3f0a0415f44ff885a1f6c7a883850a3e331427f860b199132a62bd834920d232968bc85b68feb0cec3fa876f1e0e41a2651c2550b4932860418eee98a3093c665861f057210b42c18c510b0610b4783870f0706327e00a8efc99331c9c6658c89049e30aa644c0dd190b0ae46a24c7f99820fe49584c7d884a107c6628cc7011a3db263dc4d91d1d31de0ee81e304fa32ea632c2b100c63b5c76881dd03c609fc13b8cba90b315f400688588c1302dc6638727198631941a084390c3e39bc1f283e70b9a112c3048c678f5e1e12632ccc70e4e330c6328cb3037206ec6588cc90956054a632c4d9199206f47f28cb098c3331c2bc82b1001a1b1c62dc42318b3108462acccd107f1a44664400d8006003441f4c3d9e7630aa305c41f187a1f5c3b58f070efa0e0c748833707ce182c6604c3d8566189420f860c8c1710ec04692fd09b232cc0d981b9196a32c403487271996031c0738c3d1855147e00782b30c4a037420f80650da23d343c38753089a182c1f3833b198a0cd42e691d30a3e3322393c72711cd31463eb860c8e4f15ec1598625083e1c9c3b5860c989732f41598625083e037461e8ccb1896313e3b386b91eb241a2625c57b0f5e183261ec2b301ba351465c8625046e32dc01f80750d722f9639682c092b706ec2508cc892933f94659493d8046187430f8cc70fca32f2497d03d1d1524a6729891b922a2562254c29b1ea5128e190809b03611276251849d0ca1129e25384a91d8d240688d826291f307fc90a48d589ee103a468ccf502ce057c6c148cf919e35c41f68cc6919f0fbc1f48cc49193035c756886a912f0cdc83448959852306c2c18bea912701741be488f819642c2441c053027121d602b86550cae21d243cc05b027121d619f937290d70fa4968485985721b1a428c8510afa15fc60e485197da15ec5f2483b9e4e112a418c76300162076009838082cb119481984c882c704340be415982ca31540b18c3d02b2312a406c53d21a92016117825c877f05d4865421b8cc23e5203ec12d00f9048e75382e280fb0c7c27a91a6805b024408e8194804701f404380890b5a0efc40688932752008c0168863111e227444b88f90b66069c44a883b0a7e33c499e826d10b100b6011881d1191008e261802310c60efc0438089034e224c9d4880d100a21aa011c80d077e01f40118087005e006c016821b11062274428812309e21a5c49e421b91264ea403e802b003606140988133043620c434a887912b621d447448318bee20c2449c8631125230e23281170905224e406807d113a16d444948af80be41b240ec07d103a19cc40490c1098121d60468087011602240488d0119ce0f040ba88d090d7223c41d8887112e0f040468087011233dc4358db9031a33ba435c08d010e022467b8d3a901b01f434a880c906313cc1bb8416901b0efc40680870112044c0d3886a901b01f41df8875010e022440687390df2235441884f5260d20c640e89291062214476281c5097224f2406c831060e203243ac831060e240408c90b9101224a423284830f261cec406cf2311a90efe1df880d1236220c494883110c60efc402807d011a021c4a4887510f222bc48084f3118522be1df888300fa218c4028831123624a418384650232120c3c9873b1e46233a43ac30703fe21d448084650232419a43ac08d010e0dac2088457217120362fb80bd115e0db422b90a7082d201603e889d0b6a16cc44990fb11290efe431891b00fa0234043802b003616b449783bf113a223c44385b50b66) (q (ReplayFast.packedGroup 6 0xc45bb868d0d22194466481bb0baa331421384c501761b443d687710a0e124c1e3827d197632842bc8618878f17342a383c71dde0cec66145d58bbe469a0d3c3491972069c2ea8cbb0836018c0838cb301020adc64f8cc3087e10e42208cc9198a33340dd84c50b9e1b443b8922a993f327c66383491972069c2ea8cbb0836018c0838cb301020adc6518ccd088610f46648cc50376131405d87ad1de9328e0f1841b020e32cc15b8efd0b061c4c65087690376495c664833b0876331264fc1a70baa32ec20d80c1069232e40838cb3056e00ac2198fb3086a330c6668cc90b0606ec65041a78692041c0858fe1230a331c21a843109c6069c4f9cc2b136303540698cbd03870cb465a41a799663f846638431198a10d466484c5086633340088cb5034e036465e8ca3002232d465c8fe1198e10cc661858313e6070c4d845d588360d2465c810719660adc64f81bb0366332465a8443087e00446668cc30baa30aa64fc41b069232e403181071966020415b86cf1e121b4476c8f070ee245e466692550872330c2c18c9f24af106c1c15255820e32cc04082b708360d2465c80630da21dc48bc803104fa3314666841b01020adc03186d10ee23c2478385cd24561314664843f1986160c19d8382a457106c1e3833b06723d946615179883600c42208443087a330c6648cc5098a0cec8bc51a787ca0f7c27484dc8d17177c3458650a30b009401580c91fc2031c21b8cc692b70424083842f085a10a46648cc3198a3a4c97247f580660094015841b08460f7c8a38cc68d4310b43058c2b189608f4350857b19950d26085810900622ddc11783491986165e2cb859f0ca10d265bb810b021200c41178595199a15e40838cb3056e256c89b8c2b069210b40188fe101aa331c65e8431086a08f46628cc919960cec26283830fea1d8465d876d22f336e41e3434996ee165489b8349185544de666842d00ca0dfc04080112156090c65a8cbd199606cc06c86cf21f31cb47b6495b96ee042c0848031045e165466680250056031c4ad8c2b0c1603ac663495b8056009406380c902160424018822f020e32cc15b834996ee1654666842d0af202040a9895b0d410ade15b8349199a00c487c8611045d420e663908b01d632d4615815b1e7533be661822f046215e48558cb719de30aa1a4c2b3197a0d2415b90f9006208bc11e8914869343e4756834919993ab60189082869300ac0128349198a10e406382b3059232f21a4c3bb056e43e4018822f2106151c7f885ef0bea09da15bd0f90692333415b895919750d2687c8031045e185c87c8025005600c4063827d19760abc65e861906923ab22cac59524e9445e1ce8cc2a1f332e41588cbd005643e401280c7056a32ec01882c704ed43e665c82b9199a0ad465d80310c2a09f26c1c2b9199a10dc6c150d58d2619142f350c38f5a141a6e7c1b71b9d3d662be82b9044e1c4c3a98f58a183108c2168429198e330c662808d0fc9080e2208d9b0046080a85cc023199542c63898ee70ed21ac41c1800900ed42ae12a823b0b49429e6658773196d41b681e9067847a32e281ec5831a5d002e00583809fc3035c06d8fe0a0670ea4615502d84ae4bba813c3b319953b7e76f8f3a90b30ae442c41f783ee09f27f5c0d901aa3f8665a801118553db61598f6c9f9f035479c4fab89da12427d3c3a319853e5624a83849edb187c1604f65873a33027b1c06d0046031a7acc2b908361832793c0d71e953bbe2208398925302e4058806b00460cec49485791ca608bc88d8cbb006232dc157803f197a01d4358875f0702124c0a88cb1092a07c473f8cc8925302c44948eef197924a61bf85ad055e24a465d4eef846233bc65b4ead846232da6bac0ed1f851dce20f803f19ce1aec3c386b90f8a1ac43b5875f01ae35d4666861d0af641a422585b71ea20cdc1fa87730f92181c30682b7202135d620f803f19ce1aec3c380d7088633243138f649953035c0b393a0919f090c11e82370b1a30ac65e8cb7007e233c6618ce70d623c6427f8cbd0c3217348358e531975233e01f858d088a0e7c6548cc10b9a339c3588f190eaa41ac65d9131198a233c674c41d06720f12654c4410c31182e11d8243197a1c9c665420384aa332a008c60b00220ea466140119aea33241d78cc1195232e41db8ccb0046039c033857f066e10ac1c18f070f0200446588fc3251210f46638cc5040632f4114c0dd0c5621aa008ccb9076e332c2bf83af19820cdc6ba8cc908560e0c3b38ed91bb632ec3b286db195200441798cbf04a23ab465e4011845200447d34ca9876e332c1da83a9198e32a4661460b81ce019c11a8243196e332c01183a9018e330c7778437198e33a43054eef99523ace1da8cc69d5b022c0738067262e331c68580c6854f008c2bf857d19860a9c6664ea78ea618326a8c6251f55129e24f8cc8893b3a9c0e743498106167466180650b1a332c06480c1017a0d2461580eb01ce366c6638cb5197a107c31582af05023544768434983c207ec2ce8cc30b1a332c2bc80c9018200fc03a8ffd0d621acc35c8cc51e321274382872d197a0abc140906b04020afc2e683490c560cfc66383f907bd12760788cc7093a107c2118cc30b3a333224ec0ed196a03c466380c9007e15e40418b77093a330c17e8493094e0adc66685950b36) (ReplayFast.packedGroup 6 0x146c26c8cc5010a1ecc3589082834f003466182b70d950536012802b01923f840638435198d05260598cb309f600c40a48cb9045e2ddc087810d0b2a34fa0a4c1a7197a00346618251199a160c05d8cb1095605340a444ab801a330c1288ccd0b0602ec65881bd092a0adc0854251834e32f41e381c3034e32f48c280bb196206f40068cc3092a0adc07a876302b64bbc1288c2a834f02ec65881bd001a330c24a82b701ea3fac0d38c2b002232d47dc8ccb095633341e3902d0ec50f1e01883c689573fac05d8cb1037a00346618495056e0fee2c1810a834f3fac05d8cb1037a00346618495056e00c40858583199a069c1e3c083010a32ec66282278bc609f20d3c0bb19620adc0de8711197e0034661849501ea1d8c0ad82268217402c9708386816702cc0858ccd017632c4040800d19860adc012802b230a069c0638d9b01da03c46158cb5198e056c20f8c63107d069e0858ccd017632c40dc8081001a330c03082b7083610f422186d1198a33243b481a68167042c66680bb196206e4040800d1986018415b8cbd1fd60f1c3688769016610f42218cc51992069e19d8495070102ce65e8feb017632c40dc82b7010201841e386d10f6202cc65c81a705e632fc0858ccd0d2233240068cc3017632c424a810b199a06e40198b770a0e141426184c5198a0f941ee85db06560c8c65a86890a420fec66343c78216333400683491985069e65e80b31972003466180bb1962009401581a70836107c63e80c7211630ac3ee8cb4834f32f47f5810b199a02ec65881b90102003466182b701ea340478a410b801a330c0598cb90b0602ec658810b1fd6052465e814d85e6372a085c00d198610b40598cb90b0602ec65881b90102018415b86cf0da23b643b4814d034e32f40858efd185600540038387028a3baa0d3c0bb196202cc65c814d05e632fc0068cc3085a06e415b808100c21b3c76c8583048a3de465b414d801a330c21680bb196206e415b8081016632e42c18ee08293003466180bb196203d4012802b01923f840638cc7086a10c4664814d198902ce9ad8173029202ec65881b9010200346618061056e069c66680b3226e10b4120823718561ecc65f8cb70d62057c79c41a7834e331c0b98149017632c40dc8081001a330c03082b7004a00ac21b80c721061ac43d98349885620fa0d3c173029215e405d8cb1037202040068cc300c20adc20f86a10da233343b48f95107d052600680bb1fd6461465e823d016749ec18685a10c960442006c0bb196201840d38b770292003465c80b3196606e415b80810b22332c2ce8ccd0b3e15e4012802b127a0d221ccc433198d0d26349860d087e1d4c06380c90da102ce086810f0b2d003605980bb19620bcc0068cbf036a089a006c0bb196202cc1798cbf001a0ca465e400d869230ac0d381490af20adc7f5800d0d8d0d260a4802500560e4403d80c6834f0e8c62d8cc68293373401981a70732129c7f080bb196206f421090330066069c1cc8493017632c415b80f5078e05241a48762878f02ec658822b82be056c65f8227865632d20d3c0bb196200c420d843f086611041178cc9198e333465c81bd1fc20ea46158859028f0e9c66540b3817632c403082b70166106c21f8439086611046648cc5198e33340de80851fc21b443c3839d074e3304665861d10d502ce0a386db0d6e0ea461580b31972069c65e839d1fea33020d3c3c72182069a059c3a91856051c36d86b70dba3b6415b822b044e32f405983c6844f0adc113807484573fcc113c0070449051e05d8cb1028e02dc0de81b50372332465a8cb3021a043c1138cb9093e08ac663908b074a3d8c665422b878e32f415b803316ee0e642bc85930456333438986251d4d051e05d8cb1056e03d4012802b028e0ea4615815b073a0e8c1d38cb51982331c665909900823f8462d8cbd0c5622dc7a543c7817632c415b80f5004a00ac0638d9b019203b46158cb502b606d40a3893f06931b6c00192a6844f00ac01280c7017632c40198b77037a06d40dc8cc9196a32cc72c810d0b2e127c1cc41a79d5a3332085cfeb0b0643b46288cb68177041c659810b021200cc012802b16ee0d2465c81a7018e03241e38ccd017633141138cc30b0a32d40778d75197a17540dd8cc909560e64304858f199517560158025034e031c2c28cb521160f1c6668d75197a189421180c9069232e40838cb3010217546324585844e330c05d8cc5078e33341a485850846256c3fa8cc70a8e0e9499a4585820e32cc0d985d5078e33340158025034e031c06483491972018c04082b7006216122eac227198602ec6628579094a4b92113c0bb198a0f1c666802b004a069c06380c9069232e403181071966020408582b70066160c2168227196a06cc3678fa10f5e469c2e6860e81770f1c666802b004a069c06380c9069232e403181071966020415b8031085202ec6618583044e32d40d985858d9e32843d78cbb1b72183a113c0c90022351461540bb878e333421481a7069232e40858109056e00cc5bb80bb073215e433686510a8e1614665893d0c1a1f5c3878c77044d02ee1e38ccd085200ac01281a7018e03241a48cb900c6041c659808102120adc2498e93199206ec26290c301750f1e0158025034e031c06483491972018c0838cb30102042c08482b70066))))) (q (q (q (ReplayFast.packedGroup 6 0x331c0358433018e008c06241c38292331c0359027004e3fac0088c2b0046031c21b8ccd21f2313a0a4c06b004e0aec0e18ccb0046031c0a4850719861c9c2c7822e829300446158ccb004e3fac00681f11986167421f8439072e33346648cc5045a05440a483e483e315e40088c2b004e18ac7f58727199a10f43098cc51ea21d9c39692eb058632ec13f911e83870e9c6618027057600446158c4b119e33320a4c1bd1961051e02088c8804f05246638cbd004e01b40a381f11996094c124823d197e32dc65c81c30d623b9c0f98f79197633342208f5e838700446158fe1001a3ce40af839882930bcc65e40c5874a332a013c1f1204e03146618147198e009c662814919763d7c0088c2b1ea21da435d8fe106520cb468d8f3a8293009c6628cc3198e07c46659067028e00446158f051ea1009e66380c5011a3d6c65c8cc3028e052466680c7004e070c1138cba8387107c0088c2b1fc249ba0a4c2b902910316661814703e203120a4c01118563f846a240c5818a030c66580111856092411e8cb7197200fc0e18ccd1ef21c4c77387690d62339c6638f6f0862332466287ed213e052465841c3802230ac01f800d204e110c6638cc91ce20bf20a3c1470386330a0a3c1f1028d070e0f89027198e00446158ccb049232dc01f8253197e41b46738cc90d6e1c0465481c287333d7465842f3a04e07c60088c2b00460bcc2bc8595197201ac0f88231196e0e64661857b199a02cc3504399802230ac1e383988b2b0bcc011857d0afe33348f98cc285e716540358011185632e40348cb1065232fc0af82f3101d16562ca8ccd0046182c3078cb88c17182c011801118563d6c1c88cc3046232dc4d886c68c17008c0088c2b0d1632e40f88231196e182c3638cc30fca0f1c66346c7802230ac01f8ffd198a10c4350c773198d1a2e2ca8ccd0046183e06382b900460044615841b0c161a7466187e5198e18747ac81e319760a440ef8cb68c1700444f945958046004461580b3198e031c7f08441087a330c6628f510ece3b647fe803f196e08c465c8ddb052232ea153c6970b75080e1598f0880230edc66580230b2a32f40088fe1198e1f942ca8cbd076e332c0118d9b1986165465e8247196e08ec65c83b71996008c03380111fc2331c0598ccd0afa3de43898769001a10c421a8cc51992427c3f6849319d900462ca8cbd047632e407483b71996008c0088cb500ce00346cd841b0c1602d46c182b9198e333410185d508860a9c6618cc519920cec29083830eca1eb473885048c170edc66580230b2a32f46cd841b047632e40088cb50c1633341018443198633242bf81b725c5182e1db8ccb0046165465e8d9b083608ec65c8063048e32dc0088cb50afa3de43878d71199632e42be85ff010a24cc66284390b49165675983a91986165465c823f002232d42f28cb125de06d47f583b71996008c0338727199a182c2908cc900f639fa305c41f039e486c66b45e5801a053a2cac3b7199600342f28cb10b2a18247ae8cc28c130ac420f857f19ae1e04783870f1f5d17961588feb076e332c0088cb5036a0ea4661841f2621175621e8d9a8b3f330c0068f5c8b2b004465a800d0a42043a2c3c41f1f2513fe6618cb90b0e32dc0ef84ff199a3bf4387872b11cd161e15880651fc2106c0068c99199a10f42218cc51992021419d858689ff0aec68584ff1855163e666843d198a110c664833b010a01947f0841b001a07bc65d82af0b0f25247848f071ce20e02283ccbd0c563fac2208439199a331411781e703de32dc7248cba87cb017c04282b3083635447a5909100720cf474143c7846232dc01f83c7088210e46668cc5047a332c30e88c91ec90f1e0f8823d217107c67ad8231196e00347298cbb03e23a4215bc4451fd63182128c5410ae9069e8988085198905360be8cb2829300347da414387563302087cf35199102ee0db909a816703c478e400d96ee00cc0068cc3016632cc086810f0176106c216842b084a33346648cc509b21a2c1f240bb829233240a6800d198602ec65881431972052466482b7034e06d465a80110d2230ac6a28ccc834f09441e381a7199909460a18cb9001a330c0a48cc9207a050c65c80bb1962018415b803119423b5c65d81df04ee32dc148827f1da632f20d3c00d1986050c65c85830bfe052466480b3196600cc0418085126632ec662843b09b20f942f29104828705246648d2f0286069c0a48cc9029a003466180bb1962141c6158005196a141c615800d198600940158c4b046208f485390988287069c0a48cc9029a02cc659800d198602ec65882b7092609440a18587199a141c615815b196a14ac2c28cc5010a1a822c3c149107d09460d380b31966043c086803116ee09446158507199a16541174507801a182c6614251801a330c05d8cb10926069c0a48cc9029a02cc65982b70062141c12881b5196a14ac2c28cc50d22052466480b31966043c086803116ee1a3c328822f199a003466181a7029233240a680310b0e332c3938cef1979161621d938e8a0f052466480b3196600cc0428003198a01cc21d84d907ba1aec28d83e70f0e12ae28e844884a301843688f6b0ed2002411785790fb5069e0a48cc9029a02cc65980bb1962018415b80250056331c7fb8435196a031c0da80eb1856056c0d384930a52) (ReplayFast.packedGroup 6 0x145c7e3483f8c223fc42f785f51ccd209608482d8901f051417d4803838a051428f47f5859e0b8a3f6cdd51b1a056c63c470d845e09620f1c1e30e191c5e1e087170ba11f9629c83fa84a317c412847dd85a61f8a3d8c51508e640e23d7c41f08951dce023835725d202523b8c1ff0f6e1ccc9c4855c8407080c32592dc82df018402f816e89a7019426947639d8e0b623a9c2c90665001620f80048e4f06d40e5471382c249da31dc5390cc618ea388c66d0a221bbe30b86928ddb0db498e46dd8b6221fa05cc42901711b3e64e83eb19351b2e47d8da48d8f023c1418cfe8d87007c01881328d4b0ba484246a181c202aa03bc55900ee43a41ad469d884e421a345cce7083e4392307c1ad00a606aa305cff9256d179613691aa8b3f0d448f8459b820a450a2cac5d321920c3a2c7c10102fd15de070854980a6029a28fc115060205ac442826a8a0f10f46e245058be643c227fc63d1b31134e44b842d0d49129e02380cd031241fc0bc44a3a05615ca24ed28d231e40ac5da91b688673b2c2e488b0882715cc2bb864d0d0a0bba1fdc3510ab50fc629f85bf23a90f962a483950b410f1e019802102610e661cc81170232275a1ccc9eb022a29721cbc08d0876031a0a0c1411a0e33ec1408d028693281c08a8a7e85fb115c73a42f38caa42ea15bc3c107e24c7a15ac2cf03fe4d3c136872303160b8a122c11d20a6121a115c31f12a108962fa85e684070f4c7e441f381ca02920f8c5fb104904fe300853d027d069e2fc82132591053606c8202829335e40c48cd48287108406883eb098a05e437786ed0ee21b0c1e18009012905060a08e0d050a37c20a0c287050637b2087c0db1fa502e619c9080804f015c931401181a64a52006c0270592003465c85e5196200446158143196a056c08780b9004e032465e80f305660abc0a08ccd1976330c8138e53125216b42bc859b198a3fb47e88c7e801b179465880111856050c65a815b021e02d401380bf001a0ac46c182b9056a32f46638ccd19760524659817d0522061465b84130a4220fa0a4c5e51962052465f8027002230ac0a18cb502b6032476f8ee88293043c15c8ccd004e02fc6c18cc70bca32c40088c2b028632d40ad80b5019200340a48cb71e721adc38086911992148424e4149821e0ac41228cbc8287043c01380ed197a0abc65d82b3199a0ac465c80b90bca32c40a08cc302861ac46808e1c8287009c0088c2b01da32f408782b11972179465880c91e7633d40af8dba8283043c1578cbb056633341588e5d1971043e013810f0282316c84541418022050c01380f3021e05047d34143821e009c07890c118b2331a0a0c42d08563152087c5e519620044615822b0bca32c408781a7004e043c2f28cb1037232cc00681d302f9043e0a18cb90292050465e802701920044615805f1dd600e4020803f1982043c65b4149804e00345bb8083010a020465d8cc5196607bc0be827712b23b242fa84d3256a128a0a1c01118561794658822b0bca32c401380c9028632f40a486b10d6e1ae40a687010e5a32d416081b51efd053636b85e51962009c006832b03a632fc774814c829330f401341438bca32c401380c9002230ac0768cb5036a1c446e541418bca32c401380ed196a06d406480111856017c767410f83ce009c05f80bd002230ac006822f0af200dc931833d198a3a34661410b8a561612062c5210a09009e006810b1986050c013843f199206f465881f102a1009e0a18149198e042c661806d018a32e401380111856043c65881b9037a32cc6648f5f011239fc65d8ccd0c4a07cc0a0880283e7042c6618027018a32e40a1810f196206e4659808900da06f46648e7f199a3d8c6658149198e18947af8cbb05623fac0f986b10d723b9c3968ed50a3e32fc1268cb683e7004461580271fd63cea0f8c1430216330c0f88cb1037a129a0f8c10b094a330a0a1c1f31976022c0a1810b198601b401380c519720ac40088c2b1fd6017c0f88f09010a331421c80c683e7050c01380c519720ac40088c2b1fd6017c0418f0903e300446158149198e1ad40e18cc10216445a0e1c04119cd069e0da8cb48293042c7d341438216330c0a18cc9084237320a1c10b1986127c6e68011185602dc0858cc3004e031465c841d198a0adc972410f8b3e042e006810f016e042a0a0c00d02823a42087c10f198e004461580271fd6031465c82b1034e1a72085c1431f6a050c034810b084a0524662410b821e331c01380c519720ac47f5810b034f15fc8134149821e3be46634143804e031465c82b1002230ac7f581430af2052466683490d3905260088c2b004e031465c82b11fd635120a1ccb1004e031465c82b1002230ac7f5805f028633342c1842d07f624cc76b8ee10f66001c0a290fc8287043c6638027018a32e415880111856409c2bf8e8d198a44c465d8ddb1dce1ac47fa8142821f0dfc01380c519720ac40088c2b1fd6322427f841f199a1a742bc810f1976022c06380691962070c0d3805f0f663c247a58f570d621c3c0038f3b028a0892087c0c5197200446158027191233341bf84ff001a05240e18cb11f86022465981bb021d070e0de883e8293031465c81e30106107c0088c2b004e0ac47f5805f001a1ecc7848f570d621c3c2498f3b044a051467640c5818a070c66140c58292)) (q (ReplayFast.packedGroup 6 0x9400c8d1b221614d4099892b09f624421fbc4b9120601a417f8457075614cc475843318ae0d444a542fd80da073634c84bf127101b6034806d12c620bc180830b113101b60348305105d01a6871806d0d2e24e425c8068817f0514166919e80d3438c0368695116a438c0368695105e0bf448988fd25aa22640a28697127214241fd8185017e115c472844508c601a408990570f1e1e243c987770f2a1b940e6849680d3075c0348067061205620e6d0e300da1a5c0b6816b01a606dc0e686ff0d6a01d4632804107ed0fee41788fd00d2009400c884d0266045c45a92d5028a22641848d22817f438c036869505fa244c47e8697127202fc0df81d7105e213441c81170f261b940b58145116902fe871806d0d2a0bf448988fd0d2e24e48858927105e02fc29a84fb07f6213418d891111690fee43688b4817f20bc47e80bf00d2009400c932509e213bc4268133014e22d408b8145219d0bf6871806d0d2e12cc49c406d80da12e494d406da53612cc48b883305fa0d34481806d07f610cc44f907311ad0fee4b1846312a6198c4a5853907f621043da87bd0d4e1e4416590570b72044c44f831725210fee231866303f60fec3c490570b72044c44f831720290fee0fd894b0a721a9c1658aed113e40dc45d42fd920601b44a9929b0966245c74a878f0f760bf4475887b129614e441483fa90f71954481806d12a64a6c25989171d2a1e3c3e78963185e23442f885f912ba21ec8d5826d11ad30be419890300d2019c012801909ca4c94278892b10a604cc46b8175022e30ec75c48d18d12410c18d889f11ae091442942fd817e006427788d1129619541b685f705fa1a247448cb091a314e42ad88298b5e258a036cee912ba258c34c89390cda01a425984b91066245c481846300da0ecc22b83ab0a66413c475894b06a222ec42588d1028a18a41948d9280db258c34c89390972240c25989171dd2257433685c500da01ac0338829209e0ee44a5834d1d2a1e3c3dd909503f62bb46174f4789ce412279bc41f07013cc626183dc9e3b17e49a34f15a2c60b7a782c60112793bd619080a30bf60ab2776c0af00e5323e0db81ca98e304b418f93190c9e0bb2468c06900ce23446474c5780d2019c4688c5702ba31c26a8c5391aa13bae1b88c7c9dd301b40358ee78a8e184488247258a7216bc2ad42b58f6a1efc3a387250e760ad2772c43b1dc710f43494ee18d32281a76fc69915a5392e34a8ac29c8b17dc1bb84f3220539061b693ac9bcb0fac2de40119c82329c7258e451bca00446d54ed99fd21c2c2778f8092b325641524ed78112031a76ac68106653b4e39282889d9f02440064cf9850233e2418c3ef008e0cdc2c3937706b1002e418800f00153b0626a843b068d02ee29080ba9d671a5c59c4c679d4e319c3064da9885a0e12306c4230566189430647f79b661eec3fb4cdb9cae124247dc47b08f200da088c64b02211b2e47d86cb19b60fbc6d44ead8bf60bf2753c4230c4a113243cd12d10f215d22a7c5c5238909d62fa854f04ea17a2749c61d137e4e5c4e54e91837a4b12746c43d253d3a0e64c8fff1f0d39c60408f369cbb020477240bb883a036c05d8f8c9a8703546a18ff49a8b032c6a24e599e6219e2724c6571f3938760db81bd1b0d3836033804f268537c62a683db0bdd37b60678f469bb70e644b6811d130537365088a0b060225e251dca3b148216bc51c4dcb9d0a29f26ddc03d01a605840394db9863a083c1784da581060abc7844d839f6e01049bc4d71993a3d8495b4d5186a245841fd4415882a44642074d4b878e1dd269cc46702ea1c5a697c43d1b81342e1a691489a0f05d44974d01838a3ae267dd2671e4533d604782a299df18447f84ced86da0942666c033004204e2665c17508ca132e26583108423081410880369993414c75e4cc7998e4d8408b811514bd331e4d4896f023a2612088c11122452b0656185b315810d261a489ca998b352c94b8d868ae315d41cf85709987206c26d4cc188e644bc0b19150997f3f8c82a4cb78c92190c65b4cbd8a32423258ac6970d2a2c5265dc10902a132e63248cb78c9e07da65ac17d09c132ce34c8af299630c6c05240cd8366033241fc547107d10ce10b84328e2706cc3894ca988563e521e7c3cf2009328e041932a989f00c46274ca186363bb264fc5f7205d3276212909c99370fa467448cf8bf6233a27fc4ef09fd326620f8fb687cb19c41f245d5811a17521b2c4f306c9322627293aa98ff151c99a4c7d8a824c5263bd35926cd319601d8d3893d313bc4f44c6389ce40722bbc19d0aed31860cb858e98b717c47e24c5980fe4bd262ac0e526e131460308ee2989f007492d4c4b81aa3ff248fc01d123d30f618191b0985703848014b7781c2443a45cc0591d81033606688b894fb06e49854a7b85064c32535c3250d1127ce2f1901a936304ac092912292b713bc2fb845706da103a442c5390b62221249ec93d14d61a6453d495186362526164893f83a60cca442c8851d2924f691d84bf14f924ce16587e2893b172424e492982264802467c36d1193172482348b1801a06fc8998534912f14e41a89159110b431c3c743878bf20c6416291648447157441087f48297032c01d80730d621b5c3af807f00be06f42159107092a3bac009814b04460e1a43fc0c710b3) (q (ReplayFast.packedGroup 6 0x3a22857d0af225b1a5c53650af9d6616c47e28697162a27d454d8ac32676051408a90aea21f443c891c45908a2446601180c6a21f1a548814671872619c48875117886a10dc3495103a2063aca887d2cf2769440e33986970cee453457089f5153629b485cc351217143f632f8661152543e61668a8295172a342da8a8aa1e30ac496b495992b20972480c90104c143b608a9286a1d30e7425650cb85a6432a548c65d152143961848c709113119444450d9a5ca4682867c16302760bb2638c12d063e31c4176883386e60d84774470985de085410390c887cb11cc923919885df0c7c38482f102523ba20b5c5ad0ce20e4c2a5816b0b4a08cc18f80230b5a0f94186883305dd432618f88331dd20bb20b5c31f004616b41f2830d10660bb20a4c14902d5431e41c90c388c620b2860c059006d276e34b89daa1770e4428d50b9859a427a714c2d31c512a4632f8661152142d68df83f486d30ddc1b450a789ca330a84fc11d22dd330e3228cc2841b08346a2509d94960c1c4c5509b81ca45a284cc6732299425632a85f71cc142460b9808f260d4236286908b93d230ba843ca9b146a2d04561917704da44fa841c0911bb6420609a800ca0ff143c836c9e9018d419e50789dd150e024408e800c8ea7031c7818752a0a74a2c08e90d8a09f3a043494cc38c961434661889ea0970c8417950498ce61302823d051265140f67778fd50d250d9e1b393aca0774ab477d861507b940ce9268132a05f376c9198482a05b015402c81b0a05709b4529502786ee4eb280ec50f0a69104e10b841286d313d42d685f71c8a4c740928368919317e44644e9b89e23a6a46ac3b925ca0d0c46a84110182029280ac2c50399402e52b893d0782299a7fbc219041200da2a2c1051cd9104e01185ad0ae6104c2a185451ec11b8e85086e308bd0da62d683690caa008c2b7864b0c8a3fda804c4e50d11401600e80a89fff11ac2564cb588da139c65a810109c118c63188fe327693fe632b846d0ca13a561a68e949f73136c33f86509ec304bc7dc4127824e3d827fbc8b909213e6e2368f9a9fe316d42d88fc49fd712e45834fe1859e3f4a2aac2cf08c64a2c2aa82449fa70c1c7894fc58d2e2cf27e1c69713e935ae6b58f229f73049c01b4fb58a16136c644866b07aa0f648ad4f9b8cae46347cd4faf8d2a3aca091c463023a048a7afc4751ebd3e9e0ec875290bf13dc42f4c3d8e7a30f27cec26503f63b7676e8fac9b7b11946de8f22899705d423384ca9c930c8405184f70359371e1848db88c27184c6e384391fe1352e6a591d29c6302440ba8ea49c570244182814519a938a61368eaa9c4f195c94e479982ea1e62685cd0b0fc535c679184671ad705d48ed4cf586120c5c162820f15da36e419982cb022606fc187819504ca33d269bc5f31c91343606b8ffc909b38c46888e3d1c7236844268e2a9a1314640634c359ace35ac69b8d65098a12546b840bf88ce199c18080be8d9f1b2c367815f186738a461983eb07d23422619ce2707de3432367c6cf186a0fa41f78c329c53343c71a83ed1c513e561578df69f27071c06343fd8a1a442c1fe8c629f1b099c04e84090cd63dfe28880c69ef3031c377c66f0a321bba7b7cec9260d3d9685a88429ec70b240634cdb81c602aa00cc01919b53b5e00c8ed691f7006447d41118032044245cc0191171084600c8210936300644d8487f803221fa251c01909450e5e00c83968b3700642cd4f618032448a7afc01924393be600c8ef8804f00640134f5b80324b0a059c01901653d6600c902a9eaf00649cc4f1180324c5a781c01925093bde00c92889de7006499c449d80321272289c0190a2531be00c8c6e9dd300649284989803226220eac01903a93b4e00c91469d3f006490c437980320de25dac01917693a0e00c8f5e9cff006484c4e5b8032402272bc0191d3d390e00c8ff69b27006473f40c78032031a6c3c0191cb500de00c80369a8b006472b4d1b8a9a4792658c173225d31d629c86632441217e00c80a320ba217c9248ef7035d315e2108448987746048e04c2f80321c4406349638e7618ea4aec5472501254e2f99348929704641808cc8927f05d4461903b062124ae4958db292731f3c8fd45578cf239643f88557209524ae76987be924f0f0467249178032031c949893e92270f041a886af239a3392481c5ff09f634fa47ec91518fe23ae737883e868f191c1a38ec11f8d23960568ece918b02b4462805504a1235e0ff893491a313a41e988bb9e22137a45ac0191c85227e28686929133006491646378cda1a4c2ff830f0c6e174a43dc6111a7d214e2fb8e74909b12547414833803204a492946cf8d9e30c2417cc5f02ce361a414c15f02ba31d21fdc2b91a890fde19b835685fb0cdc77942e18be613bc821422b859a0b820e6c31b1e0501b6096822b0c9e4c62035c6db11ed01a61d688d480cf0ecc29a40258cae13b43444019839a0fdc00c806905fe01ac033802500da0bf434c893904c2096446b85c90b8a07ec169894b12a6210429c86650f6a1d1c353846110660c0444f83170666075c429817d06224b6c95143f78ce61a5403683f6803300640e6c3f7039a22d21fbc8bb0d2a22d200cc06d0d321a5449c82fd00d220cc180889f096612e448b8c2f07ee0cb4481806910660c0444f831705fe) (ReplayFast.packedGroup 6 0x1ec402456d83ae0c6c2789273237602a4072927901c614d412e868f045e135c7634343863613c417986550d12075c7b4856d24d602a40729279018214d41dc868f068510ce0168413804604a2122c64d05aa0b5c5da91e082531dec7658433025209121f8c4f121f60c6c0eb81cd082616a41f890611fde4c1c361c101026d104e935902d05370a6c82f43f5875619aa016c02d07ea104c1fa802d00461552209c371082515563bd8ecb08661b0c16b8bb487eb00b434b875307ea0c5c18485548ea7008c54d8c55062e1bce184835a87eb0fd425c86770d2e0fd401689b7168212c45618b1505a6210c39f86f30e9233d4187826d14691bb658d85b1163d19d69cb89be8ba70c2418b8659041e0b149478cb905490fd634b802d062e008c33983090aaa0fd48a68b0306b64d522aac02313ea0d6c10d43f5805a0c2418b80230aaa0fd41ad8c5487eb155401683170d2e0c241fa81170cea174c3a98b49168e14f456382d309661bb458d4753822e16c45a7853b15960b4c2598b1f0ddb430c82b45d3805a0c5c184802306b5155601683170d2e0c241fa867315363f0c56190cf127e2cac260851f8cda0e4c23986ef225e145427484ad276a121e0a7803307bd0fd601189bf136e16c44e1835b8e221d4a122c3631dd100b634a802d048a174c25c89d714ee0d6c2598a6286b7297449e853d1306292c284846310721e2435382d314a5091634a824504e243ec0d380ad005a174c25c829f93ae295c504908314b9091634a802d0ba629cc25c802d13ae292c2e9835b0046297409a89831bb60c14388829f09de41fc1228a630dc21e2c41c429f94ae0d44243878f0f261ddc372824509ca402c53383e107ea3f34298808f19ed09162598a6310da05144aa421b99a616cc4fc402d8ba612e434a802d0aaa174a016c21b0ba60d6c0168a8d16162c1c4d383030a7a0ef43989037151a09142598af4848b051428f402d8436174c1ad85ad1bb600b41228303059a4b6439c879120ae45bc1a684b3205e1f9c84a910b0dda0a7c42947e7963e16c447c42458ba60d6c2d68c550caa0db42fb86ed275a233c42982190c9a191438584b311a900b66ed85d304360d6c1228303059a45bc1a687e7119212cc6ed830325b21ce43c890570df22b648178a27221606fc01647e78ba619cc57283510966204a122c5d3213a09142598a92848b414c541421b8d2a086c2e985ad0cee09142aac9eb13ba25b496a8554848b04d40d390fb04e202b412289a715aa288c1cc8ece84e308641f84245826a43ec0d38245069a471c2598219015a42bc8334245a13e091487c421b8d2a174c10d89eb13ba280c4fd853b04e2155625989ee84e3118c3f3421b84e224e42e984b3069a174c1ad85ad11f219dc4ac8555059a427c10d8af492b30d342fd8555059a427c5859121058a0c640fd83af12b124e613885d3096623e41ad85d30966008c33b89390aaa086c57a8b2324624234919421b95822c2c51189a70a7607fc0a2821b0a3f147c23381bf22162be2560d2d508c648c44e349399d5a027c61745558a12155247cc813154109c62e9827109660d3433b88f9059a24e484f8eb315e923e62848aa10aab2a345498555150509c62e98677096609c456082cd102624e41cc8eb315ea2c8c51388f915b12b065509283151a2a1c507811d11f109c62e984b3058a04d413f85d30af20d6c13882cd102624e41de87391d661e4457a915f15b124e64d39129213d204e58189bf25aa2c6a138c5090a3a2a849418a8d150e262c549811d06a23f4c8ac85551ade3574168878f01ba319c13889388ba71a54896835b1026174c56083710b5a12c427990fb0bee3a6420c92e50772233c3854ac19026174c1b890550d2e333459e88c91581415640985d306e216b495491c703f61a5c33b8ccd15362d045708a3522ee024439b8721051a09b456145d38ba644b249bcfe92125174e4098673126e3f1432e86970cee45346668a9b1682047496c82cd0a7a1cdc398916f0d4e1f3c1a6846508c623245958b15146a4e942ff85d2926f204c32a86730a7e1a5c33b914d199a2a6c08e92d9059a1ce48b78791069a415c75e8937162a2cac3418cc09027204c8964fc3967216c459e481390261a5c33b8ccd153626dc75984b116293ace1de87310e7a0b3475d48139d6616c47e2912d1d6619cc8818697229a2a6c5a0866d24621184232846316562c5427483930a2a4b3c82a435b86b612e44094cd393fe16c44fd4813a39e1a544098cd306b63f146668ac189621a5c5a0853d153628d433b865d162a26dc0a283bd022a3c0439b857d0f9e174e2e9826d1581334e89191cf0d2a3334409913306b61a5c5708a3515362d040488279158609b4258933b162a051408a8cd31de20032666c6951f850d6e8918695102644cc666835b1412295c84189d6999b204c8998ad5144627ac0488135134e0e64006435b90263334259867722660d6c85789ef25aa25b2857d2d9023a1ce43c89057144e420c56c435b902644cc09a9066802f005c3ae835a999b204c89986730d2e19dc8a68a35153629b457089f501224b6408e8739001a1be43c88ccd20523af4241905722b605cc5958461217e2c5262acaa10b622a92409c81308aa117488c4813a15e232462a8812a15f443c2588695215d450e2fd913789e6)))) (q (q (ReplayFast.packedGroup 6 0x2484324885b06120c5c17882c910c625d4419812f0981283632686490c2a1a4c21d85ee90670b2418489210c9a19243278863062e0bc47dd8ee91066031c1c48ee5069525d649086490c9e0c5c178893f9e660e3a28cc3a709590e3e063838f0a3212b231ac2a3055a17d40fb44c9927e09b4187874d0e9e1f3c3d285d70c6a14f42648b28927f25d45068a21145624fc4e64c699242097c16a822e829738246558d151b5a391c0a58e4c986f17d4744499993321a5c4d04a338d2e28ca616cc49195630dc6348c2d194e03e40a14cbd998a05840ad8d2a997327f45988ac91d722c12658c5471c163d7c01b4c719dee0cca62fd29718bd31be54e8c678d322ab2627c41115121b3c4c646cb8d96279c5588a1f15be09b40ba8d7695e327243678af0976b3c3478f4b4f9d0e0cca549cee915252d262768e88966b0b141994acf8bea4512554cf271e96032c68749bd937a15f42bf8e32937b37f42bd8e06916b17a42f5808d116920be02d9032905320a441749b3938e280c5548b0b159e24fc59a49a58d2a1a5c5a0499d934a26f44d991ed1339266e34a8a86931f290434c8a3692e34e7c4e5492b931e266c4958970968f00f401d800c964708bc1304b1b801a34b469283fb1a392b6606981ce958338ec71a85cf1c292a4e7b082ec82932bdc0a28a8e822f20e408b87931a461b9499f814895171a6458b4a7b828a2a724fdc26d144927e6077845e85d70bac17680591ced27d67198e070afe38fa4c5c14512b125b65aa8699168525666d18d9d0c4a36424aac1170b5e35421bdc37b02563d1a49cc7b70f9634f48ee923690e711b4439833f09c124ce0fd828c920719e43f8853b126647fa46acd310f7d22662fc8655211d1a8e351820090e711b492f912490df17e49224813825604947ac4805834e084c2fc82a51ca6172412d47e7824a08423bdc3370d151d4e2a891508733376c1cc89a6848b1724122407d80fa4392363c0dd1d4d183e0658a7a818b108406244bb81b612ea002c0d300090de61b383788a8b01f4638448b891615121dec3010779182e3378cbc88df00cc62743678a860d9a1b2c46f06c901de01f807683a3034c0e845d38082182a2d4c2bb0d8d043e0db810e818b06dc06241438376050a25dc1b726590bbe63782ee863b3bc40a882d720810aae2e091c6843b09f41554127824e083c18e86590612371c57682c5043a32e425d8577066515b6327816325b511ae02d837c872b185c063412d931214d2093c695024e218c18b86f30ce613041848863062e1bcc34b89b7158619cc8a686ef018e0b2419981bf03a6433c6668eb90a3e2caa093c30910c60c5c09382d7029e09e434a86f3025a1a5c58a89b7146a2d0454d8ac3028a0c146c7412d8cda0c244318317024e0b5c0a782d5063e09e434a86f3072a3ffc28a9075025a1a5c66689b7146a2d0454d8ac3165605d4182886e863f3d8474f82f0825b11ac096931909ea01f418f87090066008419f836523764b047644555860a1fda25ac5c5096a0ee2093c66d08e20c2432c8aed2082194410a812688e30c2418b864f08e211bc44c437584260b14131434383ae13c49398101260d04a60948554843b17ec2e9402d8d2a00b2106c66d0d260ccc30b82c91f2505ae169934c805b0d0c016820c80db0ebc955402d843a01b41a1802d02d613d432b86970cee2ce453683751b3228d40ff908686eb0d0c34b89b702d600b40368fc309622c540a28657063613d43448b41167214ec3368661043a29b433b80230b5a2b842fe82c506ea16a42b68b2a8b530b3423383c12406240c7eb456d859a3d1c089843392ae0b7a209c73d1d750dd61668b410a760d341b98361224207ec1ce83af0a96097401b8221189e0bec595873f08ce1f8a10ec02d02d6008c872406d868601b4106c697153501b6011802d02d60dc403684f5096243f41a185ad0d2e19dc58a89b7168229b418d814505e628d4561826d041a471c0fd9086841b008c0368a6d09ea16b459e820d02264c647ec864b08e23fdc2b9420d8a7a0b3416f8f010e6e15f4862406d825a01b498c821d04190d0e25c816b8ce60dd48a6816b08260dd41a1802d0d2e2ce47e18b41153619b45368393246211942198b2a82d7104c1ba834302d600b2219c51507c905ae01186971f8619b4184839302d61c24348803308ea4662209d04906eb12cc209834316062c2c29d8a8b005a008c1ba8a5d059a269c57a81450a12075c6c38d33221613ec57c84671d69104e259834306ea104c4c589bf135a2b044c1441386ea104c5258a931fc22a0a209c375068600b427880230636075c6c3866b221613ec91984131646298c9188b1a88274b544888a6686eb00b41a1802306ea115c18481cd0cd60fc61648f7e86eb13c418481cd058a489a1a1c3f1005a0d0c2098375005a1a5c33b89b716822a6c5368119059a45bc16f834d0e621ce446487470f2228d475e8ac316564d3c2758cb086eb0dd41f8c34321310dd61a1802d08261a5c58a89b715364b545364343886600b401185ad09660d0c1f881d70a7e13c43368d870a6a1a4443943438b5a075c7b4831b09e21954179837506863ec409b856d04120b621bac31b09e2075c7b4801d04320dd4307857319863b221a1c31b09e20bcc32a868903ae3da41a1856d026e00c40808d270592) (ReplayFast.packedGroup 6 0x26544e08bb51341045e08b8cc5197205248c584830f1e1e4c3dd86e5108205a45908145154d045e101821b0d2a31549ab86ed060a051408b4129a5ca0ee42d68225105204a44da89a9138247b44d04129825218843118d951916057c710414993da2ad45128ad715f605240488175199d04a6094862d195a36bc0af8e3a848b27b455a8afb029205d46bd4225806a080e34a8203160e2bd45468b0315662be429c905905a648a2101d23309061e3c3c887bb0ff243d4097814b860a2a82097c56120b20d445754129991a365c0af8e24824f031c81985111f8e1542010c01106120c5c431807d1f4e1bcc185865905e22bb408186490c9a0b5477482450ada0c7c41780c71c1a1c340298ec9222e3ccc28884b3058a0cb413b8c690d2614d450685ad005213bc0108c4f15e21b2c65581268043008401ac69522520b2a010ca910d9e008401a869515cd00d634a8ad5150e48cc182890280431a544d9401186120c5c431807d1f4e1bcc18580350066008425c8133025236e417882ed014a07ec32786490c9a12cc2b680c7044a3b2413b9117045e106c28883890d2600a41a5835f0bfa410c1d781530021049e4da89a91382244c4d04011869a24fc1d6853105760564008802d136a26a44e08eb71391004662c814b1166267470e8c2d002224ac5a380d707820fac7a5897304d2340a03ec86306160c5c184807d040e0854093866f05d60c24093866f0616151418481270cde0c5c32482ed0cda01f41078203040e085410b886306161964019813319ee123434485fd079e04bc59182c9018e0f24669412f83f616b418e8695134a1a5c4db8a9b0aaa2ce2093c30900fa081c10a886306160c5c093812f05d72a4c260412f824e0c241858545025d0b2e4d689c3134e22144df412f824e0c2c2608309062e218c03e820319ee049c2388361025e0bb41b28f470c9a0bac1658b4f0a36236a165c2c90492031c1c482ca85d717141c682cb8772477c1a5412f86120c5c4318217041e19641738db119a617f4854412786120c5c431807d041e080c1038215042e0c2c32c812f006e2a4c8648ee9123e11dc8679151071e154416481271e4a147c19984fb037e330c34c89b9158a27dc2ec8afe825f0c2418b886300fa083c1018207042a0c2c019838b08ea053c256838f096213ec28a86910592252409982ed05961934186822f127e37ac1dd82eb0bba04ba175c69513661a5c2648ac2844b153401a80c705d618541eb822485d7031c13b85de8407080c185830905d615162a284c085d7080c18584c105d601f418b8309042a166c32482ed0cda085c10381fb0406218c1858a930bd60c763cc8699162e2b1454e8b3b165a2cfc169831c8bd70f6c65a459b80fa083c1038863062e0c2413b859b0e12252406385df8c2a0f5c4ba459b84060c2c2cd84c08bb33ae4596459b861201f4107830b05d60c5c431820704ee085410b81fb04061964549847106c2153432882cb05ce28347a3851b10f61e6434c8b1716762cb459f831d88ce31d2175c20306161304184831710c601f4107820704ee0854101831d1526153451580ad0d2a2c546668697136e2a6c51a8e2b15c10b5e33786152415080e184831710c619bc32c830b00fa081c107821504ee12c445a90cf19ee080c2ec812f05ae340417682eb1962166c1c7822f0592098428c84fb0bbb453434c8ac5153a27dc6658b2c8bb3196428a93a511f64ed41ed85df1dd2454216bc07d116a083c10a80ad061219bc1858217062e218c10384b119ee196427c868905ae346c17682eb06fa40cc2cd838f0bb2177406086930dc613ec6278caf0d9e4e7a16bc07d116a085443182170cde0c2c258864f0c9a0b5c774814f071612b43488b290d3245344dc89f716762b8c4aa8b3e84070c2418b88630cde01f445a8cf7219e081c10a84b1041e09dc32c8cf50be6080c68082ed05d632c4089859b071e08bc16482610a3213ec34885eb07761a5434b8afd02ca2caa680c64d14563ba267bc07b048e2d3c06348b5841e0c24337831710c6081c13b82150cb21c24019854d1a360e2c23a814f05ce12b434888b499eb1964184831710c601f41038215096219bc1858cf705da0bac658859b071e08bc1648261066606fc28c86950a2a33d267bc07d041e08540568309062e218c10384b10cde09dc185864f05ae3ba4506814f0716031c37184ad059203cc28a81bf0d2a33d634b8ccd229a26dc5618eb916550c361c685c50619334e1af8920998b2c3c4e58a07166e3ae4569413f827e2712661cb0f155a281c59b8ccb15a5067e0cf86cf15c932be4f38ad715be332c5584cab8d9e051456d4ca7a316120a5dac1751f9922d65158df1116a3b248de4b298b8a455a515c3d11f9122ce68b8caf1bce22cc6e949758a9a17ba49fc3af075a0982490ced3176a1042414caf3169a2d4c6a88b0e8c6b0d44587419f905232546f0815b1b4104be5038b0f166e2b4c4e58d01168901f632c8309062e0bc449086490c9a0b54431812f1c1a01ec122864f00fa031c1998389169e067c0ce90430c6a09dc50685fd06be0f241a5485b8d322cb23ccca07164e272c5568ad3168a1e6459b412f8612248416a807d04c61714386407d825e01f418489210c92216c2608309062e0bc4490886305921924327893e906710dc850412f8612)) (q (ReplayFast.packedGroup 6 0x21e634a839880fb014c03e486f823a3c52409c64b10264c62319d0050945175e0eb84f10636347a2b3d24d10f1128e0eb84f106863dba1bdc31b211d081e0088207068b0d1434a909c868b1a5414fc303060a260a103c207274612e410393a3053e195427890d7040e0dec14f8345002220a434a9283149614245418cfb21ea044c3f884b312910dee14f820706360044414889912ea43d408987f10e661e2c34a82ed14950d1610393a30be20a7c32a8e9a840f0a7c32a82070bf20d1445a420790de0a7c8118207116a0c6c27a8661002220a432a91cf0d2a1a5c4d28ae115862cac51a83c104da1a2413c837b05562cf429e8e290bae18cc8a4437ba33a159c70c4207853e22d41bd902308de21bc0e38829040e1724251420789d6198443981730d2a1a5c4d28a35158605ac103874a916b20a4008886f239e1a5433988d10d2e47248a6486f853e195445a832110dd22d634a8973053e408c41486610cf21fc43cf878b0e921ccc00888b5097224aa4a4c1d706361e7c3a484f1035605cc4a4934f157a2abc8698ab89293287451690d3144d24ae0eb831b09e224ac1358113035605cc4aa934f157a25245578ab308fe397a4aacb0b0232271a45ac1d706361e7c3c584f1201624f44aa84af130622d453185c1055605140a9919d1b5525ce14f90231052198433c87f1002225d408986950e921ccc135897292eb429c0eb910b24e63d4c2e4857292e7282449e8e5514a525565338a5714ba244c49e4949957a4434559456d8d2a15b2495ca3d143a288c4898a2c92431a5451a491f86e20aaa489d1b912523af246dc69514ad221608e8d3521de19e214fc29f0bf245141c381a7058a3fa472985c904b90bb613582df21462a3214fc885002220a434a82ed053e236c1cc890311a227740488a0e91a30b3418188d105bd240e09a839900190bb62e480ad04e20bb247ec695225a4e8c18190f50fe2333439983030ce64b648a648db95aa2a1c4f2830325b2234676190f4910b12e40088829110a218c87a48858972333425c87f10e66004444248b594ee299c5318a4b0a7a119c3ee8a5291671fc43998ccd110b1a5c34a93a3136e0ef453648638d2e1a549d1830314d921361b88250862b407c18a82d3149501f613e807c905f32fc28c48298b5a44d401647b189ca13723cccad7012228923a9c27725591c2676984188de721ec7608cdc8dc7184495646cf936a0f044d046cb8d22019a338c7f121e918d60488a408bd71a5457045df902e21322eec6971399176630a80c6861b19bc960851506190a6e02a829a8b3719b469f91c5217616822b6c6971469121e3d8856c87271bbc1c9866f08e6145443d8671090e12b22b6c66f08e614549d286190c1610f49a24555862a40342a8c2650a9b0eec77d42cb8cda17d430882cb19dd15162fa8cef23ee21ea28fc1451af10b2e1658e8889a320246c384d08223193408844d1a21613260ec8c2e88e318442a38391087620fc882440f967e1a645a943e58d322cea082c35102090f8e34c8b2687af3b7c56243d387a62a543318aa687a719943338b20879f13b47ec43c99452024456d429587a60a521c7ccb315c50e362d68c5b00590e2e57f835115c50e262e288fc86bf262473e434b88e6454218fc63515e50c7684b85ec862f42f4260430da2aa0f92185c4770ea50c265128ad7012227b2178cd2918b90bb68b98cdb0e1602b412e801f045d019e343806685d70dcc7a342e1875a3d1a0f9cc531a8231b40ab8d7e814b453c02981f3014a103c060914084d3119c13442cb89a21a4a134c175099d091655085b3153d08961a69112842f143446842038cda080a10ad10504821682107c24d046631fa103c7f30cf1080e2a390791cce168a0cfccbd18be31220a5cfe51f4244920a4c533208d04fe1428a3e824f2c344fd8ab4822f00fc686410588c64dfa03ed3a7054900d69ab8b0e805316bc4e54011862e0c24431807d1f4e0044010c0c71b0e488a008c309062e218c03e8fa70de60c2c32c8011004207ec1078217042a3a7c25c8ee905da044c082810125b6049c3378117005200d44e489cb12de26d44ca89c112f227144c6853b0c0204a60ba90ca806b00b434a89a7135a270c4df905b20ad00a603e8309062e218c3798fa7022e031c22a8511006a13bc29a81bf0cb2008410b821500223a7c25c8ee905da049c337810502024b6c107891f061604a465c8cc5005216bc5848a0116663ae456640299f4e031c22a851109de14d488d811303f605240148921065a24fa014c7bd0f2200a4653813e829336cc4208b50827f2c245868601048904a603e8309062e218c3798fa7022e00440108e9f042a3ba4176810502024b6c10b86590972049c337811303f61a5401689b3025248cc241878f0f221eec3fc8db3029643d2094ca8d0aaa2c0a01ac07d06120c5c43186f31f4e045c06384550042085c1078659042a004474f84b91dd20bb4093866f020a040496d830b123e029446585fd07c6410c0fd853106660aec1238249033e00d457889cb132a04fc4bc41178cb20c2418b886300fa3e9c3798021042e08540088e9f040e12e477482ed024e19bc32d8645020a040496d8113041e247c05281fb06160b84465868d0d1e09dc6c385e90bde1a0c1dd8535037e0cb4094806f022e00d44b789b51352) (q (ReplayFast.packedGroup 6 0x70c358875501724bec97980708173377c05c8dd88ce331e417e8c9086174b043778ec920de0c2a289c633025e17ac27b831b0cee19f42f986dd013a10147c98513025e219c0d581130ce1219e33985531d9241bc3cf84c08fbb1f2c3b8893d12f6260c2f289808f3f1bbc1854513813a071c339851309811b7618d84f7222a4c1c08092e71cda3b2436e865f1f251b7628b83cb08222a0432391168cef04bc2f581c71cd2197418d84f71ee218cc33b809d1f26445c33990f50fe21b742ff8939127a1dc451946dd8d263424260467789ee0c6c88a9307020239b4384465d8cba027410d8f928cbb13dc18d865d222919c687a87f10d2a1ccc89687711a31114618d84f7247e07c60e980c7079a11440f8421da4d604dc00f821c8cbf0274164845901e5197698381011cda23347644633825e17ac32e835f814618cc1af84a28cbb04bc319850d0a223e4c04e84a28c67099c33589e908a6031a1afc1d709ee028c98385fb04ce13641af45eb825e43d43f887ef0e661d2439e88b30d2a18cc2f58a8704d6267c08c865c8c67142434b869521ea1fc43b887ef0e7a1d2439987b7025e19cc8c086330cba45349d184f51c4e0b342fa8b410a76342c69e465d863613c40eb87bd0bba2acc4c98a83095e3aec55c4633944612e451a45dd9e4624a4745459b9e663f940d5456d8bae18cc764425783d209f2097c011025d086e2f985d9273504be1a28011043600b42da85ad025e095c2b68ff10c22151c28283148adb0c6413f85f307ce147427788b508ae1a2409a8399173a0b145ca80dd05864aec2274257825e086c2a9825712410c5630885470b35095e01685b10b6a008c2d6854f040648f456589ff163e414c7f542038c22080a10dc011025e086c32b84f31b32095c18a856d0d2a1a5c9d1922f146915b612b91ce8aaf195c8a142578972086e339821b11b6473c10dc12f04ae13bc6cc827f0d2a0b1410d4257862a095c2ab856d0bba1a5c4428a208bbb47e434b89228adb276c16691f90bb9155e8e7825790de04bc27781c704ae14344f488bb0796031a18ac12f062a17ec2ab8657226d155e2b685570d2a2c2c4428a028aaf19cc46d812f10ce153c34a85090f7a155c4428ab3073233ea2abc9eb13c227bc2ab89488adb24f48e78677025d153e16b907e862b0c542a7856d03fe1a5c47c454fa39e0c5636e8315095e197434a8a19139e289c2a78976862b1b7449e812f0be6085c2578a4321ea1fc43a4879f0d2a19c45298a4b14c6299c23381750fba133c18a85370cbd1b7636e88d50ce6236e6668885229923568e786dd8dba21be32e8695144622144e746dd825e24f433bc21704af1a5487a8a5d14ce1fc4232878b0732120a10dc13507322e5c5cf8b950482095c1268b9116b22e3c01f90f0825f154c008821b025e17ae34b85ea8437086c01685ad025e19cc4758ae88437086c09786770dba0bb40fd899b059a1a544538aee8cef086c09786770dba0bb40fd869513ca1844336889f15ba3c6c5574677843604bc33b86dd8606266a33bc2ed03f6266c16686dd0d2a2baa15ac2b51b65086e46d812f825e19dc437812f0b6216d401685ad05da07ec10d869727462cf48bb8c7f0e62088461e421b825e086c43785b10b6a00b42d682ed03f623ac55291770e721e448af84b926ad21be09785b5005a16b491e88eb225904be1a2821b05da22cc09781fb126e4e8a3dec2cf21f104be25c82ed03f61a543de812f10de2214546486f859a45dc45387370f7615841a88b0b0b8a23aa097cb07154a235409747bd8d2a1b7482c82cd0f7a1efc54687910e760d4443748b3a39e1a5425c89fa843722cc666802d0b5a23ac10d48b38ce222cc33882ed03f624ac49bc2cd0cc2499c16e492b8d2a2772459c303060e25a2338c69513ad197e1dd82650bd901f603e821c890b0d44242465d8ee219c22a7c1150cbe33ea1c9c6110a9d0bb610382ed1f5e0bb4339865d063222cc2d6802d0bea24dc1c48393264e1302459c69700220bb449591a3116643d2495c2ed002246b232ec01105da081c32e89218d2e16d401685ad1f8629b451a8a9b18fe07fc3308303059a45c4110915d0e6123e634a8ac30a12218c72c465d8d2e197449582ed26760c1c87a87f10ee2248232ec92b05da1a5c34a8ccd136e0c1c47c81151462284c32e8cfa9257004417691ce8a9f151c2a748f983fe0c1c08a877105ca1fc439b86790f764832176c01109720bb410388f9053e16d44bf48f98966081c506892b0d2a23e2506c2ed040e12cc01685ad143a2834475c91518fe13444754a1d8b6a00b491e898314c6297452589d710da13ec43d4a0f8c223cb2506c5b50ce62b9410d8c55217200d2500c84314a527ee2848a5d1876295a240c31906b50bb6008834505d90a7e14f909c85db12e4008820721ea1fc4399878b090225ac34a82ed14e5120600890f50fe21ccc3c5869507320bb452e848114ad24de1628319228a24dc15249cd859220ac063496d934a25b2439c4e710e5217e190885e92a7151c4a949c78876352a48bc319122d26ce0308e90934f036c6e744a78366129a4cec66f241525d64d181b092e713ac2fa8ca11d12433431e887e92ab45ac349494988c636da495c69514e5234613384f11f6a031a45ac6570bea2d22240c351090230ea44cd3af1b61) (ReplayFast.packedGroup 6 0x6c40d6810125cd1c5e0f48011043d1abe18c82ff09a30b1440242b7856e118c2598a94856f1abc555884b155616bc55387cd056e134454c42b78a760f0415b85d08d5f0d4482242b786a217fc3008aa71e5a34fc54a84fb056e1874357455b8a76397c38b87a10f461ee43bb855b0c3a47ba379c5f71b7d0a860ff82a08a4b07fc7e042a18022293202ac0550fb24c8415085248dbb01543ec909b1122423a342c3ef1ce6161a33ac0cf1b4919c620e83e90ffd197e06e8ed11e9a09fc1f392788cbb1b5c3af8495085620748834633808201cc9b680d31bad17ae295817d0f6117766a48c7302ae36122e9cfdd1ab516ae88082068b2f21e4663455da6c625e2221c4431ee9144e018801d043d142e6fe842b1c0506a632a81a8895b09948d5448b8bf219547444477969a29cc18389be8143172422b895b0bee0db4228909506ce327c0508c7d1f16442c7408d3288a343ec228447581220034230c70b19b645cc1314405880a25e2228c45712b617dc1b690d91ce910562f88e9a880b268409a8cc701563b3c4b743fd80aa45f20d4c4f703510f46751819482cf289408e89d082bb0574635815f1af905760ae816718990f3639b87310e421d1c14790911d150e560ba8a6886df05d4745436b8bea0dac3fa81fb055a0a940478265032a40947d6436b8e621ce43a386f91f5a0654132808f1e910d9618c8b34862b459c420430b878e0d92175c68506650b6e28583cb11750ae62f980c1079a114c20a412b82560baa15ad1270e49095e0ff82b4848729fc2d78a78844b016410f421b8116021c15442158a220752106c4ef24fe322406341f98e661d242ee41f181460c8427b905d0aba06b2050c4f701420dba0d7c21f03d23e7a07dcf2b18c902e600880198032154c05c80fb005a16d42d684b311d612e4376923d18aa4d5c96a86748173006405c812f005a008c2d68ff10cda0c5463f885912e608cc48b40b9803203ec01680230b5a04bc7f88547063619b43088915062a31fc275887f045a074c13b85e90de619f42cb8fb1017103ee00c802d004604bc07d80a30be64514088836b2492217c1e887e68223028c2f9914509ee0c6c0f8926a81f70064016812f004601a62f98e2701f601a200cc345003103ee0e985f31cd2086c0634069838e17cc734865c803304bc2f584f700d2195c6cc801881731d8c328401980d217ac0978e270032075c7c683fd0945006609780b903a601a432b85eb038e0c6c69b8553018e00643378d090c16090c7ff4019825e02e40e980690bd6071c0638e2702a603ec3368395222e05bc349843f00320dac20840198cda04bc27b80a1033a06642068111003208b42d540fb80d204bc2f5831b1a6e43d41b580fb0c8e444c089825681f704bc05c85eb00d2071c769836b03a6031c0b78411017204bc0cc80fa82df0e5c77140fb825e01a42f5831b1a6e02e40e981c7018e2a4427b90f50ff21ab43f88153065606fc713847d07ce02840ce840d080a124400c846103ba06bc348844103f2269429d87f701f61f8c0b782db101507e661a8d22835f04bc05c80690bd613dc0ce8e27081a02840e3801903ba12442308405063634dc0e980c7222e2a4487a815304f20cb4195847d07ce1a4c21f81af134a38dc07d83b7266103ee87a87f10f961edc29d87f71a7a405c3f1804b01f63a5c19c83371c5d06be6ad8d691ada189410640b980d212c40fc866d0bd604bc03481f901720c6c19981c71c4e08549368225035e3e4c03d865e844b13dc2069194842b13dc18d81ab1cae26c430b8693087e08520fcc069025e17ac27b831b21ea1fc43db8d3703f2439c12b8113035649b411242578d2a08363f7873d0fe21ccc68c87710fba292c5008a6283f31fbc39e87f103f226045248a61108629420fcc7490e661dc42ee8a14817304bc2f580691c4e071c18d89cd0652445c0d7840d01720b241ca820d087e42ac2e283b8817304bc2f58069139a06bc88b8153152202e20d7c4f706364454983812524da3b2428b83cb150102e6194831b1a6e09e471384f707ce103420280b924da465205cd0f50fe21f2c39987b7063606140d5811303f21fdc80b80b90bfe1a548fd8d190ee240aa05ccd3d009614ec20d86931c6e2b0421f823d04aa22b405c8de31b464bec64b40b9809602e433882b905fa3c9c49881c11bb901a609785eb00d206bc228821d89ee17ec7348e6b0146417498381011d9214143489038835f087419681ae843b338412b8ef4835f0c6c27b85fb014641749838101043901a60d786330ce61304097831b0bd613dc289923f063613dc7b8868903a60cac7c98f57181e445c21e806883f324f43b88cfb142d06be2f5812f0c6617cc33e851303a6154c7c981af2092267421e830a835f04bc28981d31f26106c2f586330be609e4196832b0cfa0c6c27b923f0aa641243378d09133a182c88b843d048612b444281f9035e122c20841f9814210340fc4243829e04243cf41f983f6124c256864b0c9e11dc23a803710de07e42e982431c2e388c6e48e391b4238f4157828100c24b122e9d3310dba219c2e948858fee2692437c86f1af206f46e8486f837206ec6cf486781ba035464945d3a5da320c7088e130ba6383a36ecc871c42387c70d8695028d19de28b86171a7d15760808e6c817315742ad804b0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c0878f090c3a1ac47838e05075a1162214c07f00ca03ac700842101920acc363877d0f6639c40de800f9b863f946c64003869637f40328e0301d6380407180e11bf237540018dff010a003c70382b30c4a269a007cdff01be31e40758e011c0610a40078dfa885310840209238801f37fc04280e11baa038c6fc806501d638040078df7055e269c31583ad1c09003e02b8dff01c6037c63c80eb1c02003c1cf829707bb3e5c38b439f98f233c46f4400f867603ac700842101822f84358875f1ea20e042bc8493092a18646c6868d0bc22002001c0e11baa06dc0718df900ca03ac70084210192000c35886bb0d6a1d7c3c38da5001e11243638df7066a0f9c7468e06800703846ea81b701c637e403280eb1c0210840648be10006112466b86c707ce381470383a11bee36941cf8f07001d0e8674691310b1236c21cfc337075a37ea007c0eb1c02038c6fc86c71c0e1084064844907ce03846ea81b701be31e406083810fb6124c24a85791b1a44c46fb8ca30f5a140c26183dd00660542001c0e11baa037c63c806501d6380421080c90f021df4783839f021e000c738800f0fda370c1c0849320c50e7e0718df901822f8415982af1c0e37dc2f1839f07be1a346d8439f81be31e4075858b1c010d2e0758e011c0610841cf83a11bfe0d042148cfd01be038c63c8df905660abc1a58e071bee1e0474686b50b1710042c544299c060e7c1d08dff01d6380421084290d821b1435a8787069637e407680e91baa31e47df842f02c2353a214ce03073e0e846ff8341017a10a463c80e901ce37e46ea82b3055e381c6fb8e8d0bc60f9c74788dd10c213a46f48d4f263607a48604429874237fc05a80eb1c02108406489291bf203b46ea84291a9e05840c6892b9e2e3efa494c34b0f02248635a8c64885303ac7008421019210bc35d8787085110be03789211f7d0e860758e01084210bc3c0877f0d6a1db435f83a11bf2038c07680e919fa375463c83eb10c23efc6a789218fda129477843a181d63804157892119fa24a46fd8c65074231e2494c86510e2130c26281850302370a490cdf701d6380406f8c7919e237a447cc297212d162e0e18dfa885f03ac70080c908920fac1f48cfd1bf6038c47c8df8873f03ac7008e03084201ec67e80df01c6038463c8df9085e335c1a58e051bfe0e7c3388dfa885f31e402f8dd501d6380421080c90efa000c73887ed20ca370a1a5c0eb1c02032422483e70695000e02f87810efa1ad4087800300e50d2e73780eb1c022f843638cd71c0e38142c5881b06964b9203dc0eb1c02380c21080c900fe01ec6c68061037a1ecc217407b81d6380470184210192030405e807b1baa039c6ba8c791bf200ec03a89310d760fbc3c38dfb11f3335c1cf8e0491eb31e401d80eb1c0210849b5407b80fe03ac7008e03084223d403d810e91eb03ac70080c9085f1df4214c44907f30fbc1ce8dfa80f7017c03d8c7881df353c0788dfe81d703940758cfd18f210bc0778fbe81e306140c48dc302024422077c42f0852381c0778dd501ca33f406483f911ea353c1d180f091eb1adc380818d03910fe60db86911c0503c66fe842f0852381c0758c7900be039467e80f11bf20fe4348850a87f31ac43af86b50cea37dc1fc84930d22380c32e88db9de236321fcc3811f6e4adc19a8dfb1bfe0fe4746442f81d603bc466442981d631e40728cfd007603bc6ea80c9085e380c2148073100b1fb40b084a111f510a61d18dfd085a10bc70180f11bf20acc0758c7900be039467e807f01de375406486b108521ecc0d98dc2885f236c6fd80f11bf203ac63c805f01ca33f40778dd5085e06dc47a86b51fe9116663c8dd51f7e1fb40b08d4f1de2124c25288051bf910a635986bf0d62236c6fd80f11bf20acc0758c7900be039467e803b00fe03bc6ea80c908521ecc0da8d8d020e11641f68dff09b2060a22cc095030a05f2214c42d085237f46ff84591b4d236e1cd8dfd085a03c46fc82b301d631e402f80e519fa00ec03f80ef1baa032446d88f911ea1ad47b58dbb0fda23ee7788d4e91f303bc6ea81b7036606d47018dc31a76363246dc0ef1baa236c0db81b51c0623ae2508d8c91b70e6c6fe842d01e237e415980eb18f2039467e803b00fe03bc06488cd1ed523564308d4e919b375463c87ed02c23ccc6a74505973e1a22187c2cf03fe36cc13687b50e8e0c3a10ec5fb043a366486681d30c7e176428248b391f6493c01b437986ce3fdc1bc4551a5161cc47578747201a154480f43d1822a0ef40e283d0881f103c553801114f212e458489c5241212cc59044158caa10522a6c2650a9a133a448cf411fe9221618d909490df0c04547420d842e14342fd84ef0c821a0426e820d1312027c4a2910b01da0aa2433c4d92595217e21a80c69027123c736457386e2204c2b946c3a0a21b0c0d84243848629d242cc01f261d160e216858321623bf400a800726f20e0a425c61d20d215ec6528767017220963e285ba8c0b18141e2481d8c3a112a405caad00322a82402cfb7070a38b42c18dfa8fff30cc47747f982ce282a3fbc31b03511f9e17f90bc8fbb09b43ecd13f1e451e2e399878b0fb1171e2e3900e8fb30b7c31c91828f7309b49348f228f6f2d1c03947b18ca21e8e0f588248f3f019404284251e111dc62d783588ec7) (ReplayFast.packedGroup 6 0x5e407e8d8c8bc306140628dfb0006002c07d8dd503ea192432780eb1c0203245f085e118f2162402f863310d21ad467e80e304e6026c04e8df9260a369c6fb8dff083a36922f0c1850b2703146fd80eb1c02163e07480df1bf233f41f788710d8a1e1c4708146818b03142c5c3af18f107d60da814d99763632078c18d01e1031607d8dd50b1636340da806f0b12017c00180eb1c0203241ce8dfd083e03140718df91e7a1ad46d28df703ea053404280811bfe370c0868026829b01bc07d8dd5073a37f406280e31bf2017c2c58d8d036a03ac700841f0b123cf435a814c8b17000c0058cba8b1303ec00580030c9a19245f088010fd903ee00580030c9a19245f080e718f203ec6fd8589100236340ab852b1a9e123c26083ad2179162607d8dfb017a030473f8df91cb633f40738c790006192432780eb1c022f847df86b11e3216241f383eb1bfe0cfc43391d31b86173426a87eb0316353c081805b006e22e40fa8de920d637da2c4cfbf0d661afc001888f11ba09fc2c440fb8182396c67e80e718f202f473f8df900060f7407d4589850637a46fb81eb04ed03ee0758e0107de03ea077c4c301dd135600183dd8c92193c5f0827f05060f72077c8651bfd002e26a800b093e37f2005c00b1bf6037c67e804701d638041f7849319321d843b686bf01dd1356249800b1bf603ac7008c79093e37f4020877a801703ac700800b083e11361ce8dfc87bb4c146fb41079e7a31e2005c493000603ac700849f094237f46c68107001631e447b86db14fa41dc6e1400b820e37f406480e901ce37e46ea81b500160acc0a341078006041c07383dd1ba9041e0018c79020e055c6a7810300b6123c0e9813282730614008813887bb05541e1cd4f0022040c409434b893e0d2c6fe43a1883a37fa078c0f11a9d03be06f8cfd01ce37544308d4f0192025407781850312130c079c58f1b85000e00180eb1c0203240798dfd074233f41e180e91bf20f746fd83ef076e381431587af0f023c1c2c3842f8d2226f21eec3af07870e8467e80f31bfa31e41e180eb1c02107c06483dd18c910a62498c9887bb438435d43c380060e8467e80eb1c020fbc6fd80bd018203cc6fe80c51baa39fc49f40c599fa31e40758e01083e03240df80c5020e1bfc3c083c31bf60f7422480cd07ce0fac1fccdc3260637fa1eec0eb0a463802077c0c910c2025464e80ee8787107c1f790dc8743000c06f80e118f237540838f3d01d6380400180f301be038408382731bf6038c6fc86b10ed60eb470286911c0e26f4306434b892612840028d8c84e7038c6fc80df18f203ac7008dfd0192010403986b10d761ad43c382730c4a051a139c0eb1c021d7c64c849301c237540718df9083e0194064886b089a37fc28e85851b8602040d9814d829a051e3488e06820f37544028c7881e70e9c0798cfd01be038c13040f3874e38141ce8dfb01d6380406483ef01e637e407680e918f2041c0c181471c0d060e211881c828f1a4400141079baa1e043bf86b50d7e10bc46a40f380060e746fd80eb1c020fbc0478be101820e9c702849f057618ac1d48c7901e6060c295851b028e108c6ff8e0725ca13542c9400381d638040608e030842000c2908dd501ce396c0768c7919fa37e40078dfd020e0e9c0c1c0eb1c0203247028c650c5641f2083c003001e37f406080eb1c02380c2908dd51cb60fe467e400f818203ac7008e030a42375472d8cfd01ce31e401d80ed1bf2041c6ff8183088e003c70382b325ae38041f78dfb1bf209fc14382831bd237dc02e83dc8307041c6ff80c101d638042908dd51cb633f40768df90842060c13f8287050637a46fb89f32036381c2e682b30c4a23847d18784830703040758e010a42375472d8cfd01ce31e407dc0fb0b79041e0758e010a4237540768df90182396c67e80e718f2108419d83eb020e379436086bd1e0e1d5495b84fd0785041e0758e0107d609fc14382831bd237dc80d85cd078a24843b740039c060d2c6fe800319fa060c6ea80e7017623d46ff40bb81ce31e401d80bb01d638042108931001f03b46fc80e718f201fc03280eb1c02108406480c107ce0fbc22c8dfb1bee0cfc15783df0b9a041c785871b0d9236d40dd800e820f0a0c157806504e641ac0ee8de91eb6248433a81bb037a370c0838d8c830701fc03280eb1c02108406481b70306269c0878f090efa03142248c7907de03a46fd8df90c560ec47024183817603ac7008421085231e40748df9055e37dc1d087810efe3c1c3b686bf0b1237fc19d83eb256e1a741e184951b86130c0c18d8c8b1303ac700845911ba37a40f4822688b30f9c1f78e8d067e37ea1d0c0eb1c0203245f0844919ae0f9c1f58e05074237fa214c1b701d6380421080c9018203143c087ab08920f9c1f583ef1bfe37ec9808dc0818b01bc0df86b5119a3efa05dc06501d6380421080c91c0e10a46fc80ed01d2375463c80c51bfe0cec1f5844901761e043bf85890eda1812062ce07085237e40748c7901da375403280eb1c0211642c587fd0f021df435a87a91f7e03143f68161092623ea2c5c4291bf203b46ea81b701d231e40758e010842032406086030d0a37ec2c487810f56112428183e7098637022c4cf070d6a36a46548fbf092636340b088fa88b337540db8e0700fe03ac70084210192)) (q (ReplayFast.packedGroup 6 0x37ea007c00f00160cb46ea402b8022006e07f8812802b034441d8094801f003c49f8dfa801f33f41f78047069a111400a8045001e02ec0468dff08220ce41ab801108fa00ac00d8887026e04646a740bb98f20fbc02380d10016375407781c312621aec3c390da801f005463c8cfd0eba003a022c01518f237e467e892107de1b043b787810b7a2374470827f050637a47038df703d227cc13d8dff0b9a33a200accfd07de011c05d801b003a01446f483b71c0a15640798df911ba01143608015254903ce30683ef008e002c6ea837f066e20c41ac89bd0eae3bcc3af8e031932125424981511b1902ee1db800b1baa381401180bb01de33f41238de907de03cc3ad911d066e1832079c3ef01a21e04313844a81df108c2108e071de6380a05dce05002233f41f7834d01a2002c6ea80031bf2096c31580bb1b8603bc225877f0d7e21c40c281db097224ec1cc8d4e81df11140058dd50006108c20f841d0842381c6fe8dff1c060d044338c7b0fd2176c20c40bb8c56008c1f780d1000602ec225841b018d02ee1f7804701a21e043bf875b0d7e21c404b8185031609fc1418d4f1bee04d438b847d0aa60d72005c00b18f202ec6c681551a9e0ea41d7804f076a37f46fd8e01066e107c1db801101b6381406f8dc301fa03cc67e818907de03ec43880bd094e03bc29086c502ca37e43c3822881e702ec6c681551a9e002c63c804f075e37ec1da8e01075237f419b801101b6037c6e180fd01020edc20f81b500c2005c07580ef801631e41d78dfb076a38041d48dfd066e036c1db8e05083e091c6f4911d0eb61e042918448802f381400183e7015209fc07782470526005c6f48df706a20d4c0f086a281df38146fc825b0c56197c14b8f94802f091c1498de91bee012c2ac81e1002d03ae0408e051bf2096c315865f055e23e46fb40df820204c409b8185033611f467e80bd87de1dca05dc00b18f202ec1db8e04817702ec0058c79017a03161da8e00817b036c831849320ca0ebc69d8dfd1bf6380c2858c990a423c1c3c08cd70ffa11246fc861d07d2381c2ea8dfe8177002c63c8dc30176353c1d78dfb076a0ea47008dfd1f42380c0a98187092632643b28701097502ee07f800b18f2004497384b102a101f6008813480f7004409b400f8d763192005c06f037e2332001c003001e33f406f88cd001e33f406f8c790016380c0018dd5036e03ac700852101923cf435b8701039d016602f81b70842369435a8f3c801f002c70180031baa03ac70085210842032400784490f061c0425d807b1a9e000c6ea8059030a0624079400f81d638041f7800f1bf501ee0758e010016380c0018dd50a4210840648043031a03ec6fd800f241e0252007c05901d6380406083e707d637046ff40038006030472d80ed19fa37e41ee800f0d82030472d8cfd01ce31e401d805901d638040648f871bca025c6fd8dff07ce3702007c07b1a9e030472d8cfd01ce31e40058e0300063c1c35a8fbf02ae36340848151021a124c6fe800f256e02ea03dc0590016380c6308dc30376000c03d81eb0182396c67e807f01ce31e401d80ed1bf203ac700800b1c0610846328aa90d660acc15786bf1c0e37dc65b82770bc609fc6f28dfe80f7030472d8cfd00fe039c63c803b01da37e40758e010016380c21080c91bd2319455482870d660acc15786bf1c0e37dc6f2809708b237fa02cc4c300f603146e1807d19fa06240c58dd51a9e039c07680bd00b2096205ec003098601ec0628dc300fa33f40c58d4f0206002c892813880fb002c001864f0986031426e84e90d0e1a0c89284e31b8601ec0c280bd01c237540c38d4f0206014c99f888305ce3ba416a83db00f9031603d818502c6000a03dc00b0006031467e80ef1baa039c63c807b001e37f4083810d1b1a053498481471b85053649086ea828f03b46fc80e718f2000c0b184d5032e1fac0ab8d4e821b04247ae41078016003c6fe8e03037606f46e190651b1901ee0778dd501ce031467e800b1c06041c05a807b11ea37f405dc0bb1bfd041e06480eb1c02002c7018421018a33f40778dd501ce31e408680fb1bf6000c2808493020e0532086c9210f5503be0628cfd01d638040058e030842000c0648521036e03bc6c680fb1bf6041c28087ab0db21f7c1e141078016380c24a844c81f70fbc907887081e31ea428140c580060314077c109029d03160758e010016380c0708dd50a42037c0648d8d0fda1c9c37f86b5020d002e00180eb0192002c07d8dd503ea03146fd859318f2162431986b10d6e1b9c38080ef1b8618140628dfb01d603ec2c9858918f218cc35d8787001638040788cfd01c637e408691a90a3a1b1c0a3410d81e233f407d8dd501de370c0c38d4f00a6000c08180c51bf6164c2c4827301d631e431986b10eaa163c70080bd098621946ff83411dd204c2077c0c51bf603ac07d85930b1231e431986b10eaa163c0018e01021a05fc88480ee81e303146fd80eb01f6164c2c48c790c661ac43aa858f1baa000c700818901e2370c6ff810d02fe178626188648b27163c07d8dd50006037c67e85930312058c6e1458f818a37ec0758e01030a163c2f0460d875237f22f0c5e11b8606140628dfb0006002c07d8dd503ea03ac0648c790b1218cc35886b70dce1c04302c1cb0a3a46a42618cbb0c07) (q (ReplayFast.packedGroup 6 0x2c5f080d303961bfc38086b500aa37a47e78df90b8614ba02acf53080e2f84254829700aa37e46fb850b1945037e2c5804519fa06746ea819b1b8606cc002851d0016061470080db03961bfc35a81a500062f8479c8de91e864912035c3e708020e842244045800a061428e806b1bf6011463c80df1baa043470080cd8196002c7df80cd0d6e380c3808c8e821b01ac1d58dfa81f737dc3078df881bf075c0024045808a01ae03580d10196040c700406b830a001428e80df1b1a01ac1da83a91c0237f420f80fa80d7061428e800b18f221a470085331baa01ac39340df800a061428e800b01fe3cd4701800f18f221a470085331baa06dc495406b8dfe016e35a8fbe801f12e402740058016001406f8dfb001e016c0c2806b07ce0ffc67e8047020603167df80cb1f9501ae00280c5001f00141d98dff01be37ec002800b076a0e8c63c8dfd084a360c007806a820f37f400580d3085e3fb206fc3ab0009033606d800b00763efc35986b70d7e1c0404a9089019a0f9c1fc407b81b6002c7a78780809f03fc027807a805710fc2c28dff0bc2146a00dcc7900163d3a002ce01001e002c00d8dd501b600146fd802b18f20ea402783b71bfa004419b92e701be03fc6e18d8d00d601de6e58c9880e3036c005872701f61c0c67e8787002e1122015c0051bf6375406d800b26da1aec3c3802b00ee01c4701852118ad01c61a5807111b501de00183e707de152467e4071836a002c6fd936d0d6e1c042918ad88057002c0028dfb00de37540c2886919fa066c6e181b300e100166ea800500563632002c39d1bfa0ebc63c83ad001e0014035c493062d016e007807c80373804007800b000601dc6fd805b075e0e741d68c791bfa006c7be81331cee380c07a8d8d092a01ac883401b9c0a008c7008c7901ae37f40058185033a065c67e8dc300763efc35886b30dce1afc04a908907ce37fc19f8a5b05de204c00d80f51b1a06e432e817925fe380a03bc00f00ee31e41d483b71bfa38140088337083e04d40c2819d19fa011c1f78871002a051c36085870eb61dc203bc00303b6002c0c2819d10d233f2038c00b18f20104038400f801e380423e800b091e12242468dfb096212f403b83e7020e31e41d483b71bfa38140868147024a161a0a3c3370ec23c1c3ac8781223a37a41238df901ba18ac3d7412580524d944e0410d8bee0da44649192805316c4014410780162f8406b804126da1acc35d87590f0e0fdc1ab835d1bfa0cd419c83a71bfe381404692e5030615647038de911c6166445c407780ee003c700800b0962265c4d58447135901de0078e01001612f44cc848f1bf6124c03b8dfd066e107c032800307de33f42bb80530a9237540c2819b1b8602040d9810718f20edc00b80fd11b5041e0d980db00164db435b87010a46072a03bc4bd091e37ec23e800b00060ea41d38c791c0a01049b686b10d661b9c3ac807707de0fa467e8dff0aee15247378dd5030a066c09284c31b86053c0d9860280ef002c4d0835d0b6a267a007c48f1bf6041c6ff8339001e11f400583b5076612f463c8e0500ee37a40a38c5b0219051e6ff800b17c200b44d089c907da0f0467e89b518c6145c36e410d9c0a37fc63f8ae504c20fb414d8cfc820f003c062c0030862117a05ac02d081d003e1f3847d00160ed42478c791bf6010400783a31bfa0fdc3ae86bb1f7e01cc67e80d5065e37e2007cdfb076a31e46ea80d30082002c1d180731bfa1acc3ac83f68017003c700800b1baa000c29981db030a002c6ea800f1c0214cc0628cfd016a31e401d80cb075637ec1d983a318ca38141308dfd0d621acc19b875f0d7e41a404a8e0707ce20ca081c3b518f103160078e01020610240058dd5018a068c5f092b4820702d40078e010766040c14d825e8207003c700800b1baa03140ce8d4f016a31e41d18dfd075637ec19b83b31c0a055c6c68fa10a1606646e1803d010203e40438df901aa22bc7fd8ef7137903160078e01001602ee6ea80030d9902d6062800f801e040c0058dd5000614c40ed400f820602ec6fe841f001e002c6ea8be1021a147409c810718f202bc0a38103020e02bc05a8be1001e04e413f8e891e5e0a746fc92f9073d041e086851d020602ec6fe841f001e002c6ea8be1027231e406b8107028f3b34350917d1a9e0f9c00e805702ae11246fd8d8d0f020cdc0a88f0709260e02083cbe1001e040c09c8c7901ae02ec6fe841f00ca3cbc7448de905320a7408341399fd23664385410d8206002c6ea800303b5040e05d8dfd083e0194007800b1baa06740cc81a31a9e370c0818c7902ae363408681091bf60cdc01e815309261a2a086c1bb1f42380a084cc7901ae2f8495a805700063d0c2068de9214a418414c81079bf24bb46fb4103801e002c6ea80bb076e0cb4075ce051baa075c6fe841f00ca37e406e862b01d6381c4de85a51eda2cf439787c7054d03ae0cc85ad1b86237c70181bb01d503ce77985d51c0613146ff40ef9bfa4adc1c28dff0a0e26f205dc3a9001e002c6ea80bb1a9e15dc76685fb073a11140018be101de100c74440ef9d9a15dc3f48f80817731e41ce8dfb01ae055c6c684a502a2418c0198dc3074e381405d8fd525ca3bbc7018dff1c0e13141f48865244a060a05dc00b1baa0e9c0078087072239fc1304045875e) (ReplayFast.packedGroup 6 0x1cc01186b10ebe0e0c6c989bc8057005c6ff80271bfa10946fd802b076a0ecc63c81071c0900ae6fd80171bfe009c6fe833b084a002c70080db07d200ac1db8c7926da3fb435886bb0eaa1e1c43283c50f5e0116261860123ce381a015cdfb002e37fc70083e901b637f4702802b0f5e1e043bf8f070eda161c43289bd0986479a015c023000618746c98e06804f005c6ff8085000a353c005839d093e37ec02483390746380406d841d07d20ea41d38c791c0a01549b690eb0a3a1ac435d85590dce1d543c38de9005608a46e18df9052203e40d98f891ed622bc1378df6802f009c67e80171baa00146a7818d00fa003a013c02707fe380400b8dd5008a380c2908421009a37f406d83e708920ea403d8c78808b01346fe80171baa00146a7849f008a0ea41d392e51b8631e438984c318fe3a3a022c49f0089013603b802707fe380420f80171baa036c1f380051a9e002c21d83cb1c0601c40db8521039611240c281870efa370c32e90f71b19009e00b8dd5004e37ec0028d4f0016000c0268e0101b601dc20d843b1c0601c40db8521039606140c38fe9014e370c63c801d26da05fc35884c301e102f674287de80ef023400180c680e3009c6fd800b0dfe1ad49b68c790c1a1bf4065800b032e380a026c0171baa0e8c0384017800602dc67e801708620ffc07d4017811a000c70080171bfa10e4063401780ee059403b804d0016009c6fd801718f24db435886d70265013600280bd1a9d005e0138dfb011a000c1d483b71bfa381419b841f002e051c0aa8382802f02dc67e804d075237f420f80271bf60cdc03283b7000a353c1f38b771b86020407c8017037606e47018fa11b1901de0138dfb0016032c358936d00ee31e2065c493004e37ec3af86d7193237f424f814d1c0501de24980b719fa009c6fd80051a9e002c02683a9076e37f47028065066e326420f814707ce2ddc6e1808101f201dc00b8d8d037603162508e02816f009c6fd80c5092602dc0658dfd076a380400780d107de326420f81851e0e1e042558e7881970ea405bc0c5011e009c6fd800b18f2032c05b849f1c06053436d86b71dfd02de63c8493004e37ec0028d4f001637f43db86b10ebe1b5c7db80b70a16498447540c5800a009c6a780df1b86062c00783b518f237ec024800b018a0f9c08640df804e37ec0028d4f0016418c6c680f70216380c06f83a31bfa142c06640dfa0c636340858e03000a353c07b80271bf6002c0018e0101be37f421c8ed681bf107c066d107092a1b7c3b48fb6804f00146a7800b004e33f40b1839d1bfa0eac700800f01a206340c58dd51b860ebc63c87b70d62418c6c6865d0216380a013c33f000a353c005800301de100402b80a7030a0ebc63c803d0756380406b80730d661b4c013837d08fa048405ec0f701f236348318dc2804f0eb402b80030802029c852820b004e03346e284eb017903361d683ab1c020ebc1ce8dfd18f2035c00d87d7083e381402b80030802029c21d843d248e381c4de919d0c3a173430340bd800610048528057014e0cfc1ef832117c2492a021d38300e5003e0028d4f001e03dc6c6801381ea053a007ce0101a200146a78043001602f463c800f1bfe41ec844400f817a31e40098e0101a200146a78043011e002c0b1839d1bfa1edc06286b10dae03346ea811f001e380c8838164801f001400580d1011e058c1ce8dfd0f6e1aec3c3841f067e0234295800f0b0a037a08fc3e702c60e746fe833f011a000c0d283ad1c061a5c70291d30bb23b9c85e89bd081d033670080130a46033205ec3af002738046fd88710d821b54783800b10d231e40028d4f0086004c23f80bd023e183443886c10eb63c1c35e83ef00fe01940e483371932161c1ac869b0cc607f42d782d11e1d02f60028d4f01ee03e46c68dc320ca418c2148dfc802721c436086d501a2010c05e80130241037e26180df1b85072620f83ef0029069600581978cba05960a98d8c829b00146a7800b092612949ca8d8c81df0e746fe80570802000c80190a5067e124c0028d4f00160ebc1d583ad096231e47008e0506fa00f406b841f041601cc01386b101ea1d7c0a680ef1b1a12849234163892602340058003073a0ebc1d583ad1bfa31e47008e051f7e107c358875f070a05564de843d018d05466978752829b002c47b86db0267000c88383971c05037e0028d4f031603e435886b30dce1afc06f8178821b00146a78dc3031631e400580031bf621a4700843101f714cc22f40df800a353c0c580030376380c21d8e831cfe03ea03ec0031df101c608180711bfa00146a7800b01a601f435886b70e02037c0c2818d19fa4acc26c8e030cba3f8c6c640df8862000c22f800b0a3a14a40e581b71c0501f60028dbb1a9d01c60028d4f00160ed463c803d01a63d541da8c7901a600146a78dc30366061c00581c880ab4db47a28670808b4b9463d83a718fd003e21d92cb1b8a0f9c67e80d10891001600284b900fa001428e800b030a011467e8053033a066c6ea8dc3010206cc02a8dfb01be380406d81cb0dfe1ad49b68c790752003c6fe83b71b1a019419b841f01fa01c206fc0551bf6011467e819d1baa066c6e181b3000a061428e800b076a31e402080d321fd01560228cfd033a37540cd8dc3036606940298185000a037c1cd858b0a3a)))) (q (q (ReplayFast.packedGroup 6 0x7ec29e8539155644d4551406b8fce0c141e98301009a015c0088a65028a12e452f8cc7026a118c41c886d0f121e4c27d87950dca1bec24c837f00d60044207804d05fe29fc03b8dcd00e201cc52c868701223e9c055800c80ef004417f837502a6006c6954073809a37340388a59012222c40ca407194ca118c22b8451077229d41a682b480d70044182830100ae0bfc0378169037e0d946e6870b001a024452c805b89de41c202bc05706020c1400889d880af277c183801113a5013617f81cd04ce3d8c17f80c10186488c4c49015086e10d4024c6930ada191c46840438092016c2f8804d14ce19540218a5d00ae1e348e78e9b13ae230c4c1405794a6012402d8a4b05a60134533804314ba01940ba805713ad01963d0874b0aa9009e308866d004d016e14f893d14a601345338049008629748e78a4b00b6275c0ba80650e961e840b591b91412295c18c909480cb00b43f990f480b7473c016893d14a6013402486551d361fdc2fc82072016282480d856904da38648f191df0cd5015e20a91ce80ab33b4103404d8092473c272848b1412015449e804d040e294c80d826d00ae275c52991cf09ca015449e804d005a012410381fb14ae19540218a5d141245cc048828d1a061c7c38e85650a12143466087470f9218dc5258a6314ee0b4c23190b680af473c02b84eb009a012410380430caa3a6c0eb831b205a0c6c0eb84eb22161b0c0a4405789d6412c0244055809217c432a91cf09ca3a24024804d040e19542f891cf1412295c0218e9b13ae45cc0488902809b473c024804d0bee195474d8216809b01243fb8a5314960b4c3308a53127a13a402486550086297444e8d99141209b434b8a6d0a1a27a46178a77090e14f453188bb08c60eec7554049803229ca022c3710719010e25c912c8057014c080819b026100a634c897c804f14fc2f886e312ba425c2b8401b94e2090a00bd14d0b9642cc8a6400f859e0efa005cd091f1d001600792bf13e9000e0078c79000a005c6ff800b00060e8c1d3839d1c0238146fd80d726da0fa401186bb0f0e060c8f98e06801f0ea4002c00f076a31e40028d4f007a00a400b8dff1bfa002c9c2400f800a353c015801b1baa06140078cfd0332370c07c81a10346021c7008029004e37f400b8dff00162f8495b87610dd2010c05780d701ba05e463c8df90d5203cc7ed82552156054c7039061096e38142fb8e928087005c6ff80291bfa4adc3b486bb0056006c6ea8185001e33f40d081a30332380401380051a9e002c001925918f21aa40a9804307ce0fa40548dfb058a0ec407540438036375401380171bfe00a46fe92b7005606140078cfd0ec21db40cc8dc324fa0312015c0291bfa006c6ea80171bfe00146a7800b008a38040158e7918f200f406b80428057011470080291bfa005c6ff8be10a3a00ac0248cfd01a20fac9ba40499fd204e42058ed88057011470080171bfe37f4212802b18f1011600d80ba8057006c6ea80171bfe00146a7800b007a035c02a80731bf61aec3c3844907ce0fac6158cfc8053124c0a98027802e37fc6fe833b084a006c6ea80031b1a00a401384951c063df40c2802b010e0ed41db8e011c0a03ac4258ef31c0d00ae67e83b5001d009e0138d8d002e37fc6fe92b7000a353c07b80171bfe0cec212800b00062f843b087650eda1b6c1e2910714fa17347018dc30112364c45684d70d1e07da014cd8d1bfa005c6ff80051a9e002c63c803d005200ac95b4029809231e40138d8d1bfa124c24a8e030036375429580051a9e00f400b8dff1bfa0cec212800b0052380406b80730d621aec3af87550f0e4bdc64e83c5008a112a014cdfd0036375400b8dff001639ec01484c3080e327467e805b0edd01260028d4f18f200f40138d8d01ee005c6ff8dfd084a006c6ea800b1bf603340248e03092614ac0268e011cf6130c64e8fbd0edd013600b8dff084a002c9b680d70d621aec7f687550f0e326c432804510d500a600d8dd50a56000c21a845e804f00146a78d8d01ee005c6ff8dfd084a006c6ea800b00060f9c0138e01005237ec0668e03086a14b422f404980923edc015c7650ed21b6c35d8eed24c100a66c6802707563802013c3e7002e37fc00d8dd507d60fa467e8dfb00ae30ac5bb81a31b8606e400b8dff1bfa1094032801b1baa0ebc084401b804e01347008521002e37fc00580291bfa006c6fd8055075231e2014c029003637ea014c0171bfe0cec013804d1c02148406d842707d211243c0806b1e0e3cda00dc04d005233f40138e010a42036c0db800b00060ebc00d86ff0f0200ac0e5404d804e06dc00b8dff000a353c00583ab1bf6012402683b5074631e46fe80d300e61ad43cf404d809a040a035c493004e12540b2404d816200146a783ab1bf6012400b8dff004e109c00580730d620e8c6fe8fed0cba36341d9804d1c0a37e401180b31379013600182af056637dc703808b1f6500ae0c2806b2005009e0138e02805300146a7818d001d009e0138dfd002e37fc0028d4f009a00a4015849309424adc05e8d8c805300146a7804d1bf6012400b8dff004e37f419d84250016147429484bf1c02036c1f48055089231e43c083b71e0e1d6c702858700520d62026c0171bfe009c6fe833b084a00146a7800b00060eac1d783ad1c0231e470280db007a) (ReplayFast.packedGroup 6 0x3be018870d003a00c410f8569120102de286880909ca147413f831905e603bc07d80f101ee3f8c26d80f3086219dc1ec843d08720f548ba817d0276442c44f8011006200741958b77065a3dc413e822f266612e415181fb016a093c08180b9011225ac05b800c8207331c03b8191016e040c6238c39188230fc64089b31889040e58d815f1352223c4e09215139102de05b8c431ada0fec6b240b5877201f42ef8005016903ce272850d01de03ec07884db101203dc18c80f3249618f444f887f1e06178c163910b01ca3d2207dc50d101203e66c3866a81ef13941068d9881e7139428680ef01e2136c1ef803302f903c623d817c81df0c6428684e525b6137c4aa864108f2398c21e8c3707bd03ae7828a7e818b0c0454e407b80f62842036c0eb019a12e425884bd019600440368699164e259c59b80c5155a200c50380f301e240840778b4c81e312f403686990972033406584b1164e2ab4166830101e103ce25e84b900da1a6406680cb09622c9c55682cd060207ec078c9572321031634c8657097a12e42738c371b320c644b384b1164e004406580cd058a2ab407b81450cce0c04166811306923d1c170812b08de0d841d78873042200dc12e822103de2b4c17d82a30e7e06640fc406d897a12e406580eb019a12c458b8b2d153a05143338301059a031439b8743077a09ac8bb82fb13ee044c0fd822101e23d1c170806d131d031625c80eb097a2cb40628a9d09ce250c5a284b1162e032c06686570f7603cc6cc90d7167603dc08981151e8e27dc1a6839d01f21c9459f40f99e8e0d841b984e70b8a19b433b87750a9622ca07bc2cd060210ca079c7cf097212f40758b2d018a032c54e82cd019a0c042588b17131e03cc20780f71676255c79440f78cda11b4008865706e214fc48f8f471ff207b492682d881e7263c5a18b450bca2b12062c4bd0972032c54e82cd019a0c042738b450cae031459f8c37131e235c7758b3a818b12c425e84b9162e033454e814502962d1400880cb0cae03142e2866d122a18441658b3b1f360e8c4c781ff1b1218846c540eb819a12e425884bd01d62a7425884bd097203340758b1701960c0416684130e6203cc1de89f681e712f406684b9096203ac58b846701960c0416684130e62199c5a284f51c4e03c44c785fb209617d41c78b3b168614ec1e092031fae17fc30084fb1a7e103a078c0cd060212e425e894322ee3ca40fd8b3b01df17242b940eb8196004432b8699164e03ac5798aad01be3a74180880307821e5c503896d0e6613d418d8e2722ee492c2f89021169903ae34c8b270196195c2798d99131e2ab474e830110061e5c50387330fee3ca45a640dfa3363a7206dc09107a1035e08a89f6819b033425e84b912e1034e17182cd1319034681f8206819b1a5c34a84b9136d03161b880c48053260c34a8985097e00a2062c5bf18b502f63cc809126dd02ee36789c8816326846c0896e815f05d42a8407b85422a8a010c01111460bfc010831900f60d6c8e8407b802202bc53a840f0a72293433282ff004229541698a7f018a405402b84b900f612cc8638a64814f20b441c4021814e0084008893d1b9a29342e2840f016229fa010c011014e228c17f80bb019603347968021039a054c05e8a7e8043004417f8255059200840a984b9026a0562066c2ff0c2a3d8c3658332819700448e840c580224e7205dc011017629fc008939d0022228c0ec85d91e5a054c19680bd897229345328145198e04d469086231a5902ee00881d723a102c652a80a984da02a2057c5c9014d02a6169853d0c021652053c07d00d60c041828011235d01f6035804d0fce01f41808305002229ba03ec9b9234600444be406b809a01ac03e80a70fce2a72053c30700222912044c0b912fd01f6008806b0fce01f41838c6680fb1f9c02691cf149901ae17f807d009a1a5c4c3404d85fe01ac038804d00fb42f44c6404d80d6013403e82ff00e242f44b7407d85fe42f4008807d00e201ac4d0804d01120c642fd84ef106e3664012820d132a06046638135136a05d45c5408980d601c404489c100fa26844c282cd0aba12e4038806b139626140268cc705c61cdc3dd87211082103c4bc8203132a2724144862904ad0226038806b00fa26844e58985059a20dc02685f706f2233c8c780891352331c09a80a70a9e44d44d781fb0245029e4ca8979106e272413d826d1aae189c30d8d551ab2116c6178fe6811300741b385f709de391481383771a8a04042a092db014901f617f807d0632134403587e700e201f417f89cb09720c6441b804d00220b147d38cc7026a031c1ad8455081e04946b0862d1ae501f6038806b05fe01f485e897880fb013417f83e708c21f9c026809100e2004425c807680f721bc52f4077998e4202035c4b3002201c403587e705fe01dc18088a300f61204505407b80ee01c43f3830114ca01ac026805705fe09fc25c8a5f198e04d4436807b08ea296203dc4fb1146422a03bc4b900e21f9c526804d00ae045454a806b151e20e43c9873b00ee2a8c52688bf05fe0d6c54283190fea0a846e64077809a04d403887e7149a015c08a806b034e373413890fb11ca2a22038c011068901ae0088345002201ac02687e700ae103c1e98a4d152a12e454788390f1201c4039c2cf150901c623181230d4e)) (q (ReplayFast.packedGroup 6 0x268209cc539002200a416783511db61a6423289b9023f01244da40df931a00440148149059e272c41b82ff01be25e42fa9347135204444d08351023e103c3928539126a1ed481b81fb08c632840bf89ae823f17d4336820f0712328443f40df85fe2634008802902920b3c4e58f2911ae1cdc398840f0eee1d1c43d866d06563a2c7d6817304ca254c9a58cdd134219f499483bb1132023c9659013009226e2041c4b91351020652c89d90122282a03fc0df010204e406f811f0102020c87a80111136020441488b703f6084c03f88768107020400880df0ce6020c181812e8107037c45b407f810201fc041828d1f0645c208fc0df023d04e605c8946823f234c00887f10e9219ec021808081bf1a54040408587fe4142040c0df097e047c42a81a512be2594042887d027224140c8808100fe020c81486f70e421f3c89e828a827312e406f40858272253432a81a101be02040428319201224b40d987a50346133c4828467095e246209cc1a1034a257c06f90170fa2057443e8319034604e4482415d82ba06420d2c191023e21540db887d010201fc04188d90cf61d343a787210eee1be43919029129a24140d2893304a106de06f8319116a17d448281a303671d3c46c808101060c4a0d1c11f10aa037c040808500fe1be43d29029201a228449686592011047e06f8081010a047c00888a10346257c45a890511b219ec3a787a5201a012449641a3802222840d1894d202e1f4c3a8867b11b1068e08f80df09e2122a08fc87d023e257c06f84f103ae0c6c03f8083002222840d1871d0e620a2c15d81cd05fe20d445e9205059a241425789191d761cfc0fc88d8834702043a3934f11b1057603f80831031047e43e80df00fe020c20a894d0022228445e872303fe1c7c39a91911069037e0ae81b301be047c41a41918022228208fc1b302ba037c4968011114206440d18905036e071408f41b782ba06cc06f892d002222840d189050322020403f84b11232119c27e879d023f389c42a40df8022047c06f913b037612f425b81b683771e9c3a8867b097a230206fc1bb0052021425b888b01be22020ddc085010240343d387510f421e348e5867b1029047e08f84b71211047e40f8021111a02040dd88f3118e19ec3a786f9023e21140c88e26837741cc46341b7810202148068e5111e106ce0ae8941123a12dc48584670102021400884cf02161e9c3a8867b01ed068e08c9034834300440c8415d810201fc00881a30342228446c867b0e9a1d3c39087770df2057442a90290326064448281131e8e069432b84e71d1221f20d2c34d010a01fc0418723129a45b41bb88ec82bb004445088d90cf61d343e787770e4201fc04184eb02ba2534391901710fa257c10e88ed203225920aec31b002219540ae41a18342004489d41a1834a06840db88a5034a06840d981b7010219ec3a786f9023e20420dbc1b30cd201fc1e8807f0106205433d874d0e421c8c2e38826836719a441e807f010619ec3a687210e46171c42441a580220644329837b034a1a6442741a5810206942738fa9100e21748a9811e834b020403f81b30326069437a41b3823a1a6447f41a58f1a1cd4040807f03261bc43a3867b034a09ac16f8639090622a20d2c011004220520d1c011010201fc4a0810b0342211c4558ea5104506863298011063605760c8908e80af2e745ca86251741008602b8301060a438c010405780ae0684183806b02ba1714207415d8b9601aa02bc06b0b96015a062c0490ad9015e03585c903420c1c55680570d32031202bc1a1060e01ac17f81a300ae075c0e69015076e12cc0a9824900f605720d1c1a1060e2ab40d184b9151d068e0d08115060e2a8c29c806b0b5a0bfc54282cf044607ec03d831906ca0b140df836b15560adc3008a890b2a09946a341a180d617242e58089004105560aa810a83370bc42ee40fb802203ea0ccc39514a9065e05c8fae831b0b74097418b91d21a54477416982d2279a0c3c2dd0215060e28a86312531059e50d89d11416059c9438a2e82ff0b5c063417d972e1a220bcc1f90e7d05ae410872482d3268452c8adf21da2ac20b2c02d0ce6058e87a87f10e660b940afc695025d055679180f6814b0c2c0524035824a004400d811902aa01b401a4155824a004400d8119006a05542da85b10d2e12e459e415982be16d40ac8c5482bf057c12281451631057e2d885b3048a05660a286ec82ab12e47d7414fa6a627f201ac03516024d7a092c125138626ec0a6c5b5081d052e00887628293438c4ca86951325051e16688d6827713bc15c41398cae2d22099c0491d9104c60dc9308825f010c53f412b882e1c22090c11d1a0d047e08a9196821b084c4678206821729b4871869514dd0426162838704264b1a083c34d2365040e0ff826d1db90316062802081f74ebc68d40f781f6005c0088a4f1246392c56285cb132201f425b80f681f7392c25e8ac481ef3c4c55b40f3879227c2078c3b304c102de663812f12d5012640480491e06442c02480b708ba3e4a077cabb132a051454240b5807601046894049816e143427280c1016a442c2188453086e012445d40b58cee030405b850d09ca075c16d88bb015610c41ec843d087245d40b782791e5a255400886470c7a17ac83192b506560cb4018822f0a3a03bc1db83af0169) (q (ReplayFast.packedGroup 6 0x17148e14155802219cc87a87f10d2a1ccc0584045817201140248fae815307ec05440b18162010a054c0110151011632a815506f6011433980490fee17c418684c082ab05540228655009219cc260851508e6060c66086830375060e29f84870a7e15049d2866f1036060c3058618837706ec3378655002215bc32887a321d106ee3378655002215943d8851882ab081c1b6820709d217dc02286730fee4c742ba864b0c8a01242608515105d02a64318011015243d2022c049002203341b8804500423d1c87a81130fe21ccc34b8154836f286c34a8a18824f004452f827f120e453454782cd161e049c507854f081e26a401088d7160a1054184815c824f004452f914d151e0b3479685ff00922bec55a827f120e2c3409392650b2a1d3429e87cf081e3994377907f15ad06ce32a856680ff01fc32f41a580fe134a087c07f021d068e03f89a6834301fc368419180fe1eca0a4c0f70d2e0f5a05dc7471d5e05d42a6901e80ab052402a90e3166d02a634b87f10e6602ea02ac01114ce064405c8b2f0d2e2cac054805483230c0c54b40a9815212cc58840a9957a004453381fb1e421cec3fd87390f2243d4022838d1d2a2be202ac65500aa02a4103864d0c8a150c4ad91f5209d052634a90e3157e438c0a481a1059e12cc0368afb0022059c0c841a1a1c6216a0c8cb13031b3c4c0124151841217242f8854118fa0c747208150830f0044035c02100d5059e01080248293438c008869514d104e608c878a8247048c142828717dd048e5e7828317a1047e67f85a9050a37ba088cb8317e60a0c5fe41038d4a0ba47d240e381c638943158e3a81c7187430f8e2080d701ac012830300224df206fd203143d034e48687308177042c491818681631ef40c640ad8d2a3f12054c6f3040d027e5828b3114ea3aa4551408380922cea03ec3bd004901a60c280771e9202440b3402592e201a400880250106027c02480bb00fa25e405884b9198e04d42028077018202b407183e1003e357c6a6827b0502354a03ec0cd009226d404f896f002200a4663807d13821abc683814880fb01244da89a9013e004466380831342147403489c900520d4403e8148813f012404f89cb010626840128069139226d405d84b9135202a406982ab081d034e0eb84f10636338c3e687d10f1a1e9448940a9936a12e44d48069010626844e4834d07ea13ec8ec8888813f033404f81131382075c2788083134201a44e489a906a202a4047930702e601244da92711d6246e2054c09f010600448a5846b138226844d483510226075c0c2851d00d202a423791eb25ce04dc6798c3100720742054c9a100d226d405d90b524e1027e03489c91382075c278831b0106268493981ab011e05cc25c89a9009226d405d8351209a46e2041c0250a3a01a44e480110052020c04f897901a602a44e040d3910a020a04fc2c51de9020e0a48083013e25e425c896f00d227240088029135201244da817520624d3a04fc08309de00442fd8557026a01244b789b502ea3a240c08b8a80fb11948f8807d1b79020e0088110804b034c04f8113010600940519272804b00440698319010617ec04f8025198d020e04f80d303f6004401480830f7e1cec0a48f2105fe405406f409f8292034c008802903f61fd439b87bb01060b3c25c835f135225bc2598123135d020e04f89c100d227240fd89a12256020a069c011013e25e44e080691392034c01440df8972331a069c51d01530524187810300fb16b403e409f813e02a439887470292195400880d3063217e40129245198d034e0088029059e01a44e4926512f102a603489c9139607ec28e80110052084c4bc81491e4201f44c685c10152103a04fc1fb002200a404f873501a5027e1098149002200a44bc874b00d22724167926480d3004401480691382052404f811f03f6068c66387f50e623abc9c389b901be04e40c881a1052a26d20d1c11f03f600440148149059e01a44e089cb106e068c39a80d305ba044c10c82091a8a4e7c026856b1f55068e03489c10be2272c08f809f12de05242a087a10d3226e406f8049095e0c744da89af077609a20d0c09f12de05240ba811f00d227042f88541139620dc34c89b9063a153c1dd9243135d047e03489c1109a4e1c4dc8069138209441a6809f12de00440148149059e26a4663811f02ea49c43c680648323027c03489c1002202c40aec8c500ed04e606f809f00d227042f886550022425434480b1118a13b403b40df813e25bc0a48069138217c432a801100520c6435788b5201226a405789b4813f01a44e089cb082a4e7a034c149131a01a44b789cb013e21ec27d86991372012428789b5099626ba04fc98d081e154c0088029059a01a44e5809f05fe037c2ae83150223033466340df93960c642fa82c506ca06fc06f831900d225bc0088029198e0daa04fc98d081e19942a98125002200a4166806912de272c41b88d7126a25e40fd83190bea2b3c08889af096205fc4d4809f02722682088c01100520b3406f89a925b2118c4b140df804a4e7a034c0110292154c4e58837131a044403489a101be103c0928665027203344d440df81be20dc2a3887b0cda25440638443087620fa088c0df106e17d4088887b266e245a088c5f5268e26a44c681490aa6272c0088837081e049433281390222) (ReplayFast.packedGroup 6 0x19b420780670092293403491890cb6009401080710fc61cfc75d4071802219a40148a4d05a62952007c06700fa012400886690cda19bc2079189001e2d540978aad164e14f481b8070801f019c3348011001e01cc05080ad09fe282a056c0670cd219bc02491890cda103c05688cf142102b629e865b059a1f843e78ce30776256a050c669119e28fa039c66900e6003c0678a3e80e719a40338049001e19bc8c4866d081e004432d8073019e282a039c6010a7a012403982cd0fc21f3c8d58ce304ca48d41c380df00a901ce0248a9900e62a22007c067009219a433791890cda103c008865b001e293453480eb127a14f40508a59078238a452a40a18a7a012400887f713b206648658a54801f019c02486690cde4624336840f0cb602849418a990c0201cc54486690cda103c29e87f713be003c54240738c0214f440687cd00e61f52050c2cd00ce0124334866f231219b4207865b01422c9429e87e10f9e179455d40a18cd202c403ec06700920044334866d0cde02b40688029081e2bec52f8af7151e2c3c03e8b0d0a7a180490180a115ad01f603380ad0c7a17c474d80ad0cd200a40088a5f151e019c0248afb0cde46244f68ab501761cc403e40d1815a033e32285c9267902b60338049002219a4336866f0cb600a4207918914be2bdc5478b050a720b343f1873f14be0b3401280211d75019e014866918de19a4056866f162e005c0588066815b19a48a680ad00ce19a4058d209004902b6337866907c501c63c480708153462457b8a95206e1e248c1802480e316e401240698a7214f45a540678cd2032a002c005227200a401280050c220cac1938707065a21ec72184c9005202a40e980cb002200840df806900ce05a49d28ada80d300440df806906922ab45a28a0715a60f441b5863480d3004401081bf00e24e940a98a8b12b201a453d407180421a6403840a98c221c1c43d8471018d00161958004814b2a545938a29028e2c72038c0f713ee00cc9438b2c80d3319c4018ee080cf2a24571880313cd00ce06b810a800b00142e5801100660146010804380520092019c029008600cc028840f00ce01b42604067805200940df804903ae01540a98049005200440c0806713fa27644f18a0713e20b3c83988d713da22d44e8406780ce299452681990a3d019e08a9287150a2b2455d83bd0a72034a028c043037e00a400882d700a201240eb81d9095e031c0b48857139a046c741808700d10146002804305ae27e42498029076e0eb41d384b100a205fc043808d0ffd0146014801103a6038409a8cc700ee310c6b28d631ad200ec3bd40438b960012019c5c9000b42f4002854127524cf489a803301ce05fc0a88eeb00921302019c0050be2463c117832d04c1001601490bd081e00440198319058a17d410d890101ce05fc06385d904ea08bc021806b0009010e97281c8806700a485e840f0b9a00440198043065a388c033807104c249e40288d11043e1c5c06781dd1c2e205c38a407183f6388c11a81e71cce32543bc8e1701aa205c38a8a0b147229040f2893480cf388c131825b1be649e47338d111bda385a021c32d008501168928054808700a485e8a3b0066010c131825b24f2399c67f811f19f23412021d0bd006a0494008802914762b9400d8023006606fc0fd82e50e621ce439e86f900862b24167804522fe053a022c02903a62a8c0bf8ebb1639010e85e8011003600a401a81fb05ca1cc439e87370f76049451d840f0b5e1494569831f059e12c45568ebb164d00ce85e81868053010c0868028805f0d3461940298066010c01487f7008a00bc01680a90022019c038402f808600bc29f8543038e00cc01485f70fee011484a84ef064a0c9c19189890a6a4004740870b200e158c480402f805200bc0214071805a004447e40678bee034427985ab06ee0292019c0430a8200a4017c5f7236900a601480430caa01140088207005e17c42a0831d068e22640f68277207500be021802d040e07ec0388154805300a40588043025a081c0568045063613c481681bb20a21a3c3354029808602b40088067005e00cc1e383cf00521272033c043025a081c0fd80ad0cde191c022801100ce13b40cf903b02c615ac248811300e205920b1c18102a600b40e3820703f619cc0268163022649ec7fb419f808604b484b820680cf010c0968207015a0114033804d038a054480d40678162010c0968207015a093412483330d1e019a014c011026a02c4021812d040e07ec056866f0cb617c42b4802d009a054c33c87f10e6600a40e5819e805300a443c82e48397091c12582ea8163010c0968207015a196c00881cb0be215a4016804d0cf21fc4399820703f602c20e5c043025a081c10c8209015a19bc0a981d70c8a011400891b309720d8c09a81c7030249ec01b41c5840e07ec3398011207600b443c8162825b010c05686450fee04b41b685f70aea0ff42998852825b02b40219095023604b2058c6950ce602c2096c4ef0d1e04b2056c043015a01140e28151040d07160218645015a17c48da40ad8022218c00880450cde19b4016865b0cf21fbc33986970d2a473c4b693a3015a2c544878b2a832f03940e240438086065a0e4c43f21a9071618d81bb92ea4c1a021c045017219cc00884b900aa1a54021880b137e2b1c4a58b028307))))) (q (q (q (ReplayFast.packedGroup 6 0x282c054873f0e661f2c96c923713a20eec0d881ad1f72268a054c6530052196450582cd05ea0bdc09e8667222228a2042c04d02462dfc5bc828116f9007e21b80730026013432a863f0d02194c33e86190b9a00a4729822f054a17b400f8a3b010a048c5bf80a916f102ee05980b7874602c403980130d2216b431e863f0b42008c02686550d02194c33e885f1ca6039415285e9005a103c51d8123022215ec5c440b180e616b4009804d04b901ce009804d07460eac1d98073182e2dcc6008c1b1fe61ac43af80b709263edc215842d0162309a05bc3b316e6004c1d58073009a30047f986b10ebe194c32b80b70a52130205bc3a30766306c1d58c17066e19fc34086530cae19f4613842b070212545d88ef10a0a00a44928d87098102ce31e8692815b090403440a996ae1c645be4093809a2fec5fe8bd105fa2f7a039c07316d2012c5af40138756004a043c8511129004e0438013074616b431f863d0ca6024c5b582330b4e02a45b040938126304c2d6863f0c7a194c11985a717c602a6014857f081d024e2d682ff0caa194c32b8659015a08cc01a801b0052103c053810304fe024a053cb9b0afe2e42049c04d0ca6103c0498bfd0afe2f7a049c6550ca603547fa86b90e5a0b0c15e85af055e1f6456440138746021c026867f0d0219f405380a91802305c60d8041066e024c28280b3176208cc00986b31fe5004e0268c0101aa306c5f58c85185202dc5fb80130d3d02de3298f1100522f240b080248127013460080d50caa195c32c8233020604d45f586a504fe06147f980f50d661a7c35f8bf701260a5c5c340b3983602cc1198bea8167055c0268c0101aa4964358865d184e160c058c691185102b631f863d23ad02a61268086814f021c1268b72810f028404383ab1809021e043804d01422fe45b38c11014e303c11b8003074a01345fc80d51822321460340a781aa22447b64087809a03c405380870159029e0f382370746013405380a913e602845fc8b67181e2e045f88283055e18a46a140ad809a1a0463840a9809a1a0433e82270551029e1178579014201345fc8b67180e30240208c4a811702846054073808200fc5ea406981422d9a026c2c5038e02840268073066201a2039c073009901f634a802480e701f4329865727250136050804d00e6094c12a8b6680e7194c021806f009a028403e825301150136194804c80d7194c021404d8ca619640358c0f00e601f405480ad011603a411d8003009a103c05380c6809b01f4329865900d6303c05480ad0caa054c02640ad8caa194c09240a980e6194c32c806b00fa02a40458042815318fc31e823b242e366a045cbc10cfe1a0433e8b6701160584778817c80e7194c32c806b0c7e18f40768331018e01cc2bc8391180e169c8bd8231047610dc21e8bd316ce302c08b8c0880e703b419886530cb201ac6078073005a031c20780a7000608ec5b3807d0cfe195434086530cae19f432c801b006a31dc0be832f1fbe3bc409a8b81176e2ea40c281b901fa319435886e702ee332409840a78afe15f46038441182101ce33e86530cb201ac1988c0f01da01f433f86550c7a1a0432b80c70c26029c0398035181a302c0be832f1fbe3bc409a8b81176e2ea40c280fd028605bc6044073818218fc33e80b300e5029e31f867d271501f603e80a18cb2008432a865301120092046c7690341022e0458ba880fb01f4164808d047208f460780231ef1023603e863f030501a633f86550d02194c32b867d0cb204d4034407d80fa195412a82530492124c32c808d01122f4c5b3803f013f0ecc1d683a7013d023603e824904a60b1432a86530cb200940108bd30966484c32984b3011a07fc4c7409f980e302c3bd8c04811b194c25980ca80fb0aec33f86550ca6195c33e86590052103c03e808d00360b1401a8a3b01420b9439b87bb0e420a3c047809f0b5e14941a6812b063d027e014809e8143196432a8653011a006c01482c5147607fc04fc6530caa2d3425983e4811b01f41948c0e81172d9c0ad8bc080fb194c32c806a80f718fc329867d0116023406180230bda2fdc61086191852173c86f896080e73be42f34069816e05f2033c1a7070e12b4207406582163eb407b404d82b22ea2007c06900ca013403e866d0cde19a4008840f001e006c0088a5914ca225c53a400f819e19a4026801100ce0194007841501020572032c04d001e01f403380490cd219bc03491890cd219b4207801100ca29d429c866f14ca293431e865b002217cc74d89d914aa009416980a680cb0124008866914d219bc5328a4d082a276452a819905a601943c68839004901a6008866902be0136014800f009a408c0338049001e01341098150809b0134334807d00d20092038c7950e7a0b34486814505f6160424c406980220084839920915090136334866f00ce0124336840f163a14e4054400f80fa019c024866d0cde19a4014840f2312003c034807100e616b40268b270b5e2c72039c07d00ce01243348029001e01c4336840f00d219bc8c4865b002200940108119014213fc03985b90f1e1e2404f87bb206e01ec82c40a1823201a405085b90f1240dc9418aa30b3e2a22050cb25163a167c56d404d8052009402685b920e61e2481b8a8480e72a545928b1d240e28a2038c66900520044007866f14ca) (ReplayFast.packedGroup 6 0x1cf417c8f3f17762e345e1914b026a040c0f88892805701349c68be7177a00ac03a86b90d761cb43c388e70ffa2fb43488be88057195432b8659007200f4020803b007e2e445f18b7b179a04dc09a802b02063924465401f8656004c0008019001201349c680a11816000c15882c10e561ad400ac1c3127e3012000c01f16b2014c0008b69003200245b082b100c6004c5b780dd0cae19648a58135030a00545b8803116ea108c01683e707d20fbc5b68b572596219c8f5819d09862d6c07a80ff265e3972018c01316de00245b0806300320ac40008b6900a6007c5ac86570cb204d400a869116e100b6029801900122d84158801316de03742258be50f0900560c2842103462d740ce8b5707de011c00a401f80a600a49a8400180262dbc00c80010c560eb45b94001803200c402e801f16ae00b40048b610562004c5b780dd0caa195c15f872f0f0e01a4102800107ce0fac4658f5b16d90006340804d0cfa007c0098b6f003203740188b5700ba00b40048b6105620afc39486bf0e5e1e1c03482a9257a025c470841d00022dd45b68579226101a632986590caa195c7bb8a4107ce1a5c227402d8caa09fc141871716c5007e018801f005a004c5b7887516da1074018801900122d8415880dd0caa195c31592bd057e0f9c39588931e0e0cf45b5857f25ed014e00980190c5a2dba016c8750062017432a867d0cb209fc0d7851300262dbc00c86570cb202848428b6716b209345b9862b005a4d42018c009009a487a00fcb73049a01a200cc04d00262ffc5b2938d00d6006435986bf009a19640108bf9003e2e540b0832b177d007e02686550cae19648a58135030a007c5bf803b10e202545fd83e708d5007e32b8659026a01348f5819d01fe2efc0ad8ba68033013432a86570cb2070c5fd8f9918ca01d479d8bd116fe00f40108b9517f2040c8a58135014611aa004c0090026013400f8bff00a60bfc05880190502394c5fa4019809a004c004801f0062308c02982330d0219f400c80ac80a7004c00f8031009a01cc13140318482022a00fc01f001201cc03c80a91ca609fc1208085016a00c432a86530cae19640928035171e3b340298137177603fc0ad8ba2806300a432986550cb2006c0ff8b4d0c5608bc018804d0caa194c32b8659006a47ac5ca40b5809a30045ed828117ed02a603c824100e60134009801f271a0024340867d1ca60a940568c0117b602a45fb40ad8caa194c0148a3a80f301cc0268013003e4e340048e5300f202845fc8bd317e202a67cc82af0d721cb49c04079809a01cc0048e5300f202e414080a117e101e60508bd280e7079c004822e803f002402680ad003e079c1198b22803f00240568b730052194c32a804d16ca004c5b7862b169a1964340867d16be408400cce530549002600f8009015a2dca004c5c5009a004c9c6801904fe02a400f85790d0219f461180791852167460d83b9001208cc05d40098af2196460780211e761ac4359875f0d7e4bdc3ed8c21066a002443a8073170d01e632c82b30c4a0afc061872b17b61ad41198f3b0042303a00cc22d0152007c009867f0caa1a0432986570cfa196406080790b2216746118c290566108c31280c317b608cc8c38779044a303c05a8c17170e1064282847725ae0fbc00a80190179030e01f86530cb2189409782b30caa4b5c7f981ff0d762d343c386970d8d01e6026801301824e3411680a9003e15e432a86590b8a308c60d917b0772107c2ff834d230e3fec5ed803f1fe61ac4359875f0e0a4bdc610887500f22fdc0a0871919ca0802060c0a9003e004c32a86530cb22dcc5b7858d048208dc5ba8b6716be189423b8019204102ee1568bdb10ea00fc7f98c211ece3d42054c01f009a1714600401f8152013400f8233017302845fc40a98152013400f8b6500262ffc2bc8bd119e21ae43e280b88153013400f80130c4e2ffa03cc5e3223d01ce02686550cae19641168263230e224c13f83e7012d007e2d685790026013432a86570cb201cc9c680a90c3e18ac612859d18320ee4116801f04c6302c8c3802104fe01e435886b30ebe1afc97b8c1f067e21d444990f31709007e17f80130b5a30641dc804d271a1954340867d046602c401f8f991ffa1acc60f86bf087a0cfc43a8b85055a23747bd83e7030a296c00f91a4815301cc2bc8013015202ec15980c1046602e4026938d0af21f043e3875f0d7601d47cc800901622f743ed859d17ad030605d82b30af201cc00980a91816030460887c10f8e16743af86bb180e339c00487da817715e40398013017503062bc80b8817701349c680bb017316ec05c85b681771f0c39582c081632f641198c0a815319543298659004211dc03c8019104a1ae2039c5790052004c5b7862b009a195434086530cfa19642dd8b4d0f821d7c0508b6704662d7c0549021073a0ab45b5887525ee2db2011c5af0299007e17685cd0b5a195431e86530cae196438c82870ff228ec7e88b92802701cc2d68013009a1a0433e83a3016202ec00f802312360a9205bc559177502a65af855916d1008e1d180b10176007c03985ad0046245488f402380e6008c05d80b71dee16b41d180b1003e245421b85ff0442004c026826305fe02a407280c6815318f432b80290cfe195431f86430d02194c32c8641010a28fc5128a111472)) (q (ReplayFast.packedGroup 6 0x2a22058c02914b102b60148ada815300a457940a780522b8a051c02913cd028601489f6813f00a4503409d8052274204cc02914a9025e0148a4c812b00a452f409380522892046c0291481022e0148a36811300a45a2408780522a72042c0291561020e0148ad280ff00a4542407d80522ad203dc029142101e60148aac80eb00a44f14073805228a2037c029141501b601489d880d700a44f84069805227b2031c3bd022a063a012c02512d9012600083de804b00a4008893d00c62814024805500d200940058f1b15a101a6014802515a200a4008893d00c6281408a800b0092015403581751e4601a4398873909da1d1c37c848b203e04fc0c9406b8052018c5028011127a25b40248025002a015456881151a0d01a6014804900aa004449e8063140a0484586406392da015c03187f700d20bfc4a880c480d3018c3fb8057009215b401484b9161a012403187f703ae015c2788011127a2b4416784a30132414480e818d1649018e02b8049006217f47c684a2806b13c40248035037602742fe406188da015202fcf4700a9017618d84f7007100fe01f805480b3136c02a405784ce014c024821480a7099c07c404f809e484459d805300ba27f2027c05d13fa015c9088b3b009e016458e404f8cde143c027405d804a004453a8115002a2d3456486990106341c02a4059802229d45518059160a48244e04059a42212e459d405780b2484a029caa3002229d4166805703ae0c6c278851d129e2b24041805309622c744e08667028a05e417c40598a3a020a02bc2ff2029014e10a866b001e445c0ea404f83ae13c43359117032e3e4a026c11d125d012e0148b0e803f17ec277801e808f012402a400180022262020c00101f500fe000837a807b00040fb403b80020b2a01cc0011f0900d600092448063000474d402d80023982015c00114d5007e0008e888037199c4074019800230da00ac08902cd004e0008688801700440104009805201b2003c4e900a9000e0d9800c800300041db80070002000c12580088007000c00083a922f6028433f86550d02194c32b867d181e00d4027817c801300041d483af0006002c0048c288017000c00083a922f60ebc1da804d0caa194c32b8035047e013c0438057171e3dcc5cc40098002306c60b8bdb047e0bf45f540078012000c00086550ca6004c003917b076a0ebc050800b0a3a12cc2958015024a00ac00f861f0032006c5e1401f809a19543298ba717fa05642bd840e80330284015800100322ea45d68baf047e18245d240198ca61954092803502b20064207857b18250056001804d18522ec46008c2318362f2403081b505661b1c06e841f0f0e0682005c0070026000c8bd8001076a0ebc32986570982124c03d801501ce002a00ac0a1000645ec02680010cfe195434086530cae196400a80350056007c60a8b9917f62eac5e18c130c4a107c09a82b300c206d403f87628057000c000804d180630945d98c111796307406e841f036a08fc9898bec803f0284000804d003e2fe411f824b0125007e3298655024a00d405082b30c3e006c06c8019175a15ec0d281c11679006e0008bc7178a2f0420f83370af6092c05b8ca48033018430f82b3000219fc34086570cb203640da81a518322e6c211807f029604d200ac003009a30a45d88c011846306c60b8bc90566108c03080dd193206d4046401387520002004c0b300070004001824b00020edc02683b50012195432980030c7e0ebc31e83a9096a00d4600802926a218b46114009800e000c00986590002195c9738101009e08fc02683b507520ebc0048c1718022f6c6118beb17622ee460d804b01ba0ac40ef8337083e3142004c0010752001c0098657009e194c00484c10d224442004c63f0052000c31e8001076a0ebc1d484b5000e004c32c86550ca6006c63b8657026a009417f8015001204e437040158d2234ca009c001000608fc014867f0c7e18f434086530cfa14141da83a9075e12d4053840e801300041d78001037e0bfc03786550c7e18f432983b5075212d401a81710249000e0508001009a194c32b8bf90006001c60783b507520ebc6058c07180a037431584c1092632643b38f070e5a1e043d783e707de2e0493c827f0585001e1db80008007000400183b7181d000e0268bf9000e302c28e80010caa194c31583a9075e301c6028609000608d45e9855900522d32003c3b50003001c00980010032194c00a80090c5a2f1c0b0807c801300540048007009a004c000938d0032007c126802b0c52308a015c67f0caa1a0432b867d0cb218ac3128bc90a0a30a409a9085020648fc93580ff052e026c5d88bf702b601646c98c26803f0054003801300020064316867f0d02195c32c8bc7173a2f6409a803f030a166c97d8bae802b0cac004c007009a004c000938d0032002413080a11816000c31282b118220054358802d003e1084015402d802a1ac400980090032000400380a11816189460880030562017c5e0810f003d00560098009000201340508015181500ae050805f0cfe1a0433e8e7103222edc0de8fdf175205f4831803d0926027a00fc6911819001e00f8007009a3b52003c01f0ca61964097804d002600049c680190012195432b82ff00560ac4160880b0e560b3435a870f1f3201d4003803d00824dec11586650e62) (q (ReplayFast.packedGroup 6 0x42b405c402d897e00b4021402b802200ac013402d8022009c18c8021023e011c016801d0e621ce43a3879106de021403e846524e212141a680fa804f015c02c400d897e0044006805700b212fc00680350022010c010802700620044010811f0a1e42b40564031897e00440218021001a009c02b805d004a13ec08f80470a1e0f0400e87311d5e00c426680f900d5017616680110042047c45a8019020609ac39887390e7a1e442878ebb018200be2328485024d009e02b92f1023e011c683807e801b13ec25f80430022003404b850f00b9003600684bf0022010c010807300ee004425f803509f6010c010811f008e143c01780270a1e011c00884bf0086008408f826b0e621e5427d8092804f011c0088021023e009c0518d710159009e02380110042047c13587311d5e38c40358071263e03a40138024812702e407584671d4101de27d811f25e202fc0234073801a00d400884bf0086008420a802500ee047c28780730fba02e203bc021023e42b401284fb016600c608f8047263e3e4400e400d897e00d400684fb0022010c010811f009e011c2878093015613c40eb80310d2201dc2fe80f7003a1cc439d8eaf014a119c8568e4f0c7601fc1dd80e90fb2099466e40a58e621d1c18d804f017a02ec03980a501720c440ff80e902e60f3410781ad0c5a188c0728df48157011c055806b017603b407c8ea48157011c010811f08ce42b405592f08127143c25f84fb0086004404b805d816a051402384670cce008404c884301ba1d1201ac093063601740d480570636075c01a80768127011c25f84fb0022010c010811f0126025c97880bf8a1e02ec23380ab9ad601fa049c047097e13ec02180110a1e024c03680b50cce051435581750131024e010811f0156024c05f80b8815702fc0354093823e35ac25c80d4805f02740db8d7100e50036017800d039a12fc02180110042047c00f80470a1e1a440a981c7131202ac07b809305bd02ae010812f016a262c04b402f805e07641b2800d039a12fc02180110042011c287809501ee00ac049c7310e7a1d1c0408ebb01720dbc0354081a5e20dbc03f402f897e004401780d31efd00be25f80110086008400681cd023e01dc1b281bf0a4e14b400c8691091600ac39b87310e721eec39e86f9012600bc0ca80cf0101024e0c580818a223c0a017c08f009e00940088043004200bc0408d6907d60fbc6b392df1ac502060218011004204d403c82cd1d7612c405e402f8ba6038c09a8d3d138e00ba03bc5111f2500ae08f801d9e4609ac03f400d801a0b2416287111f2500360158683105600347b189890a220cb429a400d80560b24162800d0156418407e801d0265003625f80e90592010c0068123058a04b404e400d801a12e4007400d830a12fc07482c50022010c010811f0126020404b800d00ee21641e384af045e40f405a8153028a335466c8cd104a615fc66f4093897212fc07482c9058a010c0088123012604b40738076824703f41a1813281cf0b1425f8043030a039c0498139026100ae25f80e905920b1402180110062049409580ab025a04dc091802b09da01dc0738139812248240594123825600c416282c90156048c276802a826f0b1401882c9015612fc0088131024612bc05a4131802212fc16282c9015604dc0218021023e09ac75f8130826f02cc05d8091095e01da098c2c5059202ac25f8131017212fc00884af00ee0244042413186de011a096c011008e0b24010811f019e01b404f92f104d61cdc39887cf00e201ac0bf80750bca0092038c665002201b4010846700e104ae277802a824b12fc00882c500de010c0108031023e01ec13587310e7a0b3404984af1d7601ca049c4bf002201bc0218021013a011c0498121036d048e16284bf002200c40408076823f12fc08f84b90022165a08fc0530966044c0eb84f1063606ac25f80431fca015c939812324f214a40cd811f03e612e427d80470c5a02f403c89110095048e08980311f1a49ca08fc26707e103763cd8496816305cc08a40958162025c037806d01220264021800b008e01b40ba83110e961d3c3a086f91086064c05a84af0b2d016604a804701950126336869300b2185c0244095823e02c404c806d02ea032c06e868309da02540078465024624f409280e9012e199404c82d306221d2c3ea8539024f4abc02741258e2233bc0008f30824702648dc87a70ea20c4404b40dd813205d40978019091624f402784b90162025406e84650ab5047e00f80ca823b040407a8054822f130c27c405589ba015208ac4e100a904462718054821f145c02a410d89d60152084c4e700a9040e2728054820311cc02a40678212019a07fc009098103f602b85d6807700ec2a240fb9192013a07cc175017103de16782cd00fd03d628a8054805b17ec01640f3a1a2010a078c17b00a900a60149368809f00a402740a580520292077c029024d019e0148066806700a4019408180520202065c029019503b601480f281d700a40774077805201da074c029081d039e014879881c300a44c740df805233aa06ec02927210366014838a81af00a418f40d58052291a069c0291145034601488be819f00a442b40c58052250a061c02912cd03060148af6817b00a459340bb80522a5205cc029157502de0148b16816b00a453240b38052) (ReplayFast.packedGroup 5 0x5c06c8043010e0e4c902816b01d1000e1678011063217d401d80b701d224d40fd82c5054a021c02182651eca0192000c0390022011c167801d0116000c02788d703fe03a4790866d0c22151c39880870e7a1d1c03282650bde000496680b71086010a001c047003a17c4020803f1dd6022c05380a1012200a400140418be21504023801d011600e402980b709620b5c077804100863cc408c85ed04ca1f62029c047003a17c401c82cf00a60284713801700ab3c4c0214053815e3bac00b4047802200740854045a412010a001c00f002215042f888c5000500e600e8148806b04548e980548027004c04480a9013e00d404640138072004c027403981060b3c04681ff05ba1cdc39887bb0e7a01e401c85610a4a157c2d680e90a6e18bc33686110b46088417b40398012035a009c5f10636020c1678e270026012c079810c806b01e406d80428063002c021402f8bf2389c025848b021a01e44a58042805b0074065402b8a7a27546714021816e1a6405e401d805e12fc016802b0022007c0218021023e011c00e80f70e621ce439e87470f220dbc0408ebb036e02e425788c301dd00be006802d003e12fc0088094801b00344f484bf005e0094016802b0022007c0218021023e00c401a807b00f2034461780e90a7a18043dc807e806b004425f800d003e00b4015802f13d200c402380250086008408f826b0e6e1cc439c87cf0df2071c61780e90a7a40dc01a81bf00c63b142638ce3010500d6006805a8063011c01280d300de025c0978c2f01d214f43008129013100be006801f005a00bc2778039023604ec836402f805a00ac008801f097e00340218021023e011c002802f0a6a13b404a801d0e621ce43a3879106de230c03e402f803e071c6c3402d801a014a015c01f001a004425f8043004200ac0168025013a004403692f1013e028c08f826b0e6e1cc43e78747008e0f0403a8ce304da18dc074402d813a00440368021023e4bc404f826b0e621ce43c8804710f603a40a3804f0a8201c42f8806b095e03bc0839270805712fc006804300560094008802100da047c978826b0e6227a40678047185e153c074807100d500ae00689e9097e0044036801f013a010c0108075019e047c79187370f9e30bc04f85e501d1007e25f8057005600b400f80a2805b00ac25f800d0086015c00880270042047c01687370e721f3c3c88031004a011c45a802f00d100c602b809f00ce013c023853b0782174467185ff1a7e03a2016cf2300e900ae00884bf0086008401584bf005a0044013800d0086008408f80310e621d1c1b7804502e624ba018c011004e008408f84af00fe)))) (q (q (ReplayFast.packedGroup 4 0x1f34033401b89623c7408480b71a72028200ac029034e000e01c80110052009c167804f003e000c05b84b1002e0364021801523d1000e0148011004e007c0438003008a005a001c001004a00a400880270072013c00f80c5010e199c011866d0af2000c16280a70a760b3c0848061009200f427d810f018e03240218015028a00d415181fb114e44848fe91910b5a0d541a787cd0e621ce4019873d0f2a1a9c356801b08d205b424d81e31ffa404201ac04300c20424047809b0142271c0588ea4804700a400880270072013c00f8087014e03a40118035059e19940828009002d00d6000802501d218040278023000600a400880270072007c05380b7096203d4080801701b21f9467287b507761d1c95081108007000401280290022009c027801f010e029c29d803501d2008c30089272406000c06c4035800200940148011004e00e4027801f010e029c29d82cf0cda010c00a8035016e12c400b80d9023236f201ac3c108ce199c90191cd1fad00ce08980c500c2042402f80cd073a0d841b980330a9600d40788036807704643ec40298022014400080250072004400e810b01160b3c13680870fb249943a587410086046475d8017000712c405b4001802201440088001004e4abc0014027804e042a001c01d0072013c00080030962) (ReplayFast.packedGroup 3 0x3e00880510072004400a812f059e000c0258013001e00bc021804f0232035c8b7400f804a000c00a804b017a004409780390026003c04f80df2516048439b810101ea1f3c01e8f8f070e17fc027892f246e05cc00bc3bb0221005634c80008027000428e80cb00021a6400980150049004e000851d0062004a00ac0010a3a0384001914d007209b4021800b0075000e000851d096203fa000c001003a0222000c029003e00a4001848b0072004401382cf00020094053801501d2180429e801b002e008c05b80330782119401580868067003c080803d070d008e24586010a7a006c00b8011004e0b3c23186630faa)) (q (ReplayFast.packedGroup 2 0xc01c8011025e012c167803100a9001601c801100260c6400a80c3025e02f400780050bea05fc163833305fe005c6508f9d2481005e0098319001e001400a80c3017a05fc163833305fe0064001804b002204bc05480390002147404f80df022e4a2c1b5804d020203d439b8523031205cc3bb801707e5) (q (ReplayFast.packedGroup 1 0x2c0008f230e621d1c01080050232002c79187390f22472a002c00725420472001c0430016000c0029073029100168a68003801a00060008699000a) (ReplayFast.packedGroup 0 0x21c60024016801d0086453400181490232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33960 : (runProg 6 (evenMask 217) (s33960,get4 s33960 0) p33960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h95 h96 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s33960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5049,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,Z6526,Z1957,Z1957⟩,⟨Z2826,Z7592,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5424 u91 91) u93 93),Z1077,Z1077⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6818,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z418 65),(R Z4580 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1397,Z5774,Z1397,Z1397⟩,⟨Z2423,Z6976,Z2423,Z2423⟩,Z3472⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4794 u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R Z1787 u36 36),Z6062,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2629,Z7192,Z2629,Z2629⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4020 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨(R u7 Z1986 7),Z6666,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2886 64),Z7692,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z291,Z4307,Z291,Z291⟩,⟨Z1121,(R (R Z5496 u91 91) u120 120),Z1121,Z1121⟩,⟨(R u108 Z2222 108),Z6866,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3322⟩,⟨⟨Z462,Z4628,Z462,Z462⟩,⟨(R u126 Z1546 126),Z5809,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,Z3531⟩,⟨⟨Z692,(R Z4857 u76 76),Z692,Z692⟩,⟨(R u100 Z1848 100),Z6166,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2660,Z7255,Z2660,Z2660⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),(R Z5310 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2022 71),Z6737,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z7818,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4383 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5567 u93 93),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6893,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3375⟩,⟨⟨Z499,Z4667,Z499,Z499⟩,⟨(R u65 Z1698 65),(R Z5847 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7071,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩,⟨⟨Z765,(R Z4892 u76 76),Z765,Z765⟩,⟨Z1879,Z6310,Z1879,Z1879⟩,⟨(R u84 Z2696 84),Z7320,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4215,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1021 84),Z5385,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,Z6763,Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z362 71),Z4531,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u58 58),(R Z5735 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2346 u125 125),Z6917,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3433⟩,⟨⟨Z557,Z4716,Z557,Z557⟩,⟨(R u100 Z1740 100),Z5978,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7126,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z4976 u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1921,Z6410,Z1921,Z1921⟩,⟨Z2758,Z7451,Z2758,Z2758⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3984 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5205 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨Z2848,Z7625,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4276,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5462 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2166 108),Z6833,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4591,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5781,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2428,Z6993,Z2428,Z2428⟩,Z3495⟩,⟨⟨Z654,(R (R Z4807 u76 76) u91 91),Z654,Z654⟩,⟨(R u100 Z1792 100),Z6098,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2644,Z7210,Z2644,Z2644⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4028 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5283,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1993 7),Z6710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2896 64),Z7743,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z296,(R Z4331 u91 91),Z296,Z296⟩,⟨Z1126,(R (R Z5503 u91 91) u120 120),Z1126,Z1126⟩,⟨Z2232,Z6873,Z2232,Z2232⟩,Z3328⟩,⟨⟨Z483,(R Z4640 u120 120),Z483,Z483⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5818,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u108 Z2485 108),Z7048,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3546⟩,⟨⟨Z700,(R Z4866 u76 76),Z700,Z700⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6194,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2664,Z7278,Z2664,Z2664⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1009 84),(R Z5322 u91 91),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2052 u36 36),Z6746,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2957 121),Z7834,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4392 u93 93),Z334,Z334⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5575 u93 93),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6898,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z515,(R Z4684 u120 120),Z515,Z515⟩,⟨(R u65 Z1704 65),(R Z5857 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7077,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨(R Z779 u32 32),(R Z4899 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1898,Z6342,Z1898,Z1898⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7341,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4223,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,Z5395,Z1027,Z1027⟩,⟨(R u57 Z2099 57),Z6777,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z366 71),(R Z4544 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,Z5741,Z1328,Z1328⟩,⟨(R u126 Z2382 126),Z6922,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨(R Z568 u44 44),(R (R Z4736 u76 76) u91 91),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2599,Z7132,Z2599,Z2599⟩,Z3651⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6438,Z1925,Z1925⟩,⟨(R Z2767 u125 125),Z7491,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3991 u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R Z5220 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1972,Z6566,Z1972,Z1972⟩,⟨(R u127 Z2862 127),Z7645,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z267,Z4287,Z267,Z267⟩,⟨Z1103,(R Z5476 u91 91),Z1103,Z1103⟩,⟨Z2187,Z6841,Z2187,Z2187⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z436,Z4608,Z436,Z436⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5793 u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2435 127),Z6999,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3505⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4819 u76 76) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1797 100),Z6118,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2649,Z7238,Z2649,Z2649⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4040 u76 76) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5293,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),Z6723,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z7752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4352 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5540 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6884,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3351⟩,⟨⟨(R Z487 u76 76),Z4651,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u96 Z1649 96),Z5826,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u108 Z2493 108),Z7054,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3563⟩,⟨⟨Z704,(R Z4878 u76 76),Z704,Z704⟩,⟨(R u100 Z1860 100),Z6226,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2668,Z7293,Z2668,Z2668⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4112 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z5335 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2057 100),Z6752,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4408 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R Z5582 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2323,Z6904,Z2323,Z2323⟩,Z3390⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4699 u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨Z2556,Z7108,Z2556,Z2556⟩,Z3596⟩,⟨⟨(R Z784 u32 32),Z4935,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1903,Z6358,Z1903,Z1903⟩,⟨(R (R Z2740 u54 54) u61 61),Z7359,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4231,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,Z5403,Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z370 71),Z4555,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1340,Z5748,Z1340,Z1340⟩,⟨(R u126 Z2390 126),Z6934,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨(R Z572 u44 44),(R Z4773 u76 76),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u100 Z1752 100),Z6018,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2608,Z7158,Z2608,Z2608⟩,Z3670⟩,⟨⟨(R u65 Z851 65),Z5027,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6454,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z7520,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4007 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z5232 u93 93) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1976,Z6634,Z1976,Z1976⟩,⟨(R (R Z2874 u87 87) u120 120),Z7676,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z284,(R Z4302 u120 120),Z284,Z284⟩,⟨Z1112,(R Z5486 u91 91),Z1112,Z1112⟩,⟨(R Z2213 u44 44),Z6856,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z456,Z4615,Z456,Z456⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5802,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u127 Z2444 127),Z7037,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3521⟩,⟨⟨Z680,(R Z4852 u76 76),Z680,Z680⟩,⟨Z1817,Z6138,Z1817,Z1817⟩,⟨Z2656,Z7249,Z2656,Z2656⟩,Z3719⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5301,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2016 71),Z6731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7761,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4360 u91 91) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5556 u93 93) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6888,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3357⟩,⟨⟨Z491,(R Z4662 u120 120),Z491,Z491⟩,⟨(R u1 Z1666 1),(R Z5840 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨(R u7 Z716 7),(R Z4887 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1867 100),Z6286,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7301,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z5371,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2069 100),Z6757,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4415 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5722 u120 120),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,Z3425⟩,⟨⟨Z549,(R Z4711 u120 120),Z549,Z549⟩,⟨(R Z1735 u36 36),Z5958,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,Z7117,Z2576,Z2576⟩,Z3633⟩,⟨⟨(R u96 Z804 96),Z4950,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1911,Z6382,Z1911,Z1911⟩,⟨Z2746,Z7424,Z2746,Z2746⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4244 u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5410,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u121 Z2126 121),Z6808,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u1 Z392 1),Z4575,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u31 31),(R Z5765 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2396,Z6949,Z2396,Z2396⟩,Z3456⟩,⟨⟨Z621,(R Z4782 u76 76),Z621,Z621⟩,⟨Z1757,Z6046,Z1757,Z1757⟩,⟨Z2613,Z7178,Z2613,Z2613⟩,Z3677⟩,⟨⟨Z859,Z5042,Z859,Z859⟩,⟨Z1951,Z6494,Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z7578,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u20 20),(R Z5051 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1959,Z6530,Z1959,Z1959⟩,⟨Z2832,Z7594,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z5428 u91 91) u93 93) u120 120),Z1079,Z1079⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6819,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,(R Z5776 u120 120),Z1398,Z1398⟩,⟨(R Z2425 u63 63),Z6980,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3475⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4796 u76 76) u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1788 u36 36),Z6074,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2632,Z7194,Z2632,Z2632⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4023 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z5274 u120 120),Z935,Z935⟩,⟨(R u7 Z1987 7),Z6682,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2887 64),Z7695,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z293,Z4308,Z293,Z293⟩,⟨Z1123,(R Z5497 u91 91),Z1123,Z1123⟩,⟨(R u108 Z2223 108),Z6868,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3325⟩,⟨⟨Z472,Z4635,Z472,Z472⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5811 u120 120),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u64 Z2474 64),Z7043,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3533⟩,⟨⟨Z693,(R Z4862 u76 76),Z693,Z693⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6178,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2661,Z7256,Z2661,Z2661⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),(R Z5318 u91 91),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),Z6738,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z7820,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4384 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5569 u93 93) u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3376⟩,⟨⟨Z500,Z4668,Z500,Z500⟩,⟨(R u65 Z1700 65),Z5848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7072,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3577⟩,⟨⟨Z769,(R (R Z4895 u76 76) u120 120),Z769,Z769⟩,⟨Z1893,Z6318,Z1893,Z1893⟩,⟨(R u84 Z2701 84),Z7322,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1022 84),(R Z5387 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),Z6764,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z363 71),Z4539,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5736,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6918,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3437⟩,⟨⟨Z558,(R Z4722 u120 120),Z558,Z558⟩,⟨(R u100 Z1741 100),Z5982,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2589,Z7129,Z2589,Z2589⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R Z4977 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1922,Z6418,Z1922,Z1922⟩,⟨Z2761,Z7452,Z2761,Z2761⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3985 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5206,Z897,Z897⟩,⟨Z1968,Z6550,Z1968,Z1968⟩,⟨(R Z2849 u63 63),Z7633,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4279,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5467 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2171,Z6834,Z2171,Z2171⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1435 84),(R Z5783 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z6994,Z2429,Z2429⟩,Z3498⟩,⟨⟨Z657,(R (R (R Z4810 u76 76) u91 91) u120 120),Z657,Z657⟩,⟨(R u100 Z1793 100),Z6106,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2645,Z7214,Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4032 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),Z5285,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z7746,Z2897,Z2897⟩⟩,⟨⟨Z297,(R Z4343 u91 91),Z297,Z297⟩,⟨Z1127,(R Z5504 u91 91),Z1127,Z1127⟩,⟨Z2233,Z6876,Z2233,Z2233⟩,Z3331⟩,⟨⟨Z484,Z4642,Z484,Z484⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5820 u120 120),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u108 Z2487 108),Z7051,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3547⟩,⟨⟨Z701,(R Z4869 u76 76),Z701,Z701⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6202,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2665,Z7281,Z2665,Z2665⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R (R Z5324 u91 91) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2053 u36 36),Z6749,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2961 121),Z7835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4396 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5578 u93 93) u120 120),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z6899,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z518,Z4686,Z518,Z518⟩,⟨Z1706,Z5858,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z7080,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨Z780,(R (R Z4901 u76 76) u120 120),Z780,Z780⟩,⟨Z1899,Z6346,Z1899,Z1899⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7342,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5399,Z1028,Z1028⟩,⟨(R u121 Z2112 121),Z6779,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z367 71),Z4546,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1336,(R Z5744 u120 120),Z1336,Z1336⟩,⟨(R u126 Z2384 126),Z6924,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩,⟨⟨(R Z569 u44 44),(R Z4745 u76 76),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u100 Z1749 100),Z6002,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2602,Z7134,Z2602,Z2602⟩,Z3661⟩,⟨⟨(R u65 Z845 65),(R Z5018 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6442,Z1928,Z1928⟩,⟨(R Z2769 u125 125),Z7502,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3992 u76 76) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5228 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1973,Z6602,Z1973,Z1973⟩,⟨Z2863,Z7646,Z2863,Z2863⟩⟩,⟨⟨Z268,Z4292,Z268,Z268⟩,⟨Z1105,(R (R Z5478 u91 91) u120 120),Z1105,Z1105⟩,⟨Z2189,Z6843,Z2189,Z2189⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z440,(R Z4610 u120 120),Z440,Z440⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5794,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2438,Z7014,Z2438,Z2438⟩,Z3506⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4823 u76 76) u93 93) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1799 100),Z6122,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2651,Z7240,Z2651,Z2651⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5294,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z7753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4356 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5548 u93 93) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6885,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3352⟩,⟨⟨(R Z488 u76 76),Z4655,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5830,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u108 Z2498 108),Z7056,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3564⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6230,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2671,Z7295,Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1014 84),(R (R Z5337 u93 93) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2058,Z6753,Z2058,Z2058⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4411 u93 93) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5584 u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z6905,Z2330,Z2330⟩,Z3413⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4702,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1730,(R Z5866 u120 120),Z1730,Z1730⟩,⟨Z2560,Z7112,Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u96 Z798 96),(R Z4937 u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1905,Z6362,Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),Z7395,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4239,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1046,(R Z5405 u120 120),Z1046,Z1046⟩,⟨(R u121 Z2121 121),Z6788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071⟩,⟨⟨Z386,Z4559,Z386,Z386⟩,⟨Z1349,(R Z5750 u120 120),Z1349,Z1349⟩,⟨(R u126 Z2391 126),Z6938,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3452⟩,⟨⟨Z599,(R Z4776 u76 76),Z599,Z599⟩,⟨(R u100 Z1753 100),Z6022,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2610,Z7165,Z2610,Z2610⟩,Z3671⟩,⟨⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6466,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7529,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R Z5233 u93 93),Z908,Z908⟩,⟨Z1977,Z6646,Z1977,Z1977⟩,⟨(R u64 Z2883 64),Z7689,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z287,(R Z4303 u120 120),Z287,Z287⟩,⟨Z1114,(R (R Z5491 u91 91) u120 120),Z1114,Z1114⟩,⟨(R Z2214 u44 44),Z6857,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3317⟩,⟨⟨Z457,Z4616,Z457,Z457⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5804 u120 120),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2449 u79 79),Z7038,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3524⟩,⟨⟨Z683,(R Z4853 u76 76),Z683,Z683⟩,⟨(R u100 Z1845 100),Z6142,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2657,Z7251,Z2657,Z2657⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5305,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),Z6732,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7762,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4362 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5557 u93 93),Z1182,Z1182⟩,⟨(R u108 Z2280 108),Z6889,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3359⟩,⟨⟨(R Z492 u76 76),(R Z4663 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨(R u7 Z720 7),(R Z4889 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z6294,Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u36 36),Z7308,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4196 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),Z5376,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2071,Z6758,Z2071,Z2071⟩,Z3018⟩,⟨⟨(R u7 Z343 7),(R Z4416 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,Z5723,Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z6911,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩,⟨⟨Z551,(R Z4712 u120 120),Z551,Z551⟩,⟨(R Z1736 u36 36),Z5966,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7118,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3635⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4959 u91 91),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1914,Z6394,Z1914,Z1914⟩,⟨Z2748,Z7445,Z2748,Z2748⟩,Z3824⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4246,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1074 u93 93),(R Z5412 u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),Z6812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u1 Z395 1),Z4576,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1365,Z5766,Z1365,Z1365⟩,⟨Z2401,Z6957,Z2401,Z2401⟩,Z3458⟩,⟨⟨Z632,(R (R Z4785 u76 76) u93 93),Z632,Z632⟩,⟨Z1758,Z6050,Z1758,Z1758⟩,⟨Z2619,Z7187,Z2619,Z2619⟩,Z3679⟩,⟨⟨Z864,(R Z5044 u120 120),Z864,Z864⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z7589,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5052,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1960,Z6538,Z1960,Z1960⟩,⟨Z2838,Z7595,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5429 u91 91) u93 93),Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),Z6822,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z422 65),Z4583,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,Z5777,Z1404,Z1404⟩,⟨(R Z2426 u63 63),Z6982,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3489⟩,⟨⟨Z652,(R Z4797 u76 76),Z652,Z652⟩,⟨(R Z1790 u36 36),Z6082,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2642,Z7197,Z2642,Z2642⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4024 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5275,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z6686,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z7696,Z2888,Z2888⟩⟩,⟨⟨Z294,(R (R Z4315 u91 91) u93 93),Z294,Z294⟩,⟨Z1124,(R (R Z5500 u91 91) u120 120),Z1124,Z1124⟩,⟨(R u108 Z2224 108),Z6869,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3326⟩,⟨⟨Z473,Z4636,Z473,Z473⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5812,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2482,Z7046,Z2482,Z2482⟩,Z3534⟩,⟨⟨Z695,(R Z4864 u76 76),Z695,Z695⟩,⟨(R u100 Z1850 100),Z6182,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2662,Z7266,Z2662,Z2662⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z5320 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7821,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4388 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5570 u93 93),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,Z3380⟩,⟨⟨Z503,Z4679,Z503,Z503⟩,⟨(R u65 Z1701 65),(R Z5850 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3578⟩,⟨⟨Z771,(R Z4896 u76 76),Z771,Z771⟩,⟨Z1894,Z6322,Z1894,Z1894⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7332,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4219,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5388,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z364 71),(R Z4542 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5738,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6919,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3439⟩,⟨⟨Z560,(R Z4723 u120 120),Z560,Z560⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨Z2590,Z7130,Z2590,Z2590⟩,Z3647⟩,⟨⟨(R u1 Z828 1),(R Z5009 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1923,Z6422,Z1923,Z1923⟩,⟨Z2764,Z7477,Z2764,Z2764⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R Z5215 u91 91),Z899,Z899⟩,⟨Z1969,Z6558,Z1969,Z1969⟩,⟨(R Z2850 u63 63),Z7641,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4283,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5470 u91 91) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2175 108),Z6838,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5784,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u127 Z2430 127),Z6995,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3500⟩,⟨⟨Z663,(R (R Z4811 u76 76) u91 91),Z663,Z663⟩,⟨(R u100 Z1794 100),Z6110,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2646,Z7217,Z2646,Z2646⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4036 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R Z5289 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),Z6715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2898 64),Z7747,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z298,(R Z4344 u91 91),Z298,Z298⟩,⟨Z1128,(R (R Z5506 u91 91) u120 120),Z1128,Z1128⟩,⟨Z2241,Z6877,Z2241,Z2241⟩,Z3337⟩,⟨⟨Z485,Z4643,Z485,Z485⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5821,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2489,Z7052,Z2489,Z2489⟩,Z3550⟩,⟨⟨Z702,(R (R Z4873 u76 76) u120 120),Z702,Z702⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6206,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2666,Z7285,Z2666,Z2666⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4110 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1011 84),(R Z5325 u91 91),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2055 u36 36),Z6750,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2962 121),Z7846,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5579 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6900,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z519,Z4687,Z519,Z519⟩,⟨Z1712,(R Z5860 u120 120),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7089,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩,⟨⟨(R Z782 u32 32),Z4930,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1900,Z6350,Z1900,Z1900⟩,⟨Z2719,Z7355,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4227,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5400 u120 120),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6782,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z368 71),Z4547,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1337,Z5745,Z1337,Z1337⟩,⟨(R u126 Z2386 126),Z6925,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨(R Z570 u44 44),(R (R Z4748 u76 76) u120 120),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u100 Z1750 100),Z6006,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2605,Z7136,Z2605,Z2605⟩,Z3663⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z7510,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3995 u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5230 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1974,Z6610,Z1974,Z1974⟩,⟨(R u127 Z2865 127),Z7647,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z269,Z4296,Z269,Z269⟩,⟨Z1107,(R Z5479 u91 91),Z1107,Z1107⟩,⟨Z2207,Z6846,Z2207,Z2207⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z452,(R Z4612 u120 120),Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5799 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2439 127),Z7029,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3517⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4824 u76 76) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨Z2652,Z7243,Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4043 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5295 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),Z6726,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7754,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4358 u91 91) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5549 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2274 108),Z6886,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3353⟩,⟨⟨(R Z489 u76 76),Z4659,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1659,(R Z5832 u120 120),Z1659,Z1659⟩,⟨(R Z2504 u128 128),Z7057,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3566⟩,⟨⟨(R u7 Z710 7),(R Z4881 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6246,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2677,Z7296,Z2677,Z2677⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R Z5338 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2061 100),Z6754,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4412 u93 93) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5714 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,Z6907,Z2332,Z2332⟩,Z3415⟩,⟨⟨Z547,Z4703,Z547,Z547⟩,⟨Z1731,(R Z5869 u120 120),Z1731,Z1731⟩,⟨Z2563,Z7113,Z2563,Z2563⟩,Z3620⟩,⟨⟨Z799,Z4946,Z799,Z799⟩,⟨Z1908,Z6370,Z1908,Z1908⟩,⟨(R (R Z2743 u54 54) u61 61),Z7413,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4240,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1056,Z5406,Z1056,Z1056⟩,⟨(R u121 Z2123 121),Z6791,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3076 64)⟩,⟨⟨Z387,Z4563,Z387,Z387⟩,⟨(R Z1362 u31 31),(R Z5758 u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u126 Z2393 126),Z6939,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨Z609,(R Z4777 u76 76),Z609,Z609⟩,⟨(R u100 Z1754 100),Z6026,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,Z7173,Z2611,Z2611⟩,Z3674⟩,⟨⟨(R u65 Z854 65),(R Z5039 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6474,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7560,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R Z5265 u120 120),Z910,Z910⟩,⟨(R u7 Z1981 7),Z6650,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7690,Z2884,Z2884⟩⟩,⟨⟨Z288,(R Z4304 u120 120),Z288,Z288⟩,⟨Z1118,(R Z5492 u91 91),Z1118,Z1118⟩,⟨(R u108 Z2217 108),Z6858,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3318⟩,⟨⟨Z459,Z4623,Z459,Z459⟩,⟨(R u126 Z1544 126),Z5805,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z7040,Z2454,Z2454⟩,Z3527⟩,⟨⟨Z689,(R Z4855 u76 76),Z689,Z689⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6150,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2658,Z7252,Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1003 84),(R Z5307 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2019 71),Z6733,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z7766,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4363 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5563 u93 93) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6890,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3372⟩,⟨⟨Z493,(R Z4664 u120 120),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z5844 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩,⟨⟨(R u7 Z723 7),(R Z4890 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,Z6298,Z1873,Z1873⟩,⟨Z2694,Z7309,Z2694,Z2694⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),(R Z5379 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2074 100),Z6759,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),Z4515,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5729 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2344 u125 125),Z6912,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3428⟩,⟨⟨Z552,Z4714,Z552,Z552⟩,⟨(R Z1738 u36 36),Z5970,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7120,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3641⟩,⟨⟨Z811,(R (R Z4963 u91 91) u120 120),Z811,Z811⟩,⟨Z1919,Z6398,Z1919,Z1919⟩,⟨Z2751,Z7446,Z2751,Z2751⟩,Z3825⟩⟩,⟨⟨⟨Z194,Z4247,Z194,Z194⟩,⟨(R (R Z1075 u87 87) u93 93),Z5413,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R Z4578 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u31 31),(R Z5771 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2402,Z6961,Z2402,Z2402⟩,Z3469⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4792 u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨Z2620,Z7188,Z2620,Z2620⟩,Z3689⟩,⟨⟨Z873,Z5045,Z873,Z873⟩,⟨Z1953,Z6506,Z1953,Z1953⟩,⟨(R Z2821 u120 120),Z7590,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3983 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5054 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1963,Z6542,Z1963,Z1963⟩,⟨(R Z2846 u63 63),Z7596,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4272,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5461 u91 91) u120 120),Z1088,Z1088⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6829,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z424 65),Z4584,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1410,(R Z5780 u120 120),Z1410,Z1410⟩,⟨(R Z2427 u63 63),Z6990,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3491⟩,⟨⟨Z653,(R (R Z4806 u76 76) u91 91),Z653,Z653⟩,⟨Z1791,Z6094,Z1791,Z1791⟩,⟨Z2643,Z7200,Z2643,Z2643⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4027 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5282 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z6702,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2895 64),Z7742,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z295,(R (R Z4316 u91 91) u93 93),Z295,Z295⟩,⟨Z1125,(R Z5501 u91 91),Z1125,Z1125⟩,⟨Z2226,Z6872,Z2226,Z2226⟩,Z3327⟩,⟨⟨Z476,(R Z4638 u120 120),Z476,Z476⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5814 u120 120),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2484,Z7047,Z2484,Z2484⟩,Z3545⟩,⟨⟨Z699,(R (R Z4865 u76 76) u120 120),Z699,Z699⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6190,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2663,Z7267,Z2663,Z2663⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R Z5321 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2044,Z6745,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7825,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4391 u93 93),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u96 Z1222 96),(R (R Z5574 u93 93) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2313,Z6896,Z2313,Z2313⟩,Z3382⟩,⟨⟨Z514,(R Z4683 u120 120),Z514,Z514⟩,⟨(R u65 Z1703 65),(R Z5854 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7076,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨Z773,(R (R Z4898 u76 76) u120 120),Z773,Z773⟩,⟨Z1897,Z6330,Z1897,Z1897⟩,⟨(R u84 Z2707 84),Z7333,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4220,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z5394 u120 120),Z1025,Z1025⟩,⟨(R u57 Z2095 57),Z6772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z365 71),(R Z4543 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1322,(R Z5740 u120 120),Z1322,Z1322⟩,⟨(R u126 Z2380 126),Z6920,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩,⟨⟨Z563,(R Z4724 u120 120),Z563,Z563⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨Z2598,Z7131,Z2598,Z2598⟩,Z3649⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨(R Z2766 u125 125),Z7486,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3990 u76 76) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R (R Z5219 u91 91) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1971,Z6562,Z1971,Z1971⟩,⟨(R Z2851 u63 63),Z7644,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z247,Z4284,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5471 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2177 108),Z6840,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5786 u120 120),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2433 127),Z6996,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3501⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4815 u76 76) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1796 100),Z6114,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,Z7228,Z2647,Z2647⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5290,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1997 7),Z6716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z7748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4348 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5539 u93 93) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2269 108),Z6881,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3341⟩,⟨⟨Z486,Z4644,Z486,Z486⟩,⟨(R u96 Z1646 96),(R Z5825 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u108 Z2491 108),Z7053,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3551⟩,⟨⟨Z703,(R Z4874 u76 76),Z703,Z703⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6214,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2667,Z7286,Z2667,Z2667⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4111 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),(R Z5333 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2056 u36 36),Z6751,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z337 7),(R Z4400 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5581 u93 93) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6901,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4688,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1718,(R Z5863 u120 120),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z7097,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩,⟨⟨(R Z783 u32 32),(R Z4934 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1902,Z6354,Z1902,Z1902⟩,⟨Z2735,Z7356,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨Z1034,Z5401,Z1034,Z1034⟩,⟨(R u121 Z2117 121),Z6783,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z369 71),Z4548,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1339,(R Z5747 u120 120),Z1339,Z1339⟩,⟨(R u126 Z2388 126),Z6926,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3449⟩,⟨⟨(R Z571 u44 44),(R Z4749 u76 76),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u100 Z1751 100),Z6010,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2607,Z7147,Z2607,Z2607⟩,Z3665⟩,⟨⟨(R u65 Z849 65),(R Z5026 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6450,Z1937,Z1937⟩,⟨(R Z2771 u125 125),Z7512,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3996 u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z5231 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,⟨(R u127 Z2868 127),Z7650,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z270,Z4300,Z270,Z270⟩,⟨Z1108,(R (R Z5485 u91 91) u120 120),Z1108,Z1108⟩,⟨(R Z2212 u44 44),Z6847,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z453,Z4614,Z453,Z453⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5800,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u127 Z2441 127),Z7034,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3519⟩,⟨⟨Z679,(R Z4850 u76 76),Z679,Z679⟩,⟨Z1808,Z6130,Z1808,Z1808⟩,⟨Z2655,Z7247,Z2655,Z2655⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),Z5296,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2013 71),Z6729,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4359 u91 91) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5552 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6887,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3355⟩,⟨⟨(R Z490 u76 76),Z4660,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5835 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7058,Z2507,Z2507⟩,Z3568⟩,⟨⟨(R u7 Z714 7),(R (R Z4886 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6254,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7300,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R Z5370 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2067 100),Z6756,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4414 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5715,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z6909,Z2334,Z2334⟩,Z3422⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R Z1734 u36 36),Z5954,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2570,Z7116,Z2570,Z2570⟩,Z3632⟩,⟨⟨(R u96 Z800 96),(R Z4949 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1909,Z6374,Z1909,Z1909⟩,⟨(R (R Z2744 u54 54) u61 61),Z7418,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4243 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5409 u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2125 121),Z6806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u1 Z389 1),Z4567,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u31 31),Z5759,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3455⟩,⟨⟨Z620,(R (R Z4781 u76 76) u120 120),Z620,Z620⟩,⟨Z1755,Z6030,Z1755,Z1755⟩,⟨Z2612,Z7176,Z2612,Z2612⟩,Z3675⟩,⟨⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6486,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7568,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,Z5266,Z915,Z915⟩,⟨(R u7 Z1984 7),Z6654,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,Z7691,Z2885,Z2885⟩⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨Z1119,(R Z5494 u91 91),Z1119,Z1119⟩,⟨(R u108 Z2220 108),Z6863,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3319⟩,⟨⟨Z461,Z4627,Z461,Z461⟩,⟨(R u126 Z1545 126),(R Z5808 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2462 64),Z7041,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3530⟩,⟨⟨Z691,(R (R Z4856 u76 76) u120 120),Z691,Z691⟩,⟨(R u100 Z1847 100),Z6162,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2659,Z7254,Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5308,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2021 71),Z6735,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z7768,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4364 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R Z5564 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6891,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3373⟩,⟨⟨Z496,Z4666,Z496,Z496⟩,⟨(R u65 Z1692 65),Z5845,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z7070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩,⟨⟨Z758,(R (R Z4891 u76 76) u120 120),Z758,Z758⟩,⟨Z1876,Z6306,Z1876,Z1876⟩,⟨(R u100 Z2695 100),Z7310,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1020 84),Z5380,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2080 u120 120),Z6762,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),Z4519,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5730,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z6915,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨Z554,Z4715,Z554,Z554⟩,⟨(R u100 Z1739 100),Z5974,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7122,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z4964 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,Z6406,Z1920,Z1920⟩,⟨Z2757,Z7447,Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5415 u120 120),Z1076,Z1076⟩,⟨Z2145,Z6817,Z2145,Z2145⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R Z4579 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z5772,Z1394,Z1394⟩,⟨Z2408,Z6972,Z2408,Z2408⟩,Z3471⟩,⟨⟨(R Z647 u79 79),(R Z4793 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨Z2623,Z7191,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z882,(R Z5048 u120 120),Z882,Z882⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,⟨Z2825,Z7591,Z2825,Z2825⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33960 ok33960)
