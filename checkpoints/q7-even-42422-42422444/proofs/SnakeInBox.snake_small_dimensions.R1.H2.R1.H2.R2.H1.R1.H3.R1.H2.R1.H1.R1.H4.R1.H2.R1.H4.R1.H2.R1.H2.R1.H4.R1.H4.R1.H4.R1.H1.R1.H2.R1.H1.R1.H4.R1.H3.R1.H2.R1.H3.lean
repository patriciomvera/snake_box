import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s11731 : Store4 := (node (node (node (node (node (lf 155659) (lf 97318390276241) (lf 3473755) (lf 8781442889593360089100)) (node (lf 1433735) (lf 1026937276964839556) (lf 1080983766665396314) (lf 7969786161343779700768)) (node (lf 84122774184073) (lf 53332287348761) (lf 15704948842) (lf 84122774184073)) (node (lf 8412526040113757855906) (lf 131407411765419) (lf 1117015867252277334) (lf 8412526040113757855906))) (node (node (lf 10000343173) (lf 12148056213) (lf 3408255) (lf 7231916391796985692180)) (node (lf 14026940553) (lf 120410282221763) (lf 116560313384984) (lf 7969885240535582031904)) (node (lf 18143888236565) (lf 122060489179290) (lf 16644866228) (lf 18143888236565)) (node (lf 2751766537) (lf 62129856716849) (lf 127555160834096) (lf 2751766537))) (node (node (lf 684626317392527492) (lf 4228341815) (lf 1080949681804935196) (lf 6493992586751244533782)) (node (lf 99516071190661) (lf 7449731143) (lf 1026943870544117784) (lf 7674701315354766327856)) (node (lf 14966595743) (lf 53332689952801) (lf 1117015865104793654) (lf 14966595743)) (node (lf 1400875) (lf 2040033) (lf 6493992579054663139336) (lf 1400875))) (node (node (lf 112711552966797) (lf 13356277955) (lf 1053944576715079738) (lf 8781532967083465801750)) (node (lf 6715326495144419672198) (lf 1080987069898653840) (lf 16644374568) (lf 7969930293024530235454)) (node (lf 1008894837687255184) (lf 130857454854342) (lf 16644833376) (lf 1008894837687255184)) (node (lf 96768634421388) (lf 3424567) (lf 7010456379322219577356) (lf 96768634421388)))) (node (node (node (lf 1204357) (lf 1080961229026328720) (lf 3514795) (lf 8781587004781436207116)) (node (lf 1695919) (lf 12027736550504854511622) (lf 6346382606463792283672) (lf 7305766425083811184672)) (node (lf 119307817394313) (lf 136903762026649) (lf 125358017249356) (lf 119307817394313)) (node (lf 127004935774371) (lf 15772237994) (lf 1117015867520712794) (lf 127004935774371))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 702645114081869848) (lf 7305793440084505690132)) (node (lf 10134659219) (lf 129207314768067) (lf 100065759117336) (lf 8781623044573571514400)) (node (lf 1279039888305635348) (lf 6510338135) (lf 1116994974383554614) (lf 1279039888305635348)) (node (lf 128104447402149) (lf 16175194321) (lf 5534689829625983565832) (lf 128104447402149))) (node (node (lf 1155211) (lf 860289795624386718) (lf 125355600994344) (lf 7305703369191469744150)) (node (lf 117108525670533) (lf 14966972619) (lf 6863008536317934354460) (lf 7305793455477668479024)) (node (lf 14966841503) (lf 1013431976446263456) (lf 131955086458956) (lf 14966841503)) (node (lf 8633859947400709554314) (lf 3178765) (lf 8191210127429340741640) (lf 8633859947400709554314))) (node (node (lf 385055) (lf 1459208065340948484) (lf 14362402902) (lf 6493974574551758274586)) (node (lf 18143619768341) (lf 118761551593620) (lf 100067101294636) (lf 8560289153779092930622)) (node (lf 1368227) (lf 1908841) (lf 131956831289446) (lf 1368227)) (node (lf 7449468971) (lf 3350935) (lf 7305631306099873546252) (lf 7449468971)))) (node (node (node (lf 1335435) (lf 1532085) (lf 3482023) (lf 7010456383720266088468)) (node (lf 5435957261) (lf 127008023044291) (lf 1026906487148216344) (lf 8560145022098342395936)) (node (lf 1269787) (lf 1117015867454554264) (lf 1008923976355545174) (lf 1269787)) (node (lf 8486285992611741450374) (lf 7584211047) (lf 1117024664687607914) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 104465886920854) (lf 981868290979348504) (lf 6493974572352735019030)) (node (lf 1269907) (lf 114362968260804) (lf 117657945423896) (lf 8191210142822503530532)) (node (lf 86321998758028) (lf 1008928926708973774) (lf 123157516910646) (lf 86321998758028)) (node (lf 97318121808009) (lf 16174948529) (lf 7010438362724686807048) (lf 97318121808009))) (node (node (lf 1155085) (lf 105015575691422) (lf 14228553867) (lf 7231979443291280621590)) (node (lf 7822122132367603810436) (lf 16040845519) (lf 123155772080156) (lf 8781541988576371720240)) (node (lf 6509830173) (lf 127558718357668) (lf 1867988) (lf 6509830173)) (node (lf 26941055131685) (lf 3260687) (lf 6051207673089068548108) (lf 26941055131685))) (node (node (lf 1187975) (lf 125908377247941) (lf 1867911) (lf 7969849208440028119066)) (node (lf 1677910025) (lf 52232641372183) (lf 1117024660526858284) (lf 8191327254005001420868)) (node (lf 99517413531813) (lf 128108608659625) (lf 1053968770869837926) (lf 99517413531813)) (node (lf 11745452199) (lf 3162439) (lf 8781370831999322030092) (lf 11745452199)))) (node (node (node (lf 7158066364012550996100) (lf 1499299) (lf 3219847) (lf 7305631310497920057364)) (node (lf 10805715085) (lf 1663051) (lf 6862963498122637312024) (lf 7969876233336327274528)) (node (lf 8043618172539944263818) (lf 14899962058) (lf 1053965470187470944) (lf 8043618172539944263818)) (node (lf 2751782949) (lf 1080995317913796814) (lf 127554087092256) (lf 2751782949))) (node (node (lf 1237127) (lf 172627486793770) (lf 10470121500) (lf 7674566193072293806102)) (node (lf 117110136283283) (lf 1695823) (lf 16644243480) (lf 8191210146121038413866)) (node (lf 4228112407) (lf 1004422578034032798) (lf 16644489270) (lf 4228112407)) (node (lf 1044931881915957412) (lf 25636487230) (lf 7010483398720960593928) (lf 1044931881915957412))) (node (node (lf 81000834017446539126980612) (lf 401441) (lf 12214919222) (lf 8560145016600784257046)) (node (lf 84022336846697872777953286) (lf 12396716473473078771728) (lf 100066832859176) (lf 7305793463174249873470)) (node (lf 88521223381137) (lf 131407277777095) (lf 16644751446) (lf 88521223381137)) (node (lf 97318390243469) (lf 3326231) (lf 7305586270103599759372) (lf 97318390243469))) (node (node (lf 1302667) (lf 1026937276964839618) (lf 2031751) (lf 8781415878990712094752)) (node (lf 2214797321) (lf 122060287959190) (lf 1736884) (lf 8781650087062056714310)) (node (lf 125905424130181) (lf 136904835899561) (lf 8855419057754612645974) (lf 125905424130181)) (node (lf 16040452263) (lf 3342663) (lf 7231916387398939181068) (lf 16040452263))))) (node (node (node (node (lf 548875) (lf 132503030833321) (lf 3490139) (lf 8191210129628363997196)) (node (lf 1695879) (lf 12027664488512300269574) (lf 136354072715354) (lf 8191147090228696973344)) (node (lf 119307280507017) (lf 136903762043093) (lf 16107602032) (lf 119307280507017)) (node (lf 8412526037914533249156) (lf 15973834954) (lf 1080989269256699990) (lf 8412526037914533249156))) (node (node (lf 11074084997) (lf 12148048020) (lf 3441023) (lf 7305703368091958116372)) (node (lf 14027202705) (lf 129206375243971) (lf 1008905282778824728) (lf 8781541979780278698016)) (node (lf 18143888236557) (lf 1826911) (lf 1080990366486626406) (lf 18143888236557)) (node (lf 3288670217) (lf 62129454063665) (lf 122058542137406) (lf 3288670217))) (node (node (lf 756683911430455428) (lf 516155) (lf 136349911965724) (lf 6494019608349008805910)) (node (lf 117108257235077) (lf 14027448519) (lf 136354743910424) (lf 7969849220534656024624)) (node (lf 10671579287) (lf 53332287299617) (lf 1080989267109216310) (lf 10671579287)) (node (lf 58827831877675) (lf 1974497) (lf 7674584199774221926408) (lf 58827831877675))) (node (node (lf 7526974222789667537028) (lf 13624713411) (lf 136351925231674) (lf 8781541974282720559126)) (node (lf 7896026202252887867526) (lf 119311307415701) (lf 12081004588) (lf 8191291221909447508030)) (node (lf 11208532131) (lf 130857454854310) (lf 16107995248) (lf 11208532131)) (node (lf 3288719403) (lf 3359035) (lf 6493974566855176880140) (lf 3288719403)))) (node (node (node (lf 1335429) (lf 1080961229026295952) (lf 3457387) (lf 5903633724897170210836)) (node (lf 7600842271574581133446) (lf 98531217821735768159698950) (lf 810733705034432536) (lf 7674701306558673305632)) (node (lf 720660063086346376) (lf 1008925627905638552) (lf 15302557876) (lf 720660063086346376)) (node (lf 127005338443943) (lf 130857655943338) (lf 1080989269525135450) (lf 127005338443943))) (node (node (lf 11074183301) (lf 12819292327) (lf 819738704393715736) (lf 7674737328758622568468)) (node (lf 10403094675) (lf 8634004080183119200394) (lf 8264961083723387158552) (lf 6494001601647080685604)) (node (lf 88521223348365) (lf 6376087639) (lf 112162400469046) (lf 88521223348365)) (node (lf 97318121824393) (lf 16175194289) (lf 5903624711100845686792) (lf 97318121824393))) (node (node (lf 1269899) (lf 105015844192430) (lf 11543863340) (lf 7674638250666331865110)) (node (lf 117110136348821) (lf 16040714443) (lf 1116992773615435804) (lf 7969876242132420296752)) (node (lf 8191210140627843104918) (lf 128108474179749) (lf 16644669516) (lf 8191210140627843104918)) (node (lf 8633913990596238000266) (lf 3195149) (lf 8781505937789120135176) (lf 8633913990596238000266))) (node (node (lf 647215) (lf 117111747289283) (lf 14630871130) (lf 7010483408616565243930)) (node (lf 1677910037) (lf 14295793812) (lf 1117004869317263404) (lf 8781650082664010203198)) (node (lf 1400995) (lf 62129454243881) (lf 131957099724906) (lf 1400995)) (node (lf 7449600047) (lf 3522881) (lf 7674566187574735667212) (lf 7449600047)))) (node (node (node (lf 1597579) (lf 1482915) (lf 3252619) (lf 6493974571253223391252)) (node (lf 5436088337) (lf 963883583311200390) (lf 1116978479695626264) (lf 8781505950983259668512)) (node (lf 50031738724379) (lf 190221820584010) (lf 125358688338006) (lf 50031738724379)) (node (lf 8486322021408760414342) (lf 7449960551) (lf 81373255860236) (lf 8486322021408760414342))) (node (node (lf 188423) (lf 450601) (lf 1008889888743620632) (lf 7010483406417541988374)) (node (lf 1220629) (lf 114362968260748) (lf 123155503644696) (lf 8191210143922015158310)) (node (lf 87971467526284) (lf 1008928926708973726) (lf 15302311990) (lf 87971467526284)) (node (lf 128104447385737) (lf 16712016089) (lf 7674521149379438624776) (lf 128104447385737))) (node (node (lf 42334217805837) (lf 516145) (lf 15302295691) (lf 7305766419586253045782)) (node (lf 7822230218758660702340) (lf 62128917192781) (lf 1026943870812553244) (lf 7969930285327948841008)) (node (lf 6509830169) (lf 15369535652) (lf 2031828) (lf 6509830169)) (node (lf 26941055131661) (lf 3162391) (lf 6272568601973985820684) (lf 26941055131661))) (node (node (lf 1302673) (lf 117111747289221) (lf 1867915) (lf 8191210137324945391642)) (node (lf 5972893719) (lf 122610110881943) (lf 12215287862) (lf 7969930297422576746566)) (node (lf 125905692598437) (lf 132506789404841) (lf 1080990368634110054) (lf 125905692598437)) (node (lf 12819226795) (lf 3211591) (lf 7010501415318493364236) (lf 12819226795)))) (node (node (node (lf 1409392645) (lf 1499283) (lf 3416479) (lf 7674566191972782178324)) (node (lf 11879456909) (lf 58829979623499) (lf 8043555118842196099096) (lf 8191237162221244547104)) (node (lf 8043618171440365453450) (lf 14899962010) (lf 1080987067951743072) (lf 8043618171440365453450)) (node (lf 3288670247) (lf 1080995317913796782) (lf 130852622024736) (lf 3288670247))) (node (node (lf 1368199) (lf 172627486793754) (lf 981870490002604060) (lf 7969714098252183502870)) (node (lf 86321931657349) (lf 5436465223) (lf 8043744270026546003992) (lf 8781505956480817807402)) (node (lf 6375596055) (lf 1843297) (lf 8855401025763917086774) (lf 6375596055)) (node (lf 1044928033423917192) (lf 25636356158) (lf 7969714090555602108424) (lf 1044928033423917192))) (node (node (lf 95118293082253) (lf 175926021586976) (lf 12483387450) (lf 8781505945485701529622)) (node (lf 84023517438318590189256710) (lf 1080987069898670284) (lf 14228455464) (lf 7674737351848366751806)) (node (lf 1008894837821505688) (lf 131407277777063) (lf 123159932829786) (lf 1008894837821505688)) (node (lf 96768634470564) (lf 3375389) (lf 7674521151578461880332) (lf 96768634470564))) (node (node (lf 1433739) (lf 954875284410613892) (lf 2031755) (lf 7010555469509138186272)) (node (lf 5972959257) (lf 118761685827734) (lf 14362771542) (lf 8191327260602071187536)) (node (lf 125906229502117) (lf 1117024664621465828) (lf 1117012568717344854) (lf 125906229502117)) (node (lf 7583703085) (lf 3178833) (lf 7305703363693911605260) (lf 7583703085))))) (node (node (node (node (lf 548883) (lf 1080961229026328744) (lf 3408225) (lf 7674737324360576057356)) (node (lf 1433759) (lf 12027736546106338197510) (lf 1053965467436007520) (lf 8781442900588476366880)) (node (lf 119307817394325) (lf 119311441764505) (lf 2031796) (lf 119307817394325)) (node (lf 8412526040113757855876) (lf 15973834922) (lf 1026943874973302874) (lf 8412526040113757855876))) (node (node (lf 13221568645) (lf 1499191) (lf 3506559) (lf 7674638249566820237332)) (node (lf 1204243) (lf 120410416439491) (lf 125356406407192) (lf 7969930276531855818784)) (node (lf 15944730714125) (lf 53332690034775) (lf 102266795671606) (lf 15944730714125)) (node (lf 7046766601) (lf 1657386792662138928) (lf 130854635290686) (lf 7046766601))) (node (node (lf 756688309476966532) (lf 516151) (lf 11275395112) (lf 7010555464011580047382)) (node (lf 117110136316053) (lf 16040730831) (lf 12080873500) (lf 8191210149419573297200)) (node (lf 14966579355) (lf 1585320401457315872) (lf 125358554169402) (lf 14966579355)) (node (lf 129205167038635) (lf 16644964576) (lf 6494001586253917896712) (lf 129205167038635))) (node (node (lf 7527046280383705464964) (lf 13624729795) (lf 13691347020) (lf 8781587010278994346006)) (node (lf 7896026205551422750854) (lf 14497259716) (lf 125356406571052) (lf 8781587032269226901566)) (node (lf 1351843) (lf 127558852591782) (lf 2031844) (lf 1351843)) (node (lf 4228259887) (lf 3391803) (lf 7010483400919983849484) (lf 4228259887)))) (node (node (node (lf 1597573) (lf 1080961228892078224) (lf 3285391) (lf 6493929535256949604372)) (node (lf 1187857) (lf 118211393151171) (lf 85772107743256) (lf 7969849211738563002400)) (node (lf 972861642219094152) (lf 9150593986187843240088) (lf 131955623886960) (lf 972861642219094152)) (node (lf 127005875314855) (lf 1957999) (lf 1117021365884239974) (lf 127005875314855))) (node (node (lf 13221666949) (lf 12282290327) (lf 837753102903230488) (lf 8781541973183208931348)) (node (lf 1220755) (lf 8634058124478159274122) (lf 112160387203096) (lf 7674593222366639472676)) (node (lf 87971467575444) (lf 122610245099727) (lf 14228570166) (lf 87971467575444)) (node (lf 128104984289447) (lf 132507191877809) (lf 7674512142180183867400) (lf 128104984289447))) (node (node (lf 1400971) (lf 105015844192414) (lf 1474695) (lf 7969786155846221561878)) (node (lf 117110136283269) (lf 14966972615) (lf 102265050841116) (lf 7674737344151785357360)) (node (lf 1318945) (lf 15571132612) (lf 14363033686) (lf 1318945)) (node (lf 8633913991695749628042) (lf 3162383) (lf 7010429357724455305228) (lf 8633913991695749628042))) (node (node (lf 81605370723245044590002182) (lf 125907840311491) (lf 15033171975) (lf 7010528444612839030810)) (node (lf 2214797335) (lf 52232775720983) (lf 125358554054700) (lf 8781541999571487998020)) (node (lf 99517145063587) (lf 132506789404901) (lf 16644964464) (lf 99517145063587)) (node (lf 11879702695) (lf 3547567) (lf 7969714092754625363980) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 1482899) (lf 3449251) (lf 7010483405318030360596)) (node (lf 5436219409) (lf 1035941177349128326) (lf 92369177608216) (lf 7305793446681575456800)) (node (lf 120409073885339) (lf 190221820583962) (lf 1008926175378800730) (lf 120409073885339)) (node (lf 8486322024707362447494) (lf 131407411994831) (lf 104463939911706) (lf 8486322024707362447494))) (node (node (lf 581639) (lf 450585) (lf 125354527252504) (lf 7231844335302459260950)) (node (lf 99516071190675) (lf 112713499443340) (lf 15302066200) (lf 8191327237512327004198)) (node (lf 2214846487) (lf 1008928926708908190) (lf 126456051843126) (lf 2214846487)) (node (lf 128104984289417) (lf 16712007896) (lf 7969669054559328321544) (lf 128104984289417))) (node (node (lf 80999653353768227677749252) (lf 516129) (lf 16644472971) (lf 7674701301061115166742)) (node (lf 7822230220957683957892) (lf 12396644407632502292496) (lf 1117015863359963164) (lf 8781587024572645507120)) (node (lf 87046200935750735069642768) (lf 127558718357668) (lf 119861129461846) (lf 87046200935750735069642768)) (node (lf 24741897609229) (lf 3227927) (lf 6493929530858903093260) (lf 24741897609229))) (node (node (lf 1433745) (lf 125907840311429) (lf 15704612970) (lf 8781505947684724785178)) (node (lf 2214797333) (lf 119311441649815) (lf 125356540854326) (lf 8781587036667273412678)) (node (lf 99517145063557) (lf 136904835915945) (lf 1080992567657365610) (lf 99517145063557)) (node (lf 16040452267) (lf 3227975) (lf 7453250294686092181516) (lf 16040452267)))) (node (node (node (lf 4630618117) (lf 1532067) (lf 3359103) (lf 8781370836397368541204)) (node (lf 10805715081) (lf 113813212455107) (lf 8264916047727113371672) (lf 8781532972581023940640)) (node (lf 8043618172539877081226) (lf 122060489179290) (lf 128658162745450) (lf 8043618172539877081226)) (node (lf 2751782921) (lf 1080995317913600174) (lf 104465013653546) (lf 2751782921))) (node (node (lf 1630343) (lf 104466155389082) (lf 1008892087766876188) (lf 8191075027137100775446)) (node (lf 99516339658901) (lf 7449747535) (lf 8265105198911463276568) (lf 8781541985277836836906)) (node (lf 10805829787) (lf 53332690018385) (lf 8855419040162426601526) (lf 10805829787)) (node (lf 1044931881915957384) (lf 210014103650366) (lf 8191075019440519381000) (lf 1044931881915957384))) (node (node (lf 112710479126669) (lf 1597507) (lf 981886982677020730) (lf 7305793441184017317910)) (node (lf 84023517546408279848181766) (lf 1008921229322190992) (lf 117659019165736) (lf 7969885257028256448574)) (node (lf 1008894837821505680) (lf 128108608413863) (lf 15302606938) (lf 1008894837821505680)) (node (lf 96768634470540) (lf 3178785) (lf 8781325796003048243212) (lf 96768634470540))) (node (node (lf 1695883) (lf 1026932878448541828) (lf 1008926172627337306) (lf 7231916398394055458848)) (node (lf 5972893705) (lf 122060220711062) (lf 15033860192) (lf 8781623070961850581072)) (node (lf 125905692565637) (lf 61030076604459) (lf 1026943874704867414) (lf 125905692565637)) (node (lf 7583703081) (lf 3244369) (lf 7674638245168773726220) (lf 7583703081))))) (node (node (node (node (lf 1138821) (lf 8855234388183685070992) (lf 3490145) (lf 8781541968785162420236)) (node (lf 1695903) (lf 12027736550504384708614) (lf 136355548889099) (lf 7231979448788838760480)) (node (lf 119307280490633) (lf 136903762043033) (lf 1008918478797406284) (lf 119307280490633)) (node (lf 1368103) (lf 130857655943338) (lf 8855446081551400173658) (lf 1368103))) (node (node (lf 11074117765) (lf 3691307031) (lf 3539327) (lf 8781442893991406600212)) (node (lf 1543675923) (lf 129206509461699) (lf 6863008534118911098904) (lf 8781587015776552484896)) (node (lf 18143888187405) (lf 6510338139) (lf 8486340043499488362550) (lf 18143888187405)) (node (lf 92919941079177) (lf 16175194345) (lf 130856782774366) (lf 92919941079177))) (node (node (lf 106507) (lf 4228341815) (lf 11275427880) (lf 7231916392896497319958)) (node (lf 99516339626117) (lf 13893198023) (lf 1008905283047260188) (lf 8781505959779352690736)) (node (lf 14966579351) (lf 123710025179297) (lf 1117015865373229114) (lf 14966579351)) (node (lf 6862972516324592599178) (lf 3178761) (lf 7674593206973476683784) (lf 6862972516324592599178))) (node (node (lf 7527046286980775231620) (lf 111063963566275) (lf 1736839) (lf 8191327228716233981974)) (node (lf 1253401) (lf 14497259668) (lf 6863008545114027376684) (lf 8191327250706466537534)) (node (lf 11476983971) (lf 130857387475110) (lf 128658296356966) (lf 11476983971)) (node (lf 7449485359) (lf 3522875) (lf 7231844329804901122060) (lf 7449485359)))) (node (node (node (lf 1204363) (lf 1499317) (lf 3375473) (lf 7674521155976508391444)) (node (lf 2214731789) (lf 127007486173379) (lf 7895909108658213191704) (lf 8191210140623480274976)) (node (lf 972865490711134344) (lf 1117015867454570648) (lf 981902378591273046) (lf 972865490711134344)) (node (lf 6715398561535624495238) (lf 7584211051) (lf 1117024664419172454) (lf 6715398561535624495238))) (node (node (lf 13221798021) (lf 105015642742935) (lf 10201653272) (lf 8781587009179482718228)) (node (lf 10403111059) (lf 44535388872717) (lf 14228324376) (lf 7010555471708161441828)) (node (lf 87971467575436) (lf 122610245099679) (lf 117659958689846) (lf 87971467575436)) (node (lf 128104447402121) (lf 16175145169) (lf 5903633718300100444168) (lf 128104447402121))) (node (node (lf 1663115) (lf 105015844126878) (lf 1474699) (lf 8781442895090918227990)) (node (lf 6641530511650192507012) (lf 16040714439) (lf 119857237147676) (lf 7969885249331675054128)) (node (lf 2214830105) (lf 15571132580) (lf 15034122336) (lf 2214830105)) (node (lf 1417261) (lf 3244303) (lf 5903633720499123699724) (lf 1417261))) (node (node (lf 1187979) (lf 125908377182403) (lf 15033491552) (lf 7453340374375221149722)) (node (lf 48930482233367) (lf 48934106488855) (lf 1117015864433705004) (lf 8781587035567761784900)) (node (lf 125905424130211) (lf 136904835916005) (lf 128658163007594) (lf 125905424130211)) (node (lf 16040468655) (lf 3178821) (lf 8191075021639542636556) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 1532087) (lf 3187075) (lf 7231844334202947633172)) (node (lf 9731940489) (lf 1035945575865442438) (lf 6715389545532692463640) (lf 7674728328156437577760)) (node (lf 6862900449933387776138) (lf 122610245001371) (lf 125358956773466) (lf 6862900449933387776138)) (node (lf 8486322024707295297670) (lf 131407411994799) (lf 122056528871456) (lf 8486322024707295297670))) (node (node (lf 1122439) (lf 335897) (lf 837755301926486044) (lf 7305631311597431685142)) (node (lf 117108257235091) (lf 114362968211596) (lf 131951596797976) (lf 7305703380186586021930)) (node (lf 4228128799) (lf 1008928926440472734) (lf 131953610063926) (lf 4228128799)) (node (lf 792726454291169416) (lf 25636487262) (lf 8191029983444245594120) (lf 792726454291169416))) (node (node (lf 81000833945388945089052676) (lf 4228259873) (lf 837769595577647158) (lf 8191210135125922136086)) (node (lf 1237015) (lf 12396716465226540220432) (lf 12080971816) (lf 8781623053369664536624)) (node (lf 88521357631641) (lf 1892455) (lf 123159664394326) (lf 88521357631641)) (node (lf 26941055082509) (lf 3277079) (lf 7231799293808627335180) (lf 26941055082509))) (node (node (lf 1695889) (lf 125908377182341) (lf 16107044871) (lf 8781388857392947822624)) (node (lf 1677893641) (lf 122060287959238) (lf 13691682892) (lf 8781623065464292442182)) (node (lf 125906229469349) (lf 132506789388457) (lf 1026940576169934934) (lf 125906229469349)) (node (lf 12819226791) (lf 3260743) (lf 7010555458514021908492) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 1532051) (lf 3383707) (lf 7010555462912068419604)) (node (lf 11879456905) (lf 120410416455883) (lf 12080840728) (lf 7674737335355692335136)) (node (lf 1286173) (lf 14698496154) (lf 131956697628784) (lf 1286173)) (node (lf 3288670245) (lf 1080995317645164718) (lf 122057602613296) (lf 3288670245))) (node (node (lf 9740061028098951421958) (lf 1564735) (lf 1053928084040663068) (lf 6272631657866327261206)) (node (lf 117108525703317) (lf 6375989319) (lf 8265123213309972791320) (lf 7305766433879904206896)) (node (lf 10805829783) (lf 53332690018337) (lf 8855446061760190873654) (lf 10805829783)) (node (lf 1044931881915941000) (lf 2040049) (lf 6125057697579801018376) (lf 1044931881915941000))) (node (node (lf 112710479093893) (lf 4765294659) (lf 1008908580441292858) (lf 7674728322658879438870)) (node (lf 118209782161559) (lf 1080987069898670224) (lf 131952670539816) (lf 8191246185913173721150)) (node (lf 1008894837821472912) (lf 131407143297191) (lf 15302656096) (lf 1008894837821472912)) (node (lf 95119165653132) (lf 3211553) (lf 6272586616372495335436) (lf 95119165653132))) (node (node (lf 1302663) (lf 1026937276495052932) (lf 1053962168901124186) (lf 7305703374689027883040)) (node (lf 88520954929301) (lf 1777753) (lf 1867956) (lf 88520954929301)) (node (lf 6641602578041397330052) (lf 199018987479114) (lf 8855446079352376918102) (lf 6641602578041397330052)) (node (lf 97318524526761) (lf 3391835) (lf 7969786150348663422988) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p11731 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbe2251c151029e128a2b8c353069a0ddc0bf42c784ca0b1c15544c182a2053c260456b86ea0ed22b4c3290aed055e0ab808a8acf0dbc1b0452386f205cc1aa448b86de0d32237c575072215c2234c38f072615a2233c38f072615ca124c38f0491110604a82d6885f02140af4387870e15aa0bec27502fa0d4a200c033080107c60a9848a82cf059c0f881cc8733184c129861484930e4c291415583ea0e72047c08f02a9043e047810e830b09240c240e9814203a2048c0910e1d0d1e0a0834686bf069c1cc4317828a0c5a02bc01b00ad07e60fc835e807f00cc01f4409860616a21e7c01f08110e6e155826305d50e660118710850f097c14340d5805603521c3c391071e159a055c14501550c5e164831706690a2e1518382844f058c0cb4161873202241cd410f8036043a02bc127011e015a087c1270e29036e1fb83f507ae0f3c00080da821b000c145408380c20ada038c10d00e20c0c2334071821e0584078807f00e2043c073815f0882020c03f8039066e18f20b0c07f00e2043c073815f010600dc0b083370b79058608780e70881043e0868083010201fc01d803908fa094422c842f048a0c1c19b8386821b043401d80390b2a199c35a822708fa1162086c469007200dc087810d02c202fc23344698b5210bc234830108dd16a601e803905f51656041807f007a00e417d833681e703cc2d7448581da16a2241c5af01d616aa240c0f901ee03c4305447f848a0e1a23ec08100fe00ec01c8231042e093a220c46f02a610ba21fc17b06a510f61c0836082d305a40c7443b80760644008808a886f0dfc1938312883b0124026817b03bd0f9e027804b06390e1e32b82270d650df620e83b88643013c0268388849307540e885f6830b17cc0e986ae81cb17940c28437001e01e407080e500f609241be8443009e012c19083e70476044c18f84828643109c190848302260e1a190c04f00960c8419183ba870f012c2ca437d80fa01ec03c806f009e013418383c1077e173419a815d0e320e1c1be847d087610f4220843f064e0e3c375447d822611f21bec04f009a012c336866f0ce219cc3358675067e0df4242447d88fa120423f838f02a21a4a2f2c243086d048e024804b0243048c0908615024a1792091c1230cd5178616f82b28b9b013c025831e830b01240258457030a04c222bc049009604ba21bc0490096115c21b85cd030a04ba2e6c457086e118e024804b0261048e30881270bc1048609081230b99115e08f845700f2013c03d824900fa01bc02584630782057422f83f902a20914347831d08bb0c9c22e4405805201921ffc3ff080a0d121a3c347066d030606082228d371bc419e83430d351bc637883410d311c8e01580d286bf0d7c0cb472180ea057a036c03300d91c7e03b80750739002e04480770322002c021470d85ea102e0a180af01c9100609a870d01b90dfe200840b071e0dfa106c09b00c9081610680750409101e20384248e3b09141dd40ab8156045a38dc30305cd0a0603081e084f309e4006828087e709c41a943e3822a0c6a0f9c1f3049d0f6e1f183da87bf032c11143cb87960fca1e9c1e703d617da02ac01b0066023c02a803f07930f4c1e44055824e01520aac05507be05520dac0b10422045a012c09f004a06d208cc319023106d60da8042828f051c07043ab83de0eac10440d1815a034238cc38907391c5e04f80408e2b055402b83df87960f7a389c02300851c3e1578056882f0d0c0aa42d7879a0b5a20ac25f0509104605480e08813025c02143ed8046010202cc04700b103a60108040807f04d40744031806200fa143c035050d0a1601a828480ab011c02a4283806a0a0a145c03505150a2601a828881b700cc06d40dd8066037206cc03301b1015e023805687c310541f043cd882e0f321f5c3ed07d50f9e1f683e6880f102420344038812100a205c4110815019e024806680cb0124032418f8076063a155c04f0555065e01d8196832700ec0c94191807606420cac03b0329073602681cc838f01340e341cb809a072a14ac03d0529038601c80e081cb00e407240638092018a071c03901c5045e02581168237012c08d4297807a0a5a149c03d05251c1613287048e0300ec38044c9803e025c0204185827e00e407f818487f30c7c19a40e9814e03a406c4043806e010a0d8c02303610166387805887e3091426443c7849a0f1a036c06d07e2036a16bc3fb05ad0f361e6806c87d30fa41fc470f8e1e01b2388c16302fd0c561928314883710841f2c41b07c90ffe20d83fe883f0ca41dd441985a20cd21f1c41f07c50f2e20c83ca8e1f0f3420b83c8879f0f3c036441380da0a141e783f588260fd2386c3f100d90f461e8806c87ab104c1ea43f187aa104c1e743d187a20f5c06c43d3882e0f4a020c0370081093620b83f08233012c08c4185815203820c0c18100160612022c03700890476025811c84970934042824a8253044c094470b86061c2606582e685c3056405f812c847b0c1405f82e6839308f410e81c885b70b6c03b82e0855b013c163826505591c1e0398077066910361fb83d7881a0f5a382c03d058e0a4a381c09d006e0424020416180e201fc0ae415b82c201cc0ad41b1806e027c0d88042866707bc1cf43318666021c198441d883e1072380c16703e2065a37fc3250625) (ReplayFast.packedGroup 6 0x14602881d30c7e075c3214381846e08cc254402b8056009c098415d80de01e40ae42eb802e071c0e581f505150116011804484e709cc175432d85220d8207bc4f109de0b4c27540eb81d6183c07b85b281d703ac07885ac860b03fc2c340fb81f618f407885bc81f703e407685b681e703ec0794143860a0b9a06dc2450659002e0b0839f05960e22002c0430016050a001c2bb026a03bc17780db0006001206dc0ef026a0bbc06d42838576105213ec38104f9036e06d8282875b0eb416f44f587b20fa4144440d881a0372273c2f1051111061a583fe852b06bc14a43c78742110214ac35d00160a52142c037013e022a0d2c13703ca0f32018c1a5050a0f1c01844e585a20e72267c163034e0642241c16307fd016e02d8132844f080c1f74195848a090c29340fd844e0652079c0f30b7603c431d40f381fa03ca0e9c1d303aa07442ea41d38ba2074c3204227844e06fa240c13505de03720c0c2bb06860b620a1c00d052901b605383d0800b01b406d80050505045e0a18180816302c408b42c7848a0b1a07ac48101ea120a25fc0cb08c5118605e8462853705dc20140538386013c024804d0096014c2fa85df0536044c23043ab80fa0eaa25ec3c108f5082e10581dc824b178c092866889770efc22a414582e208c204dc31f028a0c62031c09b00c50fbe0b881da849b09341f741f7832e06da0b4c367045607dc0b440ab863e02ac18c409782f60d3a00fc01f012d121601682e4845f069c0b1822f03ee063a13ec1f5039903ee07680f901f616d20b5c16b038d0536004827c828b051408b40f581ea05342408484894f0af4160860484fb005413e418380460d340c144a589a20c9c26744178126105a1a0c33f0681123e1b7834e886f027c0f6820a885f0ca40a98151091d109626481b6883702a4071440f818a088a201c371069d0f2601782f880af015c1e4803e87ff083c0c143e780c20ad21e8c03307a1036e01980da84b7080c0b881be83f707ec12d434582a20d121ddc3270775021e042808707390f8e16e83770a0a0ef60bb834e876f012402782b48757012c027807907f20f9a0b9c173069d025e04b806486fb1c0c0994039842e00e210fc21f0d860964346432d8486129a192c075085d04f609e811c84a315dc128858885bb141410782dc810309dc040432384de0baa17cc04f05f10c56122824309cd0c4e136834c85bb14e411984e082cb01cc16e4091803a02420a1c1650a3102be0a180af01c10be6131801885ef032c17542e186260c7a164c2c9063d0b1e1218524853f098411e408184de08f201cc0390077086414f40398076020401c42ab82d6072a14fc21b00310416082861284a30ca42bd423d842a084c00c423980c20aca118c0bd0445087e12982550d0102ee05d84bf065612f20afc50709f905660ac825304b21a3a0acc6c504aa1a0a0abc245048614a20a0c2430472106c1de412f80ee021c0af412d82b2055a082c141025901fe0978105026100e601c807f049e08c210ec2fb028e0bda0c4c1bd07da06e202fc05f043a0844290414980ca04ba08ac18906c9044613582ea81a705b40ba801880bf017c10e855e80e30df4207405f843a017c038855d0422142428e8437077e147a064c32502a60c041ff86fe80e30874069821100e208f4285407180be08440698457043a145c19380710a160c0c0e482e701921292069c0d302220efc02f821d0ad204542c58583062a100c212871d042e150a08ac05f01a604441088115043a15a42898315080610941db838f0a39045610e851681ff0c9c194857881a7087402f83bf01a60cc4108856909ca147c28e81fb071e167c2d3850b05c20eaa069c21d042e084417c40bb864e0ca425d405f822a017c0a485cd07c60cbc196831f058e0aac1088217043e003413182510132072403a80d300ca0c1c09780ff05f5017e08a829f0b9a0f8c1978323063e01c415082170b52017c12880bb0e4204ba0a4c11507c60c7c0a48312817702ec02f8130894b09ac2d442f989ea08d425242cd85f20bec16683348a330d34017817e843b087410884f88a2b153418084ae889f01dc19b42dd810e0b72204c17706a100a604c802902610e960fd83a485930b241554099825a04c404c806486ff09b41a9429f87c604540a48337053e0c7a0a4c07902910c4e164833684e30124027806f00fa178210ec211043a1464137827704e2102422785a884e308741388519077e0b6c28a827704de0cc418985030a0e13dc03880bf06fe1bec17184630b5102fe05f851b86120b9a28cc2110a0914561f18115063e0b2430844f785a613da287c36506c2062c1ce437f893e0c0427d421d86fe0872283c329064e143a10ec3c505d6032c064821d0ae10c4e28a85110a0e146428d829b0625115e037807902be115a19fc33f0dc60d0c347433f867e0cf434543418d1a1b841a086e68c2704b4098809902bd18461388263055510de14d84368b53087c2d4460b86de0ed22fbc18d06e20d8a2f9c2c505bd072618182e4829302140a481c886ff0d341d982e486270cac1bf83128bcb0c241da45af860e15aa2d5c379076916a610e80188b2b038417e4569864e15a22c0c245083d15f618182f684a309440e4457786560c9c2c04575865615f21aac37706a915ce0b7834e86db0db41a640df81be)) (q (ReplayFast.packedGroup 6 0xd84048801b011a0274019803f0d4619fc34a82bd07420abc02c82d6807f00740d381b10036027401f825905b100fe0d383cf0046010c0468163031e089402280e7003606c403a84cf06c2024402b801d068604d40198047057a0f441e680a507ba0fec20b811f007e0a54311403f803a0bfc01181a702c6063c0218075099e0d84048803f05ca035201fc1a70046058c107818e803b069c02281b1013a00fc00e81070d9e0964350401d80aa00fc0478023034e0f3c0b1818f008a06c40218075099e0d84048801b01ce0894050808d013a0ffc1b7836d003a17a430385fb0b2604d425383a1014e121c1e8401d80aa00fc047801b034e008c021804502c6063c0738225011a0274023801d0c321a8c05382bd07a2016609c822b0d11007602a803f011e00cc01181a7079e058c0c78045008601d426783610122006c0738225011a04d402b862d0c520af4157801d00d2016202bc135008e029c02b83d1057a0fc202ac03f011e069c0118043008a058c0c78225014202741e786050de61a7c083862b00aa01a60e78068807f069c011804300ea133c0b1818f06c20f3c04e81b10142024401f806d0bfa09642f5406d834e008c0218075099e01140b1818f06c202740d8808d0142089400d8091011e00fc06c80e7008e01b430d86a7014e0b041e8822b080d01b602381a7008a039c0b18023031e089402180a1011a06c409a82590daa1894160806c81b3041c36982590d4902460b18440807f023c00d8023034e010c03a84cf008a058c0c7836106ae02340d8809d079e024406c810305060fdc1eb803f020e09642f6403f844a0ffc2c9836f06da00fc06e85f0820703640b181a7079e008c0c78045013a06c4021808d00ea133c1ab801b011e024412c85e681b3058c0d383cf0046063c022809d0362010c0468075099e0d5c00d808f01220aec0738225008e04ec06c810704b2185c05383d1027208ac34340d984b21a62048c091020e1b5c34085ff0d9604d402383da8123039c11280910b26178c2fc8253007d024615d8047027619f4310813500d9023e01181a7008601d4267804502c6063c1b08357014206c404e83cf01b2023c08186310baa192c326810707fe18341a581270c8e02441e582828207008c0d3804300ea133c0b1818f06c20364047835701420f3c1ff834b020619940b3c5dd0cc204ee157801d04be0a0c12682688207008c0d38043011e028404e810304b218e2081c1a70046010c03a84cf02c6063c1b083ff06960db41b780dd874215b206cc1b1034e011406c864902061b3a06cc1a7013a023c12c8636811f069c02281b1013a08bc081821e8037069c011804502c6063c11281b1013a0f3c00d8069039e023c06e80d9045e040c36e81e50d9d037606e81e70c0e1bdc3518055020e18b206ec6cf0cfe17ec083835c811f06c400d81e3034e008c021803700de058c0c78069014201dc039809d079e0bfc04780d705f6120c0bd821702ce0e64035803b05520ce41a480dd03d6079c35f40dd8dea0bb437c40d98cc6079c324408f8036069c0118163031e01ac116866303d6194a035c1630046069c115818e80d3008c0b181a700d2063a00dc02302c6069c0c7801b00d3083c1af401b80d601a401181a7008601d4267804502c6063c1b0835701ce089405081b1013a0f3c0e7801b011e04ec06e823f04b21aa408383ff0c3a0d2c053869d01b2094e1bb83d8847f1bf43538609020e015431740dd80d601a407380dc82771a1411f8252811f006c01181a7008601d4267804502c6063c034835701ce089404782ef0275023e00d8023034e01140b1818f039e08940d8809d079e08ac0f381eb07a619ec3618055020e187a00dc1a7008a06c412a81eb03ce006c047822f02061b0a047c1a70046058c0c781b1011d006e12a81e703d6008c0d38163031e073c0d8801b011f08ac322401b83ce07ac03481a7008a039c0118043014206c404e83cf045e04041e986c10cf6187c1a1801b024e023a12ac1a703620274178864f0d0a08bc12a86c685e3069c04e81e505e208bc12c869285e3069c0118163031e08ac32d42538dae1804342810700aa189a0f4c1a70046058c116818e81bb089417784f501b9078e0f186d103d21ada0f1c1e303ce1af209dc25301b9024e09d82f1081a024a203c13502721a2a1f8c6ed055e181a1f2c69d055e17c21ccc38307310cf636382550d09093e03c8211049d0a1e37a82870ddd0bb6176833d0a210f6e12f83c685b30b6434243c7806a0b0420943bd84aa0964322439982ce0772077c13501de03621aec0550c450b6600186d0852b0af41d082d884a70b0427a423f84820bbc27a419182e2088a092c255047e094c0928398800b06bc14a835d002e001403a8190831f010c03a818e875b0af41e343018ac20c0425c409d813a1c4a091c12308850e4e12183f0857f0de40b940c3891a054c26840b7816e030c00c4093857e139a001c0930005090607784808303024c0c040a3814609020d5c1ab086d0e3e1bc83bc86531554194855a868b0ca42c0840706890dde1f48282853f0a7c2c783930b210a7e1c783910b19090616283ac84770ddc0b941d387120e0c0fa839e829f14542a7405180a2074c2e940a985f602a410e41298226053c120812907b608ea0ebc42107ca08ea01ec03d053d) (ReplayFast.packedGroup 6 0x19c01081b3000201d40e283650e0a0012033c137002a038c0ad8221022203d40338120826f00540e14037849600dc18780f301b6034201ec00b02da05d4108803c816302140398208807b015400a815b04420444033803d0162048407a802100ea01cc03b81c7066a05aa058c2a90161048606d824b02b6046c090848c807b01540888067002a03840578147010a01cc1048137007a0bd417441378496056c2be81250242124c11a84ca824b04941c940d1866202ec373400b801603441a98550815b08240fb400b8446002c06c83528017002c040c3bf0ac9002e11180ad0422084c04781d7019a092c040807500e601dc0e380e1066a073c033816b001602ec02080db0c061ae40ea86b0801708440e3824b02b604dc0798285039215ac00541c982b600dc10f41378422071c06682db0496056c04781d7066a0c3c09b8197073e0e2c0e48299050a032416381ab82b203b41de41598cf61a4c1d0868a819303fc23f853f0a7a032429d41378422056c1ba8069039206ac16d824b02b6056416381db026e19ec1d1868a83b71964076869082b3092c07f81588393022c07d416b85fa0994148839f0715020611182110426023c0eb824b0102036c0b583310176168a0b5c223019a02b41e28303043a00f40e440818446084c04781db02d6088c1088213011e075c0ad841b0662027407d404581020dd4022836283b708440ed82650009076e07781d986060f120d2c37b034a01a20ebc2a90155073e0e08054838b071c00541c38552026a0e0c2a3071106e6170831a8083125c2448499093a023424d402187da01040108222833b06e40d0819d0d5906e62e181990b8d06de10a80e0821f12fc08782f6834f12fc08741a5827606fa0d1c70904f1017616d870505860ad402e82de833715b42a582d30ac1063e25b84ad05a612ca0c4c35b036d060e2348386808b02040c58383054e01120c0c2db01460a2a0bec1f5038d002e005838480a711d4232845b089610e4029846a805f068c0d0819d0d5500b6016802f044505ae1f68041019a088a087c26b021d03fe07f816a82df15140e184ec82d715fc195830482c710fc171816282d310fc0bd80d181a2088a0a9c15304c60c7a0b3c17b06fe10740be8054804b0f3c01281e082c7107421f832304ee01520a9c2c90635052e188821c8107020c02c82388283080c09c413b83da065a09ac4a3026904e60ed81e10e02109202bc05705ed04de260849102a6134a09ac1f1098d034601680d082630dc41a84057897e015a08fc11f00a904b60f0812d03bd00fe01f8281025b07fc0e6412780f6093a08fc29106cd046604780470445044e14880ee821f084c047827300a9043614e850e820f021c27285948207076410640c182ea0302080c24b02b6052a04ec569013903f607e81bc818f031c0ba805481df085410e40c78446031c02a40dd82ee08c206cc26f0426023a058c319063e0cbc05840d583c213240df40d380ea062c0c440b786d20d3c1a6821b02e615cc0308217000900660bc816f0031029e38f85f2814b09b413a8038813b15d42c2409380e6113a047c0cd011d024624282e6811f02e400c408d848e0eec08981d681170ca4193832b0aad02061ca8397008901b626b8237093d00d601a813080d713cc11a849e80d306ec38b81b8803b007405b4061803a0f2202dc01d0259016600e82f880af00740404055803a08f2023c01d01a5011600e808a8033007400c403f80c2077a01dc151096500de1808558806b04f4099403384d60b92011c4b9046a14e200ec47908fa11642388233089a0e3c222401b83361702002c383071207d40b54003860e16aa000c0370046058c0d38043031e01bc00080050006098401d4003841e060a000c1630046069c0c7820f0362069c011804300ee000403a84cf06b60e340b18073013a01141e7817f0a0a0efc1e083b5073a041c183805b03ba071421e8337023207040f9831d0782000c09281208007133425281408003058c01181a7031e010c03a84cf06ae011407380a1011a01dc03981b1013a0f3c1b0801b0122007417f81e905f6000401a80330576000c0b3803f0c8e18d42eb83a1008e06041fd81a50456194201fc28302760fd42ea85cf07fa0d0c14a40038576089400182ef01260a241fa83fd00aa0b5401f83e480ab0bfc19d83370bde04ec34d403f852a0b5433e82af0bc500ce1ab808d006618e434b85eb0d4e097c02383c702d2101a019c35701ce0894046803305de09041ec83e9050e0b04086840080670d5c33285db0cbe011c1ed813702d21952000c1a70046010c0508001013a1a7c0d886cd00d6095c36d40018046069c0218163031e00740f483cf0362006c11280a1011a027401f85d90bd2181c2fd8033026a0d0c253829507fa0fec1ea83cd000203ba01fc023034e010c03a84cf008a058c0c78361003a07a40d880910036027401f865d055e18dc3318055008e0d0c02b83a1075a11dc1e1846c80af039c32486c902020abc087862280ab00fc01181a702c6063c0d8804300ea133c1b0809107fe0db402b813700aa0e84324822f0d7d015e0d3802302c6063c04e822d0c6d015601f8023034e0f3c0b1818f008601d426783610122028409b80550cba08bc36c4055855e0adc2a4403f808e008c0d38163031e06c40218075099e))) (q (q (ReplayFast.packedGroup 6 0xee1b885648043002c010802d007600f4063826100a2011c1d482b0808f098405382b08077002c01d8041818e00f62308456807700ec01bc3bf006d00ee010801703f2002c167803d008205840aa839d06b215ac0f780d3037a0fbc05e803a808300b416781d304c20bdc01682910ad60c2c0a28004807b00841308565006305dc1a9402d809e099406340218016008401e802d077e0e9c1d482b30092031c1898564805b00f4010800b078a0e3c023816106ea043c02a802d04fe002c010803d078a011c0b0837500aa00b408a856b021e0d5c125801504ba143c1b280a701120ae4168808300820c6403480e7046216bc00082c701161b8c2e486df0dd21b1404a803080d3041c185405582c20ac4162850e808f0e3c028802d034e09fc00b8015008e05c404180a3050101461db83e7018e0bac0e0403d804200f41df8021006e00f6005804f018e0a8c1508161078a0dd4028402180460efc011838f0042002c01e80c1017a02fc13c826708c60152020c0050e3e082201ec023071e0084005803d005a09e40d1814d01961c2c0c88099006604cc20280050e3d00f622b8267018d00ce097813d068e0c62011c00b0066008a01dc01f021204ca01bc3e30ac90086005804f0596031c00a800d0042051405e8037077e00f42b5803a807b002c0108037077e08c405e8145009e031c006801505960c1c01e8099081601041cf8161010a0aa408e4041802a143c1b282a9000204f4085403d806e00840058145077e02f402780c7001a0054165837500770e7c0b080750552019401a403780160084019c0dd0ac90086010800b009e031c00b827d044e05c41658033066604e2019c0210016013c063801704fa05c406a80330322098c17b838d06ea0d940ef81870256034406b82c70772108c1f082290a5900ce010800b009e031c131843f0ac90086005804f018e0084077826305ee0b2c125814f00460efc2b5839f06660c9410f40218016013c063826305ee00cc01082cb061a0cdc19883bf0552021a010c00b009e031c13182f7002a0b2c0a5803d00420e7c0b0808505521062010c317009e031c16583750a1e0aa408284190e0e08840588021008100ce005804f018e098c17b830b0016013c063800d002a0bf4057803701c201cc0a4400b8422002c01d8171081e00cc033c38f0aa501060c481be807700ec1e1800b04960304019838f02ee088c05a82130082055c2018161053e1692019c0330075018e2ce816f0add0146156810c808b06fc09d81ba807701141c7803b0aa1011e1c4817d0705011601d855280830d4c02c80048077092c00580c5081e05b410a851b02ae00ec08c80410286094419885a28083044409b809b054a0e6a01dc15d0245002e00583c1004500de09f81b680670f042b2400b801601bc108812700421734072807d00f2056c19a8033018603ec121845d08bd00ce2158433085a10a40468430801700dc078803702e2084406a804504260644005815b019a023c01d80410066011c2b5813903fe018c0e681de808f084c0d2811301e900ee01b817104220354022821502c60f1418180e3023500de01b8553071e154201bc21100a20b9c05c803700a20efc0ad806701d200ec0bb8047006601a4261403b81d200ea034c16501c203ca033c0cd006e01441df824b00ce0154010809f00e6072405c80e101de0b3413280aa80cf02e4059824b02b601041df84c302ae03cc057814706360d042a385890a8204a426a405180a200dc0bb808080a300dc11182e306aa020201dc3af076206fa01bc211006e05dc01d81b300a20ed42b240518076008403981b5006e05d402a801501c206c426481770496056c11085650606024c0dc8121024a02740a0403b806e00ec11082e6807700dc0bb81750236015400a81d901c500de125800b02b6088c10a80cd0426046401b8041096a00ec01080a1013e01cc03b871f01c206d4172805904d609840a983f9043a0b1c07f403b807603ca020c0d905c900ee20d8411015202140398291015900de00582ab0426085408c8223019a092c171803700421324050809f00e61c7c070803b07e60d440988379053e055c37286bb030a03da01dc4c9055601cc0da824b02b61c7c04f80a10426010408f8563012606e416381ab02b200ec03340418496056c38f807700e601d40cb806906f60c0c04982970372099c14c805101fe010405d81850d710146125815b01b60c540ca80c900a203b41c8833d0cf2074433b40ff835603fc0a0c65701da1a3a08fc11f035e0cb201bc22305c60d4c111803702370bfc125815b0aca0b1c18180c3096212a42598345091904061ba83c4806f106c18185648017002c0b880d5008a00dc078c1690aa1034612582c7095e030e06180f901da16c2061c63301e216e2033c15b00cd01160b8814106e6096a01bc00b042206440668055026e05c406a824b042a056c02280c301c60cc401b80f30ad60ed406d80bb027203440c081ad067e11fc25540d58042132404f81e0818702a4132828d0522074a022c00b042a08440c880cd00aa04dc08d8171078a0c0c1d980e3066201a408080d5042607fc1008045032d00f61df83108017002c01e81770aa1019e25280c30d1d00f601e83bf004500f6005817500aa00f4108806681eb0054071830f01e612e2033c17502da) (ReplayFast.packedGroup 5 0xefc00780070782115c1d580cf08a21c6c01484fc801b01bc03e807b00f210ec0038011088e081c0bf801a8013001421a823708a600042244005841e002400283bf0a09001610c800480170e742b3400589fe001427c83c50612146c172826f003900160368005001608ec040800b80120f1400282bf09fd0016002800987821412002c50509f213fc002830905ca024400f400580da0efc00c84ff06f20ed42b980230066001402f8009069e0d340bc8723014a0034005802705e613f416d84a1005e1432004c009002a00e200cc4ff005a0dbc1a7811706de122c1a7818d06ca086c1308018800b085c002402d80da04d4016400586f215cc1a7821b069a0184002402d89fe0de41da80330606056c2cc80b702c200b42cd403389fe0de41da8023061500a61988161006610bc01485a680670cc40ad815f0b2d008e1bc8023069900c61e0807d00f2013c025830707f2037a017c4f701d5006e018802f003616fa018c19f033206842e2402b80e20e92014c2490a01009e02c8318804709dc00fc26f0071002e00f8035004e002a010c04900de082a00fc02b0131005e00082130325000610780008017002c01a400180020f04011400b80ca01cc08e40018422002c02080370001003600f837c8003005c010800b00020a2c01482eb001a0c4c01881a7058e092c031403180420004005800d058e092c1898017051600a417b82eb00c50036000800b002e0084145802905d6092c163800d034e09b4031400d80160bdc1638001002e0084145802905d600341258051071e018a016c46708dd00a60b8803e801b0084080832d00020a6c0058565008e00b4130805d05610006000802904c200c4204800b05ee005c00682c7008a092c0e58062801b00a4005802d00420e0a000c02904c200c4204800b00421594147829104c20bdc00680130ad60d8c185818b028a02f4118805b01320004386810a8063002c0148021005a00c41c18033028a0644163824b02e2035416d8017025a04ac0c186e50b961a4c07c818e8067002c0108029005a09840188383002e072c125800b00a20e3c17b805480630dd401d4029801600a402b80668053002c0108031007a01a403b800d002a09e40d180cb07be064401483c50e1602fc0198133003e1014081807501f901de02383c4807b0084005803d00a20e3c03483b3034501a6018826680a30dec02b8552807b0dd401e837104f20d9c0d483de806300c41c7800b04c60142022c171028a03540224055858e018a018c263006200840ab824b05b600f414f819b0dc900c6010838304c600c4005805185ee1542023c37506c100f601d84090ac9)) (q (ReplayFast.packedGroup 3 0x14d41b785a0801f00141c8800e8023001400683c10a71003e0158211058d0036000823309c208d424a84db018a146a005c2d303390026281800109be00141198536800f13ec002800109ba08cc2974005841e0024003800500621152003c007097a0012003c0050976001403e807b0026114c19084550526002c0028009001e01bc03d800700860134010800c801f0044002800f08f6001419080490026001c0258379076a09c41d5821700fe09ec29180528023003c008847b000900461bc85e4801f11cc0024009841e0014004832100fa01ec003804d002211541df800f073a123c2fb802102fd003e002832108aa) (q (ReplayFast.packedGroup 2 0x135c03582450006001c20f842707d60de4006817309c500360fd815109f202fc262400b800a00342998005001a004400084d90702002429c800b001e0dac29a860b061214b2005c0050a62000426c8009087e059c0bd8097004a0b6c295848f002e002a007c005001a002400084d903fa14e42748205001e) (ReplayFast.packedGroup 1 0x30a0a000416e4003877e002400584ff0a0a000c1e084fc8007001427985050466)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11731 : (runProg 5 (evenMask 217) (s11731,get4 s11731 0) p11731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h58 h63 h64 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u58 Z3189 58) 62)
  have u30 := (R u62 (R u58 Z3190 58) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s11731 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1220,Z3738,Z6991⟩,⟨(R u71 Z328 71),(R Z1764 u100 100),Z4640,Z7440⟩,⟨Z574,Z2249,(R (R (R Z5359 u26 26) u36 36) u100 100),Z574⟩,⟨Z912,Z2761,(R Z5800 u60 60),Z912⟩⟩,⟨⟨(R u65 Z63 65),(R u89 Z1322 89),Z3882,Z7120⟩,⟨(R u71 Z367 71),Z1902,(R (R Z4789 u26 26) u42 42),Z7470⟩,⟨Z653,(R (R Z2347 u105 105) u125 125),(R (R (R Z5406 u26 26) u50 50) u60 60),Z653⟩,⟨(R u28 Z984 28),Z2888,(R u58 Z6525 58),(R u28 Z984 28)⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1554 32),Z4112,Z7204⟩,⟨Z480,(R u7 Z1996 7),(R Z4883 u50 50),Z7700⟩,⟨(R u71 Z740 71),Z2463,(R Z5492 u60 60),(R u71 Z740 71)⟩,⟨Z1023,(R u128 (R u126 Z3302 126) 128),Z6795,Z1023⟩⟩,⟨⟨Z293,(R u65 Z1689 65),Z4408,Z7271⟩,⟨Z540,(R Z2082 u100 100),(R (R (R Z5136 u36 36) u60 60) u100 100),Z7787⟩,⟨(R Z810 u96 96),(R (R Z2660 u113 113) u123 123),(R (R (R Z5691 u36 36) u60 60) u100 100),(R Z810 u96 96)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3575,Z6923,(R (R Z1128 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1232 u96 96),Z3763,Z7030⟩,⟨(R u71 Z332 71),(R Z1790 u36 36),Z4734,Z7454⟩,⟨Z590,Z2284,(R (R Z5367 u26 26) u50 50),Z590⟩,⟨Z947,(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z5821 u60 60),Z947⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1367 u25 25) u59 59),Z3976,Z7145⟩,⟨(R u65 Z415 65),Z1914,(R (R Z4801 u36 36) u100 100),Z7485⟩,⟨(R (R Z675 u30 30) u46 46),(R u63 Z2407 63),(R Z5429 u60 60),(R (R Z675 u30 30) u46 46)⟩,⟨Z1000,(R u128 Z2912 128),Z6731,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1600 u96 96),(R Z4168 u50 50),Z7241⟩,⟨Z484,(R u71 Z2018 71),Z4952,Z7705⟩,⟨(R u71 Z751 71),(R Z2502 u110 110),(R (R Z5660 u36 36) u100 100),(R u71 Z751 71)⟩,⟨Z1072,Z3372,Z6853,Z1072⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1735 u36 36) u50 50),(R (R Z4478 u36 36) u100 100),Z7296⟩,⟨Z547,(R (R Z2186 u105 105) u122 122),(R (R Z5210 u36 36) u100 100),Z7794⟩,⟨(R u89 (R u65 Z851 65) 89),Z2666,(R (R Z5699 u36 36) u100 100),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u7 Z1145 7),Z3613,Z6939,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u89 Z1268 89) 121),Z3830,Z7059⟩,⟨(R u7 Z338 7),Z1805,(R Z4745 u50 50),Z7459⟩,⟨Z599,(R Z2294 u100 100),(R Z5383 u26 26),Z599⟩,⟨Z966,(R u63 Z2830 63),(R Z5869 u60 60),Z966⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1392 u92 92) u123 123),Z4020,Z7191⟩,⟨(R u89 (R u65 Z430 65) 89),(R (R Z1971 u110 110) u118 118),(R (R Z4840 u36 36) u100 100),Z7536⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2448 u127 127),(R (R Z5447 u36 36) u100 100),(R (R Z703 u94 94) u110 110)⟩,⟨Z1008,(R u128 Z2924 128),Z6755,Z1008⟩⟩,⟨⟨Z247,(R (R Z1604 u96 96) u127 127),(R (R Z4276 u26 26) u42 42),Z7257⟩,⟨Z488,(R u71 Z2023 71),(R (R Z4995 u36 36) u100 100),Z7717⟩,⟨(R u32 Z774 32),(R (R Z2610 u113 113) u122 122),(R (R (R (R Z5666 u36 36) u42 42) u50 50) u100 100),(R u32 Z774 32)⟩,⟨Z1077,Z3386,Z6903,Z1077⟩⟩,⟨⟨(R u71 Z319 71),Z1755,(R (R (R Z4490 u36 36) u50 50) u100 100),Z7366⟩,⟨(R u28 Z554 28),Z2207,(R Z5310 u60 60),Z7812⟩,⟨Z901,Z2696,(R Z5779 u42 42),Z901⟩,⟨(R u71 Z1167 71),Z3642,Z6945,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 (R u89 Z1276 89) 121),Z3868,Z7075⟩,⟨(R u71 Z362 71),Z1871,Z4770,Z7464⟩,⟨Z649,(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z5399 u26 26),Z649⟩,⟨(R u28 Z972 28),(R Z2872 u127 127),(R u58 Z6341 58),(R u28 Z972 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z4076 u36 36) u100 100),Z7197⟩,⟨Z476,Z1977,(R (R (R Z4847 u36 36) u60 60) u100 100),Z7657⟩,⟨(R u7 Z722 7),(R Z2453 u127 127),(R (R (R Z5452 u36 36) u60 60) u100 100),(R u7 Z722 7)⟩,⟨(R Z1018 u92 92),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6784,(R Z1018 u92 92)⟩⟩,⟨⟨Z270,(R u32 (R u28 Z1623 28) 32),(R (R Z4322 u36 36) u100 100),Z7263⟩,⟨Z514,(R Z2055 u36 36),(R (R Z5090 u36 36) u100 100),Z7769⟩,⟨Z795,Z2645,(R (R (R Z5678 u36 36) u60 60) u100 100),Z795⟩,⟨Z1114,Z3430,Z6910,Z1114⟩⟩,⟨⟨(R u71 Z324 71),(R Z1759 u100 100),(R (R (R Z4506 u36 36) u60 60) u100 100),Z7433⟩,⟨(R u28 Z563 28),(R (R Z2238 u105 105) u123 123),(R (R (R (R Z5353 u26 26) u36 36) u42 42) u100 100),Z7831⟩,⟨Z906,Z2707,Z5793,Z906⟩,⟨(R u71 Z1174 71),Z3651,Z6984,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1221,Z3739,Z7006⟩,⟨(R u71 Z329 71),(R Z1787 u36 36),(R Z4644 u60 60),Z7441⟩,⟨Z581,Z2271,(R (R (R Z5360 u26 26) u36 36) u100 100),Z581⟩,⟨Z914,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z5804 u50 50),Z914⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1340 u92 92) u94 94) u122 122),Z3883,Z7121⟩,⟨(R u71 Z370 71),Z1903,(R Z4792 u26 26),Z7473⟩,⟨Z654,Z2401,(R Z5409 u26 26),Z654⟩,⟨(R u28 Z987 28),Z2897,(R u58 Z6589 58),(R u28 Z987 28)⟩⟩,⟨⟨(R Z190 u100 100),(R u63 (R u32 Z1557 32) 63),(R Z4116 u60 60),Z7227⟩,⟨Z481,(R u71 Z2010 71),(R (R Z4892 u50 50) u60 60),Z7701⟩,⟨(R u71 Z742 71),Z2472,(R Z5496 u50 50),(R u71 Z742 71)⟩,⟨Z1032,(R u128 (R u126 Z3304 126) 128),Z6801,Z1032⟩⟩,⟨⟨Z295,(R u65 Z1692 65),(R Z4416 u60 60),Z7277⟩,⟨Z543,Z2177,(R (R (R Z5196 u26 26) u36 36) u100 100),Z7788⟩,⟨(R u65 Z840 65),(R (R Z2661 u113 113) u123 123),(R (R (R Z5695 u36 36) u50 50) u100 100),(R u65 Z840 65)⟩,⟨(R u7 Z1132 7),Z3589,Z6935,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1233 u96 96),Z3806,Z7038⟩,⟨(R u71 Z333 71),Z1791,(R Z4735 u26 26),Z7456⟩,⟨(R Z593 u92 92),(R Z2290 u100 100),(R (R (R Z5376 u26 26) u42 42) u50 50),(R Z593 u92 92)⟩,⟨Z950,(R (R Z2771 u113 113) u125 125),(R Z5825 u50 50),Z950⟩⟩,⟨⟨(R u65 Z69 65),(R u89 Z1378 89),Z3992,Z7153⟩,⟨(R u65 Z418 65),Z1920,Z4806,Z7490⟩,⟨Z689,(R u63 Z2413 63),(R (R Z5443 u36 36) u100 100),Z689⟩,⟨Z1002,(R u128 Z2913 128),Z6733,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1601 u96 96) u127 127),(R (R Z4208 u36 36) u100 100),Z7243⟩,⟨Z485,(R u71 Z2019 71),(R Z4964 u60 60),Z7708⟩,⟨Z754,Z2602,(R (R (R Z5661 u36 36) u60 60) u100 100),Z754⟩,⟨Z1074,Z3373,Z6855,Z1074⟩⟩,⟨⟨(R u7 Z316 7),Z1743,(R (R Z4484 u36 36) u100 100),Z7298⟩,⟨(R u28 Z549 28),(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z5266 u60 60),Z7795⟩,⟨(R u89 (R u65 Z854 65) 89),Z2673,(R (R Z5702 u36 36) u100 100),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u7 Z1149 7),Z3619,Z6941,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u89 Z1270 89) 121),Z3854,Z7071⟩,⟨(R u7 Z343 7),(R Z1813 u100 100),(R Z4749 u60 60),Z7460⟩,⟨Z609,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z5384 u26 26) u50 50),Z609⟩,⟨Z967,(R u63 Z2836 63),(R u58 Z6029 58),Z967⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 (R u28 Z1399 28) 32),Z4024,Z7193⟩,⟨Z440,(R (R Z1974 u110 110) u118 118),(R (R Z4842 u36 36) u100 100),Z7602⟩,⟨(R (R Z704 u94 94) u110 110),(R Z2450 u127 127),(R (R (R Z5448 u36 36) u50 50) u100 100),(R (R Z704 u94 94) u110 110)⟩,⟨Z1012,(R u128 Z3114 128),Z6759,Z1012⟩⟩,⟨⟨Z267,(R u32 (R u28 Z1611 28) 32),(R (R Z4292 u26 26) u50 50),Z7258⟩,⟨Z490,Z2044,(R Z5036 u50 50),Z7723⟩,⟨(R u32 Z777 32),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R (R Z5670 u36 36) u42 42) u60 60) u100 100),(R u32 Z777 32)⟩,⟨Z1079,Z3422,Z6905,Z1079⟩⟩,⟨⟨(R u71 Z320 71),Z1756,(R (R (R Z4492 u36 36) u50 50) u100 100),Z7367⟩,⟨(R u28 Z556 28),Z2222,(R (R (R Z5315 u26 26) u36 36) u100 100),Z7823⟩,⟨Z903,Z2699,(R Z5780 u42 42),Z903⟩,⟨(R u71 Z1169 71),Z3644,Z6950,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 (R u89 Z1277 89) 121),Z3875,Z7077⟩,⟨(R u71 Z363 71),Z1879,Z4776,Z7465⟩,⟨Z650,(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z5400 u26 26),Z650⟩,⟨(R u28 Z975 28),(R Z2873 u127 127),(R u58 Z6345 58),(R u28 Z975 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1470 u25 25) u30 30) u61 61),Z4092,Z7198⟩,⟨Z477,(R u7 Z1984 7),Z4868,Z7659⟩,⟨(R u7 Z723 7),Z2454,Z5478,(R u7 Z723 7)⟩,⟨(R Z1020 u92 92),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6789,(R Z1020 u92 92)⟩⟩,⟨⟨Z287,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z4376 u36 36) u100 100),Z7264⟩,⟨Z515,(R Z2077 u100 100),(R (R (R Z5128 u36 36) u42 42) u100 100),Z7777⟩,⟨(R Z807 u96 96),Z2646,(R (R Z5680 u36 36) u100 100),(R Z807 u96 96)⟩,⟨(R (R Z1124 u94 94) u118 118),Z3451,Z6912,(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z325 71),(R Z1760 u100 100),(R (R (R Z4508 u36 36) u60 60) u100 100),Z7435⟩,⟨(R u28 Z565 28),(R (R Z2239 u105 105) u123 123),(R (R (R Z5354 u26 26) u36 36) u100 100),Z7843⟩,⟨Z908,(R Z2713 u100 100),(R Z5794 u60 60),Z908⟩,⟨(R u32 Z1197 32),Z3689,Z6985,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1230 u96 96),Z3759,Z7017⟩,⟨(R u71 Z330 71),(R Z1788 u36 36),Z4660,Z7443⟩,⟨Z585,Z2272,(R (R (R (R Z5361 u26 26) u36 36) u60 60) u100 100),Z585⟩,⟨Z916,(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z5817 u50 50),Z916⟩⟩,⟨⟨(R u65 Z65 65),Z1341,Z3885,Z7123⟩,⟨Z387,Z1908,(R (R Z4793 u26 26) u50 50),Z7479⟩,⟨Z657,Z2402,(R (R Z5419 u36 36) u100 100),Z657⟩,⟨(R u28 Z990 28),(R (R Z2900 u54 54) u64 64),(R u58 Z6597 58),(R u28 Z990 28)⟩⟩,⟨⟨(R Z191 u100 100),(R u63 (R u32 Z1560 32) 63),(R (R Z4142 u36 36) u100 100),Z7239⟩,⟨Z482,(R u71 Z2013 71),(R (R (R Z4940 u26 26) u36 36) u100 100),Z7702⟩,⟨(R u71 Z746 71),(R (R Z2477 u46 46) u64 64),(R (R Z5545 u42 42) u50 50),(R u71 Z746 71)⟩,⟨Z1058,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z6807,Z1058⟩⟩,⟨⟨Z296,(R u65 Z1698 65),(R (R Z4472 u36 36) u100 100),Z7286⟩,⟨Z545,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R Z5202 u26 26) u50 50),Z7790⟩,⟨(R u89 (R u65 Z845 65) 89),(R (R Z2663 u113 113) u123 123),(R (R (R (R Z5696 u36 36) u50 50) u60 60) u100 100),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u7 Z1137 7),Z3591,Z6937,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1234 u96 96),Z3823,Z7042⟩,⟨Z334,Z1802,(R (R Z4739 u36 36) u100 100),Z7457⟩,⟨(R Z596 u92 92),Z2291,(R (R Z5379 u26 26) u42 42),(R Z596 u92 92)⟩,⟨Z952,Z2825,(R Z5864 u60 60),Z952⟩⟩,⟨⟨(R u65 Z70 65),(R u89 Z1381 89),Z3996,Z7157⟩,⟨(R u89 (R u65 Z421 65) 89),Z1923,(R (R Z4838 u36 36) u100 100),Z7496⟩,⟨(R (R Z701 u94 94) u110 110),Z2438,(R (R (R Z5444 u36 36) u42 42) u100 100),(R (R Z701 u94 94) u110 110)⟩,⟨Z1003,Z2914,Z6743,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1602 u96 96) u127 127),(R (R (R Z4266 u26 26) u36 36) u100 100),Z7244⟩,⟨Z486,(R u71 Z2021 71),(R (R Z4967 u36 36) u100 100),Z7713⟩,⟨Z758,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z5663 u36 36) u42 42) u100 100),Z758⟩,⟨Z1075,Z3382,Z6892,Z1075⟩⟩,⟨⟨(R u7 Z317 7),Z1744,(R (R Z4485 u36 36) u100 100),Z7334⟩,⟨(R u28 Z552 28),Z2196,(R (R Z5271 u42 42) u50 50),Z7802⟩,⟨Z892,Z2693,(R (R (R Z5705 u36 36) u60 60) u100 100),Z892⟩,⟨(R u71 Z1161 71),Z3620,Z6942,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u89 Z1271 89) 121),Z3861,Z7073⟩,⟨(R u7 Z344 7),(R Z1814 u100 100),(R (R Z4756 u36 36) u100 100),Z7461⟩,⟨Z635,(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z5390 u26 26),Z635⟩,⟨Z968,Z2863,(R u58 Z6257 58),Z968⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 (R u28 Z1400 28) 32),(R Z4028 u50 50),Z7194⟩,⟨Z469,(R (R Z1975 u110 110) u118 118),(R (R (R Z4843 u36 36) u50 50) u100 100),Z7627⟩,⟨(R u7 Z710 7),(R Z2451 u127 127),(R (R Z5449 u36 36) u100 100),(R u7 Z710 7)⟩,⟨Z1015,(R (R (R Z3121 u92 92) u122 122) u123 123),Z6760,Z1015⟩⟩,⟨⟨Z268,(R u32 (R u28 Z1612 28) 32),(R (R Z4308 u26 26) u60 60),Z7260⟩,⟨Z491,(R Z2052 u36 36),(R Z5040 u60 60),Z7726⟩,⟨Z780,(R (R Z2612 u118 118) u122 122),(R (R Z5672 u36 36) u100 100),Z780⟩,⟨Z1082,Z3425,Z6906,Z1082⟩⟩,⟨⟨(R u71 Z321 71),Z1757,(R (R Z4500 u36 36) u100 100),Z7369⟩,⟨(R u28 Z558 28),Z2224,(R (R Z5321 u26 26) u50 50),Z7826⟩,⟨Z904,Z2701,(R Z5783 u42 42),Z904⟩,⟨(R u71 Z1171 71),Z3645,Z6976,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u89 Z1279 89) 121),Z3880,Z7081⟩,⟨(R u71 Z365 71),Z1898,Z4777,Z7467⟩,⟨Z651,(R (R Z2345 u110 110) u125 125),(R (R Z5404 u26 26) u50 50),Z651⟩,⟨(R u28 Z978 28),(R Z2875 u127 127),(R u58 Z6457 58),(R u28 Z978 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1497 u94 94) u125 125),Z4096,Z7199⟩,⟨Z478,(R u7 Z1987 7),Z4869,Z7672⟩,⟨(R u71 Z733 71),Z2459,Z5485,(R u71 Z733 71)⟩,⟨(R Z1021 u92 92),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6790,(R Z1021 u92 92)⟩⟩,⟨⟨Z288,Z1659,Z4392,Z7265⟩,⟨Z518,(R Z2078 u100 100),(R (R Z5129 u36 36) u100 100),Z7778⟩,⟨(R Z808 u96 96),Z2649,(R (R (R Z5681 u36 36) u50 50) u100 100),(R Z808 u96 96)⟩,⟨(R (R Z1126 u94 94) u118 118),Z3469,Z6916,(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R Z1761 u100 100),Z4624,Z7436⟩,⟨(R u28 Z566 28),(R (R Z2241 u105 105) u123 123),(R (R (R Z5356 u26 26) u36 36) u100 100),Z7845⟩,⟨Z909,Z2735,(R Z5796 u50 50),Z909⟩,⟨(R u32 Z1200 32),Z3691,Z6987,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1231,Z3762,Z7021⟩,⟨(R u71 Z331 71),(R Z1789 u36 36),(R Z4723 u60 60),Z7453⟩,⟨Z587,Z2278,(R Z5366 u26 26),Z587⟩,⟨Z917,(R (R Z2769 u118 118) u125 125),Z5820,Z917⟩⟩,⟨⟨(R u65 Z67 65),(R u28 Z1349 28),Z3886,Z7127⟩,⟨(R u1 Z389 1),Z1909,Z4799,Z7482⟩,⟨Z663,(R u63 Z2404 63),Z5426,Z663⟩,⟨Z999,(R u128 Z2909 128),(R u58 Z6705 58),Z999⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u63 Z1566 63),(R (R Z4144 u36 36) u100 100),Z7240⟩,⟨Z483,(R u71 Z2016 71),(R Z4945 u26 26),Z7704⟩,⟨(R u71 Z749 71),Z2487,(R Z5570 u60 60),(R u71 Z749 71)⟩,⟨Z1070,Z3351,Z6813,Z1070⟩⟩,⟨⟨Z298,(R (R Z1706 u105 105) u113 113),(R (R (R Z4474 u36 36) u42 42) u100 100),Z7287⟩,⟨Z546,(R (R (R Z2185 u105 105) u110 110) u122 122),Z5208,Z7791⟩,⟨(R u65 Z849 65),(R (R Z2665 u113 113) u123 123),(R (R Z5698 u36 36) u100 100),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),Z3596,Z6938,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u89 Z1265 89) 121),Z3826,Z7048⟩,⟨(R u7 Z336 7),Z1803,Z4742,Z7458⟩,⟨(R Z597 u92 92),(R Z2293 u100 100),(R Z5382 u26 26),(R Z597 u92 92)⟩,⟨Z964,(R u63 Z2827 63),(R Z5866 u60 60),Z964⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R (R Z4002 u36 36) u100 100),Z7166⟩,⟨(R u65 Z424 65),Z1937,(R (R (R Z4839 u36 36) u42 42) u100 100),Z7513⟩,⟨(R (R Z702 u94 94) u110 110),Z2440,(R (R Z5445 u36 36) u100 100),(R (R Z702 u94 94) u110 110)⟩,⟨Z1006,(R u128 Z2921 128),Z6749,Z1006⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1603 u96 96) u127 127),(R (R (R Z4268 u26 26) u36 36) u100 100),Z7247⟩,⟨Z487,(R u71 Z2022 71),(R (R Z4994 u36 36) u100 100),Z7714⟩,⟨(R u32 Z770 32),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z5665 u36 36) u42 42) u100 100),(R u32 Z770 32)⟩,⟨Z1076,Z3385,Z6902,Z1076⟩⟩,⟨⟨(R u71 Z318 71),Z1746,(R (R Z4486 u36 36) u100 100),Z7364⟩,⟨Z553,Z2198,(R Z5296 u60 60),Z7811⟩,⟨Z894,Z2694,(R (R Z5775 u42 42) u50 50),Z894⟩,⟨(R u71 Z1165 71),Z3632,Z6943,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u89 Z1274 89) 121),Z3866,Z7074⟩,⟨(R u71 Z361 71),(R Z1816 u100 100),Z4769,Z7463⟩,⟨Z646,Z2336,(R (R Z5391 u26 26) u50 50),Z646⟩,⟨Z969,Z2864,(R u58 Z6337 58),Z969⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 (R u28 Z1411 28) 32),Z4068,Z7195⟩,⟨Z470,(R (R Z1976 u110 110) u118 118),(R (R Z4846 u36 36) u100 100),Z7636⟩,⟨(R u7 Z713 7),(R Z2452 u127 127),(R (R Z5451 u36 36) u100 100),(R u7 Z713 7)⟩,⟨(R Z1017 u92 92),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6761,(R Z1017 u92 92)⟩⟩,⟨⟨Z269,(R u32 Z1614 32),Z4316,Z7262⟩,⟨Z493,(R Z2053 u36 36),(R (R (R Z5076 u26 26) u36 36) u100 100),Z7729⟩,⟨Z785,Z2613,(R (R Z5673 u36 36) u100 100),Z785⟩,⟨Z1088,Z3427,Z6909,Z1088⟩⟩,⟨⟨(R u71 Z322 71),Z1758,(R (R Z4501 u36 36) u100 100),Z7410⟩,⟨(R u28 Z560 28),(R (R Z2236 u105 105) u123 123),(R (R (R Z5352 u26 26) u36 36) u100 100),Z7829⟩,⟨Z905,Z2705,(R Z5790 u50 50),Z905⟩,⟨(R u71 Z1172 71),Z3647,Z6983,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 (R u89 Z1280 89) 121),Z3881,Z7119⟩,⟨(R u71 Z366 71),Z1899,(R (R (R Z4787 u26 26) u36 36) u100 100),Z7469⟩,⟨Z652,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z5405 u26 26) u50 50),Z652⟩,⟨(R u28 Z981 28),(R Z2876 u127 127),(R u58 Z6521 58),(R u28 Z981 28)⟩⟩,⟨⟨(R Z166 u36 36),Z1553,Z4108,Z7203⟩,⟨Z479,(R u7 Z1995 7),Z4876,Z7698⟩,⟨(R u71 Z736 71),Z2461,Z5491,(R u71 Z736 71)⟩,⟨(R Z1022 u92 92),(R u128 (R u126 Z3301 126) 128),Z6793,(R Z1022 u92 92)⟩⟩,⟨⟨Z291,(R u1 Z1663 1),Z4396,Z7267⟩,⟨Z529,(R Z2081 u100 100),(R (R Z5135 u36 36) u100 100),Z7779⟩,⟨(R Z809 u96 96),Z2658,(R (R (R Z5687 u36 36) u50 50) u100 100),(R Z809 u96 96)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3470,Z6920,(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1762 u100 100),Z4636,Z7437⟩,⟨Z573,Z2242,(R (R (R (R Z5357 u26 26) u36 36) u50 50) u100 100),Z573⟩,⟨Z911,(R (R (R Z2740 u49 49) u54 54) u61 61),Z5799,Z911⟩,⟨Z1209,Z3735,Z6988,Z1209⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11731 ok11731)
