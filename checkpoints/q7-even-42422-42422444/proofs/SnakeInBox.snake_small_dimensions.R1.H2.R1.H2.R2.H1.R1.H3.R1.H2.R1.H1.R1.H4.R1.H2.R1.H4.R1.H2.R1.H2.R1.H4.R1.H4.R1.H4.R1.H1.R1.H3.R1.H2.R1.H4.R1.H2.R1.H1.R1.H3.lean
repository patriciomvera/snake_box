import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s19780 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119853479051304) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 7305793433487435923464) (lf 11074289796) (lf 11074289796)) (lf 7449747535) (lf 3375405)) (node (node (lf 112710479093893) (lf 112158239719476) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 1071939182068695062) (lf 7449600047) (lf 7449600047)) (lf 66526426882133) (lf 3457381)) (node (node (lf 5704687637) (lf 1008918473160097856) (lf 5704687637) (lf 5704687637)) (lf 8120705081) (lf 6913024035) (lf 9328836672)) (node (node (lf 88521223397525) (lf 1053965465221333078) (lf 88521223397525) (lf 88521223397525)) (lf 13758931077) (lf 1693419988264353848) (lf 85769960554524))) (node (node (node (lf 1597587) (lf 1144008871808237612) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8781316788803793485836) (lf 22542605918217) (lf 22542605918217)) (lf 16040845519) (lf 3522875)) (node (node (lf 1187975) (lf 128649974825012) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 936836688792453152) (lf 11879686289) (lf 11879686289)) (lf 1558297154224209946) (lf 3482023)) (node (node (lf 819742003734659206) (lf 6711590976) (lf 819742003734659206) (lf 819742003734659206)) (lf 1532061) (lf 131407411962059) (lf 139646432968715)) (node (node (lf 10805829787) (lf 123153356210272) (lf 10805829787) (lf 10805829787)) (lf 1630345) (lf 1040449) (lf 1008892086491807772))) (node (node (node (lf 13221601413) (lf 954857685714108460) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 693635710233821204) (lf 129205167038635) (lf 129205167038635)) (lf 15101206673) (lf 3244363)) (node (node (lf 5435957261) (lf 918834387595395126) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 936838887815708708) (lf 34638441930791) (lf 34638441930791)) (lf 105784551419033653416149022) (lf 3219847)) (node (node (lf 5973155861) (lf 6845923392) (lf 5973155861) (lf 5973155861)) (lf 140200551833759) (lf 17114718383) (lf 1008892084880736284)) (node (node (lf 53330676293661) (lf 7969660047360073564168) (lf 53330676293661) (lf 53330676293661)) (lf 99740291233317385788735498) (lf 3178765) (lf 4295393320))) (node (node (node (lf 106507) (lf 100059853537332) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 7305793440084505690132) (lf 95119232770189) (lf 95119232770189)) (lf 1531272257522401300) (lf 3408215)) (node (node (lf 14027202705) (lf 1008908577555349562) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558581) (lf 999890383050047526) (lf 35737953558581) (lf 35737953558581)) (lf 6510288977) (lf 9328656436)) (node (node (lf 120409073901723) (lf 1053954471044661324) (lf 120409073901723) (lf 120409073901723)) (lf 13356277955) (lf 2023635) (lf 85769960456220)) (node (node (lf 12013838499) (lf 7305649318299359805448) (lf 12013838499) (lf 12013838499)) (lf 44535388921869) (lf 3277083) (lf 116553870213160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152148201512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 6051198665889813790732) (lf 56628540153895) (lf 56628540153895)) (lf 6375989319) (lf 3375413)) (node (node (lf 7526974222789667537028) (lf 1053958868151468084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 7453277323980437848090) (lf 16040468655) (lf 16040468655)) (lf 8120901719) (lf 3408231)) (node (node (lf 85771907383428) (lf 112158239719488) (lf 85771907383428) (lf 85771907383428)) (lf 1414164371814629418) (lf 195719848542276) (lf 123151745286155)) (node (node (lf 10805813389) (lf 139646433263702) (lf 10805813389) (lf 10805813389)) (lf 12027664488512300269574) (lf 69826438225983) (lf 9371864809538799108124))) (node (node (node (lf 872488965) (lf 837764092986343468) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 720652909951582220) (lf 31339370061861) (lf 31339370061861)) (lf 14027448525) (lf 3547567)) (node (node (lf 1302667) (lf 139646433427508) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 747687701855387684) (lf 3959857203) (lf 3959857203)) (lf 122610245001371) (lf 3473779)) (node (node (lf 5972877333) (lf 139646433148992) (lf 5972877333) (lf 5972877333)) (lf 35738356244535) (lf 130857656139946) (lf 9060679766)) (node (node (lf 10671579287) (lf 128650914381924) (lf 10671579287) (lf 10671579287)) (lf 14564237449) (lf 3162371) (lf 1144000075715608604))) (node (node (node (lf 73735) (lf 94566053756972) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 738671706507608084) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6107619411) (lf 3490125)) (node (node (lf 3288604689) (lf 100063611895862) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8191237164420267802660) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862815) (lf 85769960259595)) (node (node (lf 5973155849) (lf 128649974825024) (lf 5973155849) (lf 5973155849)) (lf 1144019321196232862) (lf 1958097) (lf 774704902110019612)) (node (node (lf 88521290514576) (lf 7969669054559328321544) (lf 88521290514576) (lf 88521290514576)) (lf 120410282221763) (lf 3162383) (lf 6711312424))) (node (node (node (lf 1155211) (lf 102261292744756) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 7231844335302459260950) (lf 11611185293) (lf 11611185293)) (lf 119311307415701) (lf 3391835)) (node (node (lf 10403094675) (lf 1144016568389730362) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 972881979022753848) (lf 4362543159) (lf 4362543159)) (lf 123710025113761) (lf 100064618348598)) (node (node (lf 8043618172539944263818) (lf 116556286312532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 13624729795) (lf 1728691) (lf 819740902141902876)) (node (node (lf 15235080355) (lf 747672308692598792) (lf 15235080355) (lf 15235080355)) (lf 114912724082885) (lf 3490077) (lf 6711410728)))) (node (node (node (node (lf 1335429) (lf 8053899304) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 666609714423037964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027448519) (lf 3506485)) (node (node (lf 253969) (lf 6711590964) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 7969732118148251156512) (lf 12819226791) (lf 12819226791)) (lf 8120967257) (lf 3457387)) (node (node (lf 954848892909928580) (lf 1008922871206674496) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819325083) (lf 195719848296484) (lf 9060532288)) (node (node (lf 2214846491) (lf 139646433427542) (lf 2214846491) (lf 2214846491)) (lf 13893165251) (lf 140203773386943) (lf 9371900838335818137628))) (node (node (node (lf 2483134469) (lf 1008900880973955116) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 891789696731381772) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1712333) (lf 3342661)) (node (node (lf 1433759) (lf 954863182198341686) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 7969741127546529169444) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 3375481)) (node (node (lf 3825393673) (lf 1053962166686400576) (lf 3825393673) (lf 3825393673)) (lf 96114251527134608856825886) (lf 1957999) (lf 123154362990688)) (node (node (lf 14966579351) (lf 139646433427558) (lf 14966579351) (lf 14966579351)) (lf 1712265) (lf 3318163) (lf 9371999917527620468764))) (node (node (node (lf 1122439) (lf 1008900881376870444) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 747678905762365460) (lf 26941055131661) (lf 26941055131661)) (lf 14698569923) (lf 3244369)) (node (node (lf 10805715085) (lf 100063612010550) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 7305703377987562766374) (lf 135802505322663) (lf 135802505322663)) (lf 1008928926708908190) (lf 8053391371)) (node (node (lf 50031738740763) (lf 1144042956669141056) (lf 50031738740763) (lf 50031738740763)) (lf 35738356162593) (lf 974947) (lf 8633850931400998748188)) (node (node (lf 123156108132496) (lf 6493974564656153624584) (lf 123156108132496) (lf 123156108132496)) (lf 129207314768067) (lf 3293455) (lf 100059853537320))) (node (node (node (lf 1155085) (lf 119852807749684) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 738672806019235862) (lf 3288719399) (lf 3288719399)) (lf 118761551593620) (lf 3539291)) (node (node (lf 12013723795) (lf 102262635151418) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 972886377069330488) (lf 35737953542185) (lf 35737953542185)) (lf 123709957996704) (lf 102263641604154)) (node (node (lf 18143888236565) (lf 1008922872817385556) (lf 18143888236565) (lf 18143888236565)) (lf 15235375299) (lf 8121147495) (lf 837755300651417628)) (node (node (lf 1351717) (lf 7305703361494888349704) (lf 1351717) (lf 1351717)) (lf 936861435992506508) (lf 3211559) (lf 139646432968744)))) (node (node (node (node (lf 1597575) (lf 954857684640104492) (lf 1597575) (lf 1597575)) (node (lf 100067236438150) (lf 7453151215494289850380) (lf 100067236438150) (lf 100067236438150)) (lf 14966972619) (lf 3359035)) (node (node (lf 385055) (lf 123153356161076) (lf 385055) (lf 385055)) (node (lf 26941189365801) (lf 7453250305681208459296) (lf 26941189365801) (lf 26941189365801)) (lf 52232909840411) (lf 3260783)) (node (node (lf 819742003734659206) (lf 116556286296128) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015911276699) (lf 61030076604459) (lf 9060679744)) (node (node (lf 4228112411) (lf 119854821326938) (lf 4228112411) (lf 4228112411)) (lf 13356277897) (lf 140203706269886) (lf 85769960734748))) (node (node (node (lf 10000343173) (lf 94566053576748) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 7674737324360576057356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027432081) (lf 3293511)) (node (node (lf 1187857) (lf 100062403756086) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 7453277329477995986980) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 69825498701855) (lf 3473785)) (node (node (lf 3825475605) (lf 123152148201536) (lf 3825475605) (lf 3825475605)) (lf 140200551866551) (lf 17114718443) (lf 9329115238)) (node (node (lf 53328528793629) (lf 5903624711100845686792) (lf 53328528793629) (lf 53328528793629)) (lf 58829979623499) (lf 3383707) (lf 1008900880973791272))) (node (node (node (lf 1122313) (lf 94566053888044) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 972858889278521364) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 48933972254741) (lf 3424597)) (node (node (lf 11879456905) (lf 918836583665762362) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161174) (lf 891803990382542886) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843297) (lf 94566053412875)) (node (node (lf 85232590957989897410068490) (lf 1008918474770874444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1597507) (lf 811059) (lf 85767678754844)) (node (node (lf 2885984291) (lf 8191075019440519381000) (lf 2885984291) (lf 2885984291)) (lf 8634058123378647646346) (lf 3408153) (lf 954865381221548072))) (node (node (node (lf 81000834017453136398098442) (lf 128649974513716) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 792716001547780118) (lf 4228243499) (lf 4228243499)) (lf 52232641372183) (lf 3514795)) (node (node (lf 1220629) (lf 102262635282490) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 7674737355146901635140) (lf 66524279119913) (lf 66524279119913)) (lf 6913040483) (lf 102263910498362)) (node (node (lf 1279039888305635348) (lf 116556286443604) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 11953940561512599404548) (lf 7986798679) (lf 1008892084880932892)) (node (node (lf 55528894341157) (lf 891787497708126216) (lf 55528894341157) (lf 55528894341157)) (lf 1695823) (lf 3408169) (lf 1053958868151468072))))) (node (node (node (node (node (lf 548869) (lf 1053962166686400552) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 5534689831825006821388) (lf 94569074278532) (lf 94569074278532)) (lf 5302214727) (lf 3457325)) (node (node (lf 112711552835717) (lf 1144026463994478644) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 720660606532976666) (lf 11879702699) (lf 11879702699)) (lf 5973401685) (lf 3506533)) (node (node (lf 29139004465157) (lf 112156897542208) (lf 29139004465157) (lf 29139004465157)) (lf 8120639529) (lf 15772442819) (lf 119856096297024)) (node (node (lf 10805813403) (lf 123153356161110) (lf 10805813403) (lf 10805813403)) (lf 14295801989) (lf 2089087) (lf 1144000075715313692))) (node (node (node (lf 1597603) (lf 819749694476828716) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 675616913677795340) (lf 31339370061863) (lf 31339370061863)) (lf 12396644407632502292496) (lf 3211583)) (node (node (lf 1302673) (lf 8053899316) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 972865486348288032) (lf 97318457409680) (lf 97318457409680)) (lf 1558295504352788506) (lf 3359091)) (node (node (lf 2214780949) (lf 6845808704) (lf 2214780949) (lf 2214780949)) (lf 1417373) (lf 131407411962027) (lf 139647305891904)) (node (node (lf 10805829783) (lf 1053965466160939104) (lf 10805829783) (lf 10805829783)) (lf 1712325) (lf 991329) (lf 85768752889884))) (node (node (node (lf 11074183301) (lf 8634031084182186917932) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 720657307998093332) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 3260747)) (node (node (lf 2214731785) (lf 8634031089679745056822) (lf 2214731785) (lf 2214731785)) (node (lf 34638441930775) (lf 972867685371543588) (lf 34638441930775) (lf 34638441930775)) (lf 105785658228184424664121374) (lf 3416479)) (node (node (lf 3825475593) (lf 128649974808640) (lf 3825475593) (lf 3825475593)) (lf 860289795624386718) (lf 140203773485263) (lf 85768752398364)) (node (node (lf 6510092321) (lf 5903633718300100444168) (lf 6510092321) (lf 6510092321)) (lf 113813212455107) (lf 3195149) (lf 116553870114856))) (node (node (node (lf 221195) (lf 100062269456436) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 8191237155624174780436) (lf 11611234445) (lf 11611234445)) (lf 119311307530437) (lf 3424599)) (node (node (lf 1204243) (lf 102261292793914) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 1071947978161717286) (lf 31339772813353) (lf 31339772813353)) (lf 53332287299617) (lf 9060679732)) (node (node (lf 120409073868947) (lf 9371999943915899535436) (lf 120409073868947) (lf 120409073868947)) (lf 13624713411) (lf 2023603) (lf 1144000075715215388)) (node (node (lf 15235063971) (lf 7453223270889304653832) (lf 15235063971) (lf 15235063971)) (lf 42336231399437) (lf 3326235) (lf 5771886632)))) (node (node (node (node (lf 1106053) (lf 123153356161064) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 6124985642184786214924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449731143) (lf 3391797)) (node (node (lf 7527046280383705464964) (lf 116556286296116) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 6125057710773940551712) (lf 11745452199) (lf 11745452199)) (lf 66526963769429) (lf 3359083)) (node (node (lf 954848892909928580) (lf 1144026463994478656) (lf 954848892909928580) (lf 954848892909928580)) (lf 1414164371814629402) (lf 195719848542244) (lf 9060515904)) (node (node (lf 10537312397) (lf 8053899350) (lf 10537312397) (lf 10537312397)) (lf 12027736546106338197510) (lf 140204310388959) (lf 954848889621086236))) (node (node (node (lf 2483101701) (lf 918828887084367916) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 738667308461096972) (lf 26940786647049) (lf 26940786647049)) (lf 14027448525) (lf 3178821)) (node (node (lf 1433739) (lf 8264979114614571089974) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7010510435711887654948) (lf 3959873587) (lf 3959873587)) (lf 122060489244874) (lf 3506547)) (node (node (lf 2214780937) (lf 1008926169741606976) (lf 2214780937) (lf 2214780937)) (lf 69823350956091) (lf 130857655943338) (lf 8053768203)) (node (node (lf 12819095707) (lf 1144042956669141092) (lf 12819095707) (lf 12819095707)) (lf 1613961) (lf 3187075) (lf 1053928081826037788))) (node (node (node (lf 188423) (lf 1144008871808516140) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 7010501419716539875348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698586323) (lf 3539277)) (node (node (lf 5436088337) (lf 981884781036519478) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 765703199876530214) (lf 65425170161703) (lf 65425170161703)) (lf 140202699612367) (lf 9060220968)) (node (node (lf 10330573028833030750228) (lf 8053899328) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 1144019320927797406) (lf 1958065) (lf 8264916049926136627228)) (node (node (lf 1008894837821505680) (lf 8191029983444245594120) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 129206375243971) (lf 3211535) (lf 8053489704))) (node (node (node (lf 1269899) (lf 112155286831156) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 7969714098252183502870) (lf 792728653582860428) (lf 792728653582860428)) (lf 118761551708356) (lf 3440987)) (node (node (lf 12013707411) (lf 7822338323837052616762) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 909834881834975288) (lf 66524816023607) (lf 66524816023607)) (lf 123709622460577) (lf 100059853537291)) (node (node (lf 8043618171440365453450) (lf 1144030862041071700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14161600707) (lf 135255098540210) (lf 837755296893321244)) (node (node (lf 12013887651) (lf 7305658325498614562824) (lf 12013887651) (lf 12013887651)) (lf 114912724082829) (lf 3522845) (lf 6845628456)))) (node (node (node (node (lf 1597573) (lf 128650914381864) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 7010429357724455305228) (lf 100617059360931) (lf 100617059360931)) (lf 14966989007) (lf 3522869)) (node (node (lf 647185) (lf 119853479051316) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 6494001599448057430048) (lf 16040452263) (lf 16040452263)) (lf 15101272277) (lf 3506539)) (node (node (lf 116558702747780) (lf 116554944118848) (lf 116558702747780) (lf 116558702747780)) (lf 12550824091) (lf 61029808136231) (lf 128651921014848)) (node (node (lf 2214846487) (lf 1008926171352268890) (lf 2214846487) (lf 2214846487)) (lf 113263053914246) (lf 140204243271902) (lf 1008892084881113116))) (node (node (node (lf 4630618117) (lf 94564711399468) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 909804095509299212) (lf 1400875) (lf 1400875)) (lf 14027432081) (lf 3162439)) (node (node (lf 1695903) (lf 100061330014262) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 765702100364902436) (lf 12550824099) (lf 12550824099)) (lf 999919527894007962) (lf 3408249)) (node (node (lf 5972877321) (lf 119854821228608) (lf 5972877321) (lf 5972877321)) (lf 96114251522628260181950494) (lf 13503516619794991923246) (lf 123153356161035)) (node (node (lf 14966841503) (lf 1144042956669255786) (lf 14966841503) (lf 14966841503)) (lf 1777801) (lf 3326211) (lf 1144000075715772444))) (node (node (node (lf 1237127) (lf 1008900882584829996) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 792714902036152340) (lf 26941055082509) (lf 26941055082509)) (lf 14698569875) (lf 3293521)) (node (node (lf 11879456909) (lf 100063612026934) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 7969786164642314584102) (lf 135802505322647) (lf 135802505322647)) (lf 1144037465621479582) (lf 9329115176)) (node (node (lf 85231410240267290920763402) (lf 139646433427520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4362592305) (lf 974931) (lf 774704905868115996)) (node (node (lf 123156108116112) (lf 720650710928326664) (lf 123156108116112) (lf 123156108116112)) (lf 8043708269824413548682) (lf 3326223) (lf 100063611633704))) (node (node (node (lf 42334217805837) (lf 123151745286196) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 7010501420816051503126) (lf 4228259887) (lf 4228259887)) (lf 52232775721031) (lf 3277151)) (node (node (lf 14161207443) (lf 981886981401952314) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1071965570347876408) (lf 4362543157) (lf 4362543157)) (lf 1013431976446263456) (lf 102258876825611)) (node (node (lf 18143888236557) (lf 1053958868151599188) (lf 18143888236557) (lf 18143888236557)) (lf 1613893) (lf 8121147479) (lf 918820090991345692)) (node (node (lf 29140078370853) (lf 7453277314084833198088) (lf 29140078370853) (lf 29140078370853)) (lf 114362968260748) (lf 3227943) (lf 112158239719464)))) (node (node (node (node (lf 1204363) (lf 1008900880973856812) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 7674512144379207122956) (lf 819750800901554310) (lf 819750800901554310)) (lf 16040714443) (lf 3391803)) (node (node (lf 647215) (lf 128649974808628) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 792721499105919008) (lf 35737416605737) (lf 35737416605737)) (lf 50033349713947) (lf 3285391)) (node (node (lf 86871553228934) (lf 1144030862041055296) (lf 86871553228934) (lf 86871553228934)) (lf 105015911211163) (lf 1630363545429098570) (lf 8053587979)) (node (node (lf 6375596059) (lf 1144034160576233562) (lf 6375596059) (lf 6375596059)) (lf 14564335815) (lf 1148553160883421374) (lf 1144000075715493916))) (node (node (node (lf 11074084997) (lf 1144008871808335916) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 5903633724897170210836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1843409) (lf 3342663)) (node (node (lf 1140957193) (lf 1053942375476887606) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 7969786163542802956324) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232909938767) (lf 3506553)) (node (node (lf 5972959253) (lf 1053965465221333056) (lf 5972959253) (lf 5972959253)) (lf 140200551866543) (lf 16040943823) (lf 139646433427467)) (node (node (lf 4362346525) (lf 6051198663690790535176) (lf 4362346525) (lf 4362346525)) (lf 99739700883462732043010058) (lf 3178761) (lf 94566053412904))) (node (node (node (lf 2751602697) (lf 1053936878858616876) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292645) (lf 999880487445397524) (lf 97318390292645) (lf 97318390292645)) (lf 1531272257522516036) (lf 3473749)) (node (node (lf 14026940553) (lf 954865381221597242) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 909818389160460326) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690018385) (lf 94567329103916)) (node (node (lf 120407194837147) (lf 1053954470105088076) (lf 120407194837147) (lf 120407194837147)) (lf 4765294659) (lf 679987) (lf 85768618278940)) (node (node (lf 2886000675) (lf 6125057697579801018376) (lf 2886000675) (lf 2886000675)) (lf 8634058124478159274122) (lf 3490073) (lf 1053944574500093992))) (node (node (node (lf 112709673787525) (lf 8053588020) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 882787994900561942) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151126) (lf 3375461)) (node (node (lf 29139004465171) (lf 1053944575440011322) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120639541) (lf 8781541999571487998020) (lf 8120639541) (lf 8120639541)) (lf 7181475939) (lf 112159514787904)) (node (node (lf 1279039888305635340) (lf 1144030862041350228) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14295802051) (lf 7986798647) (lf 85768618377244)) (node (node (lf 88253503491431971867082756) (lf 972852292208754696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5436465227) (lf 3195179) (lf 116556286296104))))) (node (node (node (node (node (lf 548875) (lf 119854821228584) (lf 548875) (lf 548875)) (node (lf 11544076420) (lf 5682263784414951669772) (lf 11544076420) (lf 11544076420)) (lf 6375989323) (lf 3522861)) (node (node (lf 112711552966797) (lf 116554944118836) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 738675005042491418) (lf 11879702695) (lf 11879702695)) (lf 66526963769431) (lf 3539301)) (node (node (lf 46732801187861) (lf 112157031759936) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 15772442787) (lf 123151745286151)) (node (node (lf 88521223348365) (lf 1144037459110920278) (lf 88521223348365) (lf 88521223348365)) (lf 954875284410613892) (lf 8523735135) (lf 8633995046589074866204))) (node (node (node (lf 7158066364012550996100) (lf 819749695953223724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 693631312187310092) (lf 26940786663433) (lf 26940786663433)) (lf 1513254010252525584) (lf 3277119)) (node (node (lf 1433745) (lf 128650914381876) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 999887084515164192) (lf 1466419) (lf 1466419)) (lf 122610245066955) (lf 3391859)) (node (node (lf 1543675913) (lf 128649974693952) (lf 1543675913) (lf 1543675913)) (lf 12483657884) (lf 131407411765419) (lf 112158239719431)) (node (node (lf 12819112095) (lf 1144037459111116896) (lf 12819112095) (lf 12819112095)) (lf 14027366537) (lf 991297) (lf 1053928081826021404))) (node (node (node (lf 13221666949) (lf 954857687056285740) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 7969714097152671875092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5839167571) (lf 3342667)) (node (node (lf 3288473609) (lf 954863184614424630) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 1071946878650089508) (lf 31339772698647) (lf 31339772698647)) (lf 140202833862875) (lf 3383707)) (node (node (lf 5972959241) (lf 8053882944) (lf 5972959241) (lf 5972959241)) (lf 1144019321196298414) (lf 140203773485231) (lf 85769960357916)) (node (node (lf 123705863954589) (lf 675614714654539784) (lf 123705863954589) (lf 123705863954589)) (lf 120410416455883) (lf 3244301) (lf 119852807651368))) (node (node (node (lf 352267) (lf 100063611633716) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 7674755343157132083220) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530389) (lf 3490135)) (node (node (lf 1812127763) (lf 1053944574500143162) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 7305793449980110340134) (lf 3825655861) (lf 3825655861)) (lf 123710025179345) (lf 8053489675)) (node (node (lf 6862900449933387776138) (lf 1144026463994839116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14161584323) (lf 1859795) (lf 819740898383806492)) (node (node (lf 11476983971) (lf 7969732104954111623176) (lf 11476983971) (lf 11476983971)) (lf 44535388872717) (lf 3440925) (lf 119852807749672)))) (node (node (node (node (lf 1138821) (lf 8053882920) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 6272559594774731063308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7449862223) (lf 3424565)) (node (node (lf 7527046286980976582794) (lf 1144030862041055284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 6493992592248802672672) (lf 12819226795) (lf 12819226795)) (lf 6510288981) (lf 3391851)) (node (node (lf 116558702747794) (lf 116554004594752) (lf 116558702747794) (lf 116558702747794)) (lf 1414162721943142426) (lf 1603336999258325028) (lf 6711410699)) (node (node (lf 720662262378037388) (lf 128650914381910) (lf 720662262378037388) (lf 720662262378037388)) (lf 12027736550504854511622) (lf 140204310388927) (lf 8634031075386093895708))) (node (node (node (lf 4630585349) (lf 954857684640202796) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 747674507715854348) (lf 31338833158153) (lf 31338833158153)) (lf 1712335) (lf 3195205)) (node (node (lf 1302663) (lf 837769594302578742) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 7305658340891777351716) (lf 12550856883) (lf 12550856883)) (lf 122060489244826) (lf 3539315)) (node (node (lf 3825475607) (lf 119853479051328) (lf 3825475607) (lf 3825475607)) (lf 69823350956087) (lf 129207784521898) (lf 9329115222)) (node (node (lf 14966579355) (lf 139646433427556) (lf 14966579355) (lf 14966579355)) (lf 1777873) (lf 3195139) (lf 85769960865820))) (node (node (node (lf 319495) (lf 981879284820557868) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7969732111551181389844) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3178833)) (node (node (lf 5436219409) (lf 981884782378696758) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 792724797640802342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 140202699612319) (lf 4295294987)) (node (node (lf 1269787) (lf 139646433280064) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 1712305) (lf 774704904525938716)) (node (node (lf 123156108132508) (lf 6051252706886319079432) (lf 123156108132508) (lf 123156108132508)) (lf 129207314784459) (lf 3244303) (lf 139646432870440))) (node (node (node (lf 1400971) (lf 116553870213172) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 8191075027137100775446) (lf 1433647) (lf 1433647)) (lf 118761551708308) (lf 3473755)) (node (node (lf 14161191059) (lf 918836586618650682) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 936856480001851448) (lf 3825655849) (lf 3825655849)) (lf 123709958062288) (lf 100064886784054)) (node (node (lf 8043618172539877081226) (lf 981901275053113428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15235342531) (lf 2023543) (lf 7527109337371195686940)) (node (node (lf 15235113123) (lf 7969741112153366380552) (lf 15235113123) (lf 15235113123)) (lf 112713566560397) (lf 3195173) (lf 128649974513704)))) (node (node (node (node (lf 1204359) (lf 139646433427496) (lf 1204359) (lf 1204359)) (node (lf 95668720124038) (lf 7231790286609372577804) (lf 95668720124038) (lf 95668720124038)) (lf 16040730831) (lf 3359031)) (node (node (lf 385035) (lf 119854821228596) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 747685502832132128) (lf 16040583343) (lf 16040583343)) (lf 15034163412) (lf 3539307)) (node (node (lf 5838921751) (lf 116555078336576) (lf 5838921751) (lf 5838921751)) (lf 12550758555) (lf 13208400242012121219110) (lf 128649974513675)) (node (node (lf 6375612447) (lf 119853613351002) (lf 6375612447) (lf 6375612447)) (lf 14564253893) (lf 140204243271870) (lf 85768618557468))) (node (node (node (lf 4630683653) (lf 94564845617196) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 936825693676175372) (lf 58827831877675) (lf 58827831877675)) (lf 15101206733) (lf 3211591)) (node (node (lf 1695919) (lf 1008906378532094006) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 792723698129174564) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3424633)) (node (node (lf 5973155863) (lf 1144034160575987776) (lf 5973155863) (lf 5973155863)) (lf 105015911309487) (lf 13503584176538449985582) (lf 8053882891)) (node (node (lf 1318945) (lf 5460866824533992112136) (lf 1318945) (lf 1318945)) (lf 972891882010476680) (lf 3449251) (lf 837764092583575592))) (node (node (node (lf 1368199) (lf 94566053871660) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 891794094777892884) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 981901281160872082) (lf 3342673)) (node (node (lf 14026940557) (lf 1144014369366786102) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 855775192826708006) (lf 855784546461073558) (lf 855784546461073558)) (lf 1144037465621381278) (lf 94562295316491)) (node (node (lf 85232590831888008332066826) (lf 954875279242330188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4362592289) (lf 974899) (lf 9371720694350722990108)) (node (node (lf 1335331) (lf 7231844327605877866504) (lf 1335331) (lf 1335331)) (lf 8634004080183119200394) (lf 3162391) (lf 1144014369366392872))) (node (node (node (lf 81000833945388945089052676) (lf 6711410740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 747680005273993238) (lf 7449485359) (lf 7449485359)) (lf 52232775720983) (lf 3318163)) (node (node (lf 12013756563) (lf 1008908579166224442) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 936859778536783928) (lf 66524816023605) (lf 66524816023605)) (lf 123709555343520) (lf 102263910039610)) (node (node (lf 15944730714125) (lf 116556286427220) (lf 15944730714125) (lf 15944730714125)) (lf 55531042086981) (lf 8121147447) (lf 954848888547180572)) (node (node (lf 55528357437477) (lf 7969786148149640167432) (lf 55528357437477) (lf 55528357437477)) (lf 112713499443340) (lf 3309863) (lf 116554004594728)))) (node (node (node (node (lf 1335435) (lf 1053936877918650412) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 7969660049559096819724) (lf 26940786663461) (lf 26940786663461)) (lf 14966972615) (lf 3440955)) (node (node (lf 81605370723245044590002182) (lf 8053882932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 882793492458700832) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1558297154224275530) (lf 3309935)) (node (node (lf 100065692762246) (lf 119852807929920) (lf 100065692762246) (lf 100065692762246)) (lf 855786745484361882) (lf 1630363545429098538) (lf 9329115200)) (node (node (lf 6375596055) (lf 123152148234336) (lf 6375596055) (lf 6375596055)) (lf 1712327) (lf 1040505) (lf 981870488727535644))) (node (node (node (lf 10000375941) (lf 918828890037256236) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 675621311724306452) (lf 129204361732267) (lf 129204361732267)) (lf 15101206673) (lf 3162443)) (node (node (lf 2214731789) (lf 100063611715638) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112755220) (lf 855774093315080228) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 69825364451415) (lf 3539321)) (node (node (lf 3825377289) (lf 123153356161088) (lf 3825377289) (lf 3825377289)) (lf 140200551866527) (lf 16040943791) (lf 85765396955164)) (node (node (lf 6509830173) (lf 6493920521460625080328) (lf 6509830173) (lf 6509830173)) (lf 99740291179273090748661770) (lf 3227913) (lf 1144008871808172072))) (node (node (node (lf 9740061023700435124228) (lf 9371999926323713490988) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686315) (lf 1071938082557067284) (lf 11879686315) (lf 11879686315)) (lf 1531272257522515988) (lf 3490133)) (node (node (lf 11879587985) (lf 102260353269818) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220062870) (lf 936839987327336486) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510338129) (lf 9060220980)) (node (node (lf 120409073885339) (lf 112158239916108) (lf 120409073885339) (lf 120409073885339)) (lf 5033730115) (lf 1666396739890462770) (lf 85768752496668)) (node (node (lf 11208532131) (lf 6493992579054663139336) (lf 11208532131) (lf 11208532131)) (lf 1679437) (lf 3195163) (lf 102262634922024))) (node (node (node (lf 112710479126669) (lf 139646432968756) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 972859988790149142) (lf 4228243495) (lf 4228243495)) (lf 1777753) (lf 3391845)) (node (node (lf 3557007381) (lf 1144016568390189114) (lf 3557007381) (lf 3557007381)) (lf 4362543145) (lf 7181492323) (lf 116557292929088)) (node (node (lf 1279038238836817932) (lf 119854821228630) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 117111747289283) (lf 7986667575) (lf 85768752594972)) (node (node (lf 94569074278532) (lf 999873890375630856) (lf 94569074278532) (lf 94569074278532)) (lf 5436465223) (lf 3244331) (lf 123151745466408))))) (node (node (node (node (node (lf 548899) (lf 123152013983784) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 5903624713299868942348) (lf 56628003282983) (lf 56628003282983)) (lf 7449731147) (lf 3260721)) (node (node (lf 6346382602072256233604) (lf 116555078336564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 747682204297248794) (lf 12819243183) (lf 12819243183)) (lf 6510288983) (lf 3359079)) (node (node (lf 117108525670533) (lf 1053954470104891456) (lf 117108525670533) (lf 117108525670533)) (lf 34638576050203) (lf 128658095751330) (lf 123154362794048)) (node (node (lf 10805813397) (lf 8053882966) (lf 10805813397) (lf 10805813397)) (lf 1630279) (lf 8523604031) (lf 918820093944234012))) (node (node (node (lf 1089541) (lf 819749698234925100) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 6051252709085342334988) (lf 31338833174537) (lf 31338833174537)) (lf 1513262256791076880) (lf 3350935)) (node (node (lf 1695889) (lf 1144042956669141044) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 6494001601647080685604) (lf 3691421747) (lf 3691421747)) (lf 122610245066907) (lf 3424627)) (node (node (lf 3825393685) (lf 8053768256) (lf 3825393685) (lf 3825393685)) (lf 1564735) (lf 130857656139978) (lf 116557293224020)) (node (node (lf 14966595743) (lf 8053899364) (lf 14966595743) (lf 14966595743)) (lf 1777861) (lf 794689) (lf 85769960849436))) (node (node (node (lf 13221798021) (lf 1008900880974135340) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 6493992585651732906004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6107603027) (lf 3440973)) (node (node (lf 5435957257) (lf 100062403936310) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 7305793448880598712356) (lf 34638307680295) (lf 34638307680295)) (lf 140202833862863) (lf 85766202163211)) (node (node (lf 5973155873) (lf 139646433263680) (lf 5973155873) (lf 5973155873)) (lf 1144019321196298398) (lf 1144045712696787118) (lf 774704901304713244)) (node (node (lf 123705863938193) (lf 7231799291609604079624) (lf 123705863938193) (lf 123705863938193)) (lf 129206509478091) (lf 3326221) (lf 123151745187880))) (node (node (node (lf 614411) (lf 102258876825652) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 720658407509721110) (lf 11879686285) (lf 11879686285)) (lf 117112149942421) (lf 3359067)) (node (node (lf 10134659219) (lf 102262634971194) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 972874282441310256) (lf 66524279136309) (lf 66524279136309)) (lf 123710025179297) (lf 9329115188)) (node (node (lf 8043492070650799079562) (lf 1008922871206690900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15235326147) (lf 1859763) (lf 8633895967397272535068)) (node (node (lf 12013854883) (lf 6494001586253917896712) (lf 12013854883) (lf 12013854883)) (lf 1495237412451287052) (lf 3473693) (lf 123151745286184)))) (node (node (node (node (lf 1204357) (lf 139646433263656) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 6493920523659648335884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14027448523) (lf 3473717)) (node (node (lf 7527046286980775231620) (lf 123151745466420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 738678303577374752) (lf 16040452267) (lf 16040452267)) (lf 8120901717) (lf 3441003)) (node (node (lf 116558232961156) (lf 981901273039798336) (lf 116558232961156) (lf 116558232961156)) (lf 12819325099) (lf 1603336999258325028) (lf 9328951360)) (node (node (lf 1302559) (lf 1144042956669141078) (lf 1302559) (lf 1302559)) (lf 98531217821735768159698950) (lf 140204310257855) (lf 954848890963263516))) (node (node (node (lf 1409392645) (lf 94563771875372) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 882782497342423052) (lf 31339370061833) (lf 31339370061833)) (lf 15101206733) (lf 3227973)) (node (node (lf 1695879) (lf 918834384642506806) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 7453232293481722200100) (lf 12282388643) (lf 12282388643)) (lf 122060489179290) (lf 3252619)) (node (node (lf 5972959255) (lf 119853613269056) (lf 5972959255) (lf 5972959255)) (lf 69823216705591) (lf 1071985919098699946) (lf 119854821228555)) (node (node (lf 12819095703) (lf 128650914381926) (lf 12819095703) (lf 12819095703)) (lf 14564335753) (lf 3227907) (lf 1053928082765594652))) (node (node (node (lf 581639) (lf 1008900881242652716) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8191093040436098662420) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3211601)) (node (node (lf 9731940489) (lf 1008906380142968886) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 7010555472807673069606) (lf 105015642742935) (lf 105015642742935)) (lf 1144037465621479630) (lf 9060679720)) (node (node (lf 50031738724379) (lf 128650914381888) (lf 50031738724379) (lf 50031738724379)) (lf 35738356228145) (lf 15973613744) (lf 774704904660156444)) (node (node (lf 1008894837821505680) (lf 6125039683181291503624) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 129207314800843) (lf 3260687) (lf 837769590141796392))) (node (node (node (lf 1663115) (lf 5771886644) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 6125057705276382412822) (lf 3288719403) (lf 3288719403)) (lf 117112082825364) (lf 3490139)) (node (node (lf 10403111059) (lf 1008908577555529786) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 936857579513495608) (lf 8120639543) (lf 8120639543)) (lf 123709958062240) (lf 100064887242806)) (node (node (lf 1286173) (lf 8634085149367948017748) (lf 1286173) (lf 1286173)) (lf 14161633475) (lf 8523817079) (lf 837755298369716252)) (node (node (lf 8338730055520019054755) (lf 792708304966385672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114362968260804) (lf 3162407) (lf 8053588008)))) (node (node (node (node (lf 1335431) (lf 94562295382060) (lf 1335431) (lf 1335431)) (node (lf 100066766635142) (lf 7305577262904345001996) (lf 100066766635142) (lf 100066766635142)) (lf 13893198023) (lf 3408183)) (node (node (lf 385031) (lf 123152013983796) (lf 385031) (lf 385031)) (node (lf 8781505959783715651750) (lf 765699901341646880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1794139) (lf 3162479)) (node (node (lf 84023517546408279781031942) (lf 1053958868151468096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911276715) (lf 1925227) (lf 128652189450304)) (node (node (lf 2080595991) (lf 119854821310554) (lf 2080595991) (lf 2080595991)) (lf 1630405) (lf 140204243140798) (lf 1053928081825906716))) (node (node (node (lf 9463472261) (lf 1053936877918748716) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 7305793435686459179020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123709085556881) (lf 3227975)) (node (node (lf 7600842271574581133446) (lf 100062269538358) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 7305703376888051138596) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332690034775) (lf 3449251)) (node (node (lf 2214764553) (lf 123152013983808) (lf 2214764553) (lf 2214764553)) (lf 105015911309471) (lf 110621361574202983892762670) (lf 9329115236)) (node (node (lf 35736342749213) (lf 5534689829625983565832) (lf 35736342749213) (lf 35736342749213)) (lf 1663051) (lf 3514795) (lf 94562295316520))) (node (node (node (lf 1630343) (lf 1144008871808630828) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 936830091722686484) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1744981) (lf 3391829)) (node (node (lf 10805715081) (lf 1053942376416755766) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161190) (lf 882796790993584166) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1144036915530023070) (lf 94567328645164)) (node (node (lf 85232590957989897477251082) (lf 112158239801420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 4362477601) (lf 811091) (lf 85766202359836)) (node (node (lf 2617548835) (lf 7969714090555602108424) (lf 2617548835) (lf 2617548835)) (lf 8634058124478226456714) (lf 3227927) (lf 102258876825640))) (node (node (node (lf 81000834017446539126980612) (lf 6845628468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7969741119849947774998) (lf 3154468903) (lf 3154468903)) (lf 48934106488855) (lf 3342687)) (node (node (lf 14161240211) (lf 102262635266106) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1071978764487606328) (lf 3825639465) (lf 3825639465)) (lf 1859683) (lf 102262634921995)) (node (node (lf 18143888187405) (lf 1053958868151615572) (lf 18143888187405) (lf 18143888187405)) (lf 11953868503918561476612) (lf 8523800663) (lf 85767678853148)) (node (node (lf 55528894308389) (lf 882780298319167496) (lf 55528894308389) (lf 55528894308389)) (lf 114362968211596) (lf 3326247) (lf 1008922871206674472)))) (node (node (node (node (lf 1335443) (lf 94566053478444) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 8191020978444014092300) (lf 31338833174565) (lf 31338833174565)) (lf 16040714439) (lf 3506491)) (node (node (lf 1187979) (lf 139646433263668) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 891800691847659552) (lf 11879702701) (lf 11879702701)) (lf 1558297154224275482) (lf 3342703)) (node (node (lf 100066162565254) (lf 123151745466432) (lf 100066162565254) (lf 100066162565254)) (lf 1532077) (lf 1630361895557480490) (lf 139647037456448)) (node (node (lf 6375858207) (lf 123153356193888) (lf 6375858207) (lf 6375858207)) (lf 1777863) (lf 1040481) (lf 1008892085149630492))) (node (node (node (lf 11074117765) (lf 9371864818334892130348) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 7969669061156398088212) (lf 129204227498147) (lf 129204227498147)) (lf 1712273) (lf 3195211)) (node (node (lf 3288473613) (lf 1144014369366474806) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 891802890870915108) (lf 1499191) (lf 1499191)) (lf 69825364418639) (lf 3187075)) (node (node (lf 5972860937) (lf 1144037459110920256) (lf 5972860937) (lf 5972860937)) (lf 140200551833775) (lf 17114718415) (lf 85766202261532)) (node (node (lf 53328528777233) (lf 666607515399782408) (lf 53328528777233) (lf 53328528777233)) (lf 99740291233317385855918090) (lf 3326217) (lf 100059182432296))) (node (node (node (lf 79174032212100) (lf 1144008871808794668) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 7231979442191768993812) (lf 97318390292621) (lf 97318390292621)) (lf 1531270608053633044) (lf 3539285)) (node (node (lf 14027071633) (lf 981886979388473402) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 972868784883171366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 4295393291)) (node (node (lf 120407194820755) (lf 112158239932492) (lf 120407194820755) (lf 120407194820755)) (lf 5033746499) (lf 2023651) (lf 1053928081825628188)) (node (node (lf 11476967587) (lf 738665109437841416) (lf 11476967587) (lf 11476967587)) (lf 44535388921925) (lf 3244315) (lf 112155286831144))) (node (node (node (lf 112711552868493) (lf 1053954470104891444) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 999881586957025302) (lf 7449468967) (lf 7449468967)) (lf 53332287348821) (lf 3424613)) (node (node (lf 5704491029) (lf 112155958018112) (lf 5704491029) (lf 5704491029)) (lf 66524816023593) (lf 6913024067) (lf 9060401216)) (node (node (lf 1279039888305586188) (lf 123152013983830) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14295867589) (lf 17114783927) (lf 1053928081825726492)) (node (node (lf 11544076450) (lf 1071931485487300616) (lf 11544076450) (lf 11544076450)) (lf 6376005711) (lf 3309867) (lf 8053768232))))))
set_option maxRecDepth 524288 in
private def p19780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7235fcb7507151ade02686c2841f013410746af819a10922d5c04f0b551ab606384228d57019c5ae45d784fa175a353c04f16fd1a860218b1e8d3f01845b341fd808607f234ec05316350176024805c84170134105407780c201da11cc06504710556031815482b3018c0ac438b809e0e2a1dec06707790e260278388871f013c1c7438d809e0e320abc06302ad08460268210841b013410641178096045a1ddc06707750efe03383be80eb018403a407980c201e211dc06504750f0603383c08d37014c5b946978d6e1a9a331c6b70cc519fe35b867e8b5f1abc2d746798d7e1f3a2d4c6bf0b5118f635f86968c531afc31e46218c521882309c6290c25181631486048bd718a42f5466f8cf219ba332c6790cc9197633c865c8c9319e432445e98cf217a2348c6a10d211a0635086808b671b142d9468b8d8a1a2a343c6c50d0d189e313869e8cef189c33b46558c4e1952318c6270c6119d633a869c8ce71a6c339462d8d8218b22f6c6c10bd91576356855c8d531aac2ae46a38d5215722d9c6a30ab900262d980088b5f16bc00445a98b5200225adc04d16b52cc60368b30965701b45954b2d80da2cb2591c04316450f4e03783d2811f01a4047408b80d2022a1eac06f07a90f6603783d88437015410d421780aa085a10cc0550431092e036824a848b01b4122424780da091a124c06d0491047e029811e8243014c090408980d20222043c069010d0236034808c823b014c08e411b80a6046a583c06b160d059e035816682cb01ac0b2416b80d605aa580c05516012e0e14a8b829753140c0124ba78c1e180e3508602853b089414e46a5831203440348269010d046602981a3023112ee25e84bb0d4a0cca1c9c05707252e960d384d6974714e42cc4ba18ac2165a322c6270c892e7e21883ee842b015410a4b6b834602da2fdc5fb04752c2e0368b0a8b9f0a3c2a3409d8b9e02725b1c03700a22d8a592c03b162918ce01d8b2481c3038420980b680bf005c008805e823318cc08c4b5580a6046c319c00f16a916ee31985ba8b9302745b585c8973b193426e842696bb0d7c5ae420f841e02725adc27716b52e6e0708b988c7f1b0431f4b9980da0a0c05b43d780de0f5a150c2a1016d2e5e26e84c287b701bc1ed4b9580aa0a1405b45d78332018c07282c90bad2d9e01480768bfb16f42fe45cd813a17342de805c8ba7174c04e4b5d8a320f023e7c5c901391b0e5ae820c8d4b2d9c04e45f58d861a942ae435186561f3a14ec3510539083e2fa820e96cf173c312c69b0c4916b6004809d16ce16b22ffc6750bfd2c3626f8b0c9727014c0d8811a8c5f1abc317463b8c4e18ea5b4c03f04c309840ef81fc8b97172c04e4153860e02745b48152961b0ffc04e8427161a17225c8c0d305452e3e2de85c4846f019411b461b8d86186a5c6c05100722d525b7c6550c4e171a132c06901a609945b7478d8f1a222407f875e8f1b03f4080878c8cd31b0c33446b58d6e1ad22e8c5d10139195e361865697170aa415c4b8985520c2a5c3c4350a9d2e1615482b6936716944d9418581a206125c1c415016d16c606785b096b3028c0548b5896fb053c1548b7c8bf702745b385fa9703169441d4b7f83b6144c10845f38d5e17ca2dec6af0b79175e025809d0bae045a5bec2b7168e0c2a30cc6c50c312dee4a7859d12a1170e36085c296f3142c5b0c55d16c219ea5b7c03f010d2db636085fa8beb2dbc2f945ef813a01d42e486bf0b8116c60348037010d16ae2f785f50b5616c42dd863916d92dde2e6809c96db2db402e46378d5e18da5bac5f50cea18e25b9c03900bd2dc620780b68baf175c5b7c6af0b992db6001838a830b01a40c28b588bab1afc2ea45e18d3617822eec6c10bb92dae2d5864d084918ce35f863296d317745b3c6c10b9505a6035816896cb028c1514b63819e017a5b0c6c50d4508160368204963301bc58c4b5f8b6217d2346c6c30d192d762fa809d0b621742102c28d049107fe0ff8011040905b6035816c96b7076c105416d81de05b25acc03d010d2d5e02a829103ba08525aac0d700bd2d4e035816c868f107426b4345868e02c41a24b5186fe11aa5a3cb470c312d3e0f381e90ad52d3603e83f69697053c0bc460b8d86182a5a4c1e1004918563628614968f1b143044b45888e1172166c11505991a9e353855c968710e42a746678bca196635b86588bb714fc2ca45b78b6e176a2dcc5b90cce127230fc49f061619bc33c861e96831b143334b3f81ba0a8a2dac663093a16d43354b3d893e2cee2ae866b0d6e1a9a59ccb330ad52cde2f2860d8d6e183259ac449093d2cce00f80210a0d2cc60f6828f048d2cbe2be848708f7045423d4b2d851a0912595c28b048d2ca61e683ee964f111422d4b2580a2036402f4b2381d60422269c36909a52c86037841706d20f6a58fc109003e080258ec0a3014e13420e5c0a70166072a58dc1b1099e15fc09041e183c2078c2b54b1988320f6a58bc421016d11560768454962b035c589c05100bd074e073810a839b074c05181cc962320e4587c31f11cd2c3635f864c89a701bc20b83d287d301bc1b183e8899f134c05984ce87d30fa420783d296170a3c124467d8d8619f2584c3b909452c1e07b8166960b1134227802496070aac194830896030794145821a95ff12dc57ec4490939) (ReplayFast.packedGroup 6 0x29c123802307a927ce210828f016d278e4f989e3044a2ae24f9c21d044227ca12bc1f904ad2fde24984ec97df0574677469597de07e45fb869499fb0ab416b4c69820231a267dc67f0a1533e61938ca699ef0a1410c45f98cfa17e267ac01f001e0802598c31d063e2cc216ec0d105b933ce0ee8216841b035404640018002083264ec1db193933c61ba8c38828305044db4be1819e2f820e9c03903a533be22584ac99db06b40894b2b86ba0f7c1dd4ab783ca2caa556caad044a2ada5ecc34917b20d0a5dac0dd176933ae2af8565169e33a6142821499cf01040434c03938204c451f462d87ca00cc06083fd06b6300c5d886350c6e18b43288377091a108a601c3e500660304241848706ee300c21145ad80c603940cb85ac99cb120c243848912e132ae2898caa99c704dc5354ccd8276270a398c4a902cd1c1e66687310e0d2ade1108ab6817b05dc05e807499c3094c03b41838306072266fc2351605337632f861305791ade0ed86b699b707e466cc2bd19af31dc2884cb78afe32da398c5a50e613356190816699a7182c15e4a7b94f604ac54e4cd1879a149a042c08507ed333e1af83ba96a70c845a94ccd8b46169c38c4ccb83ee2e12568c1f90a2116ee05680a103a22b42000c007000216ea65ec4f90a112b46029805119791c2e36e81f70e152ab6556822b15a133265b382b6998f07dc66249f5843a08844fa4cc59556308a5b0c2a703ee13e4611857b16c133064e1813513a532f665d8cbd198226fc661c12d136d33060298051027232fe09189c4997b014c65d8051138626e409389d2997732ec0a1812b026e28f265dccbb148604c451d4cbb824a04f45334aa582562a9265cc1011716184432e8c68996f01540298339055a0b7a65ac05500a227a4566822b15512ad61128221156916ae02a85ab045e08b455345ab80aa01444f3822913b5005e0058017040108362d5820c996715942b481ee9963092c18f8246995f06a408d4cad83ae32ae13f820c96e7108c5b9865099530d8c1e94ca78afe1652652c321010d328e24c81589943012c0ce85d0993f0dc42b54c9d84ee084264dc2fd05e61f2a64cc41b0a420dc41ea4c97838a13c264ac6910a35324e348866c99232f8c1f94c8f8d161822646c6130d7a16023c5cc8d01fa04043c54c8d8eb603fc4424b3d8556053c59e4c8b89f614222a9c5530aaa3192324c6490d05322627d8c17982e146a643c4fb0cf61a2c28d4c8583ea0a6c12c4c8389f6304e2858aab98261a12161c2c315551876037806907e50c2e30e830a99030dd4354865d08b531fe0fc8b8498fb08245434a41948629040b98a1098f7124c2354c798a1631de340860e98eb0a9c07e82b898e70a9c15c4c7180de01a421a83f298df01bc03584c5095d31b627d82350a3931ae1dc849c98bf01bc0358c5e859b15f41664c69888a120c22e4c6789f608d41dc851e98cb1174631c2b918c3184c32f4c5f889612c262ec6810a11316e0fa8c2298b313ec2854c5780de01b45e04c558c36185a629c5390a9d2a165158173150931461458c4f83ca08520f5c1eb03da15aa626c1dd0429312e27384d49893019c202867884bf00f4069825f0115311e06e8c45834a02da621c0dd1883069c05b4c3f8506096c61ec1df048930ee0d28c2c987313ec2874c3787c20f7c50a4c358cb21a3a619ca1d0266280a004c645001130c606f80d1143530be24c83ba985b0a1c1a14c2b80da0a3405b4c2984de07641278238984f06a40778120984b06ac18d828d0685308e27c850a9843111423f845c8d0f1a1c33d4c1f8cfa142a5bcc4f916f1044e0748164821b044c007810c983b0dfc2384c1b88962d4260cc44b08d5305e2848c158cfe1a3a609c613056d3046225846c8aaf195c33e85090aae116a607c44b08dd303621d84f498172d1c5c54c09879a12aa603c66b0cb21172602c28d0691300e316864e9803112c25542a1853e0a825ffc5410a7e02dc0e2844109e12ff62a080b6838b071c0e280b697f703740e44bf9820a05f25fbc60504ad2fd6120852897e70aa41864bf183be091a5f7c06700ca2fa25f6c1c102f52fae2098441016d2fa627d851e97cf01a406880b697cb01040444333860e0cca5f1c3d707b60d8c1fb4bbb81be2eea2ddc38b0b7601725f0c03701112f7e0d480ef02c9129e2538b06870b0e141d3846c97bb03a40d0818102c92f6e060803307ca01da07bc16502d203dc2554ba98a0a2ea25dacbb503912f662bf859286db0db41b5856a82a7019413c81528bf7019413c83070bf52f5e34b866b09392f5629f859297a70a1c1514bd1850e2cfa5e7c44709392f3620e839297970ffc33c4bc9803e04225e3c5430b252f160c381c89787003c5894bc18a7214aa5dfc28905452dae0298b6a977b02c40e44bbb89d2073a5dcc1b306852ede0d281c8976b0c8c1514b1783662c5a5d9c4e308452ec61ad8388975f14ec05b4b83835e014c5c14b17852a2c5a5d6c2a906112eae1f2807496ff0afc1a1411788f2045a5bac6750a692d765ae834286c30d841c941e183c2080a5b9c5bd00b92d9e2d9860896bb0a542c94b1f86b60e2a58dc64d08451f3e2c882950695199633286a88bfb17f402e436786ce0d942b546c5833619e2361c03916251b060c581088d4b00fc35242dd8312021a16ac2d50ac6)) (q (ReplayFast.packedGroup 6 0x80c15c8d550b0e1d544218977118625cc48b881d83f213e43d8cc790f091d566aa87b1122620b445881f9054e1d5430782b705c61f823d8cd550f1316944ba884503f21d5430788c50f0b0a9c17082b68eab13ec6ba4647854e0b840fc82b68b0f0ae42adc86d0b4a222a15cc31f04060c846aa855b0b0e0ae43c287510f561d9c3d2877f06ea07e427c82a705c22aac28742b98642355432387811aaa0c84323864902020ae2324c3210f4d191e2d2877b0e921dcc41f87648b0f0c843ab85a50ec1156e18f85870ab6191a1f3c3e70c92143a323c3b70eaa26a44b083750c8e216a3aac7550b4a241c41b83750c8f01cc32347558b4a250a2adc31f0406161c0828d55076e1e243aa82b912120dd43d4860f0cb6117c2ad8445057607e4417479b992a183a15ccd550f360dd43d4860f0cb6117c2ad844505720aec17081f910491ea63408c8a8f3713ec6aa883d03f223044af82a705c215ec15b86090b6611144ab4755876e080c6aa831f0b0e1e244ae885500e604146b989a711a213f42bd82a70eaa31ca3c4c1050b4a1e2427d879b06ea191c03988231a2a31dc645479b915e20ac68a81f918f11e2608288b71066240c4a082a70aea345403984fd0eab182430885b30bd235e22c3c3b70b0e21fc40e889b11420dd403984f91ab5161e1db8587113a22041ba881f00e61612188c3110959161e2d2886b10ea205c03983750b0b0f9c3248c8a8407080c4bd446183f20a9c1738c1284070c8423082030f6216843bf4203863e0c8423085870eaa0edc3c4879b0b421dec27d81f906ea35bc67883d50cf6008c00983630d16080c56485850a351e6e3c48d4f0f5235bc0fc837507aa33c4011801306c61a0c1018ac7159219743cd844508e6116a3c4c7890b421dca3aac7550b421d2241fc1f9054e0b9c5558cf08cb30a9c17382b68b0f1d8c2d0875688c30c7c2308659020a05bc1db8587107e01cc42e85a11096250a42ec9ab10970dd4323483f90ba168441b4587863e20fc4ad858712c51ee61b78c9e8cb3229c2d0887888c30c7c44186590b4211841db8d77020a05bc3dc80731ac225123dcc5a11206161e0fc8d59063e35bc1ea802300260dbc0888203095a293c18885871495196623083b7063e220c6bb896500e635844d6464b83ee1ee2230c31f110620fc082816f08c2168441983751ab20c7c6b783d500260dbc1b18111095a298c188858714bd11866ac831f107e04140b78d4f10ae0dd441d8d6f07aa004c1b78363022212b45308a63029a0c44425847314be0d542304647820a0f9c323864b0cb217ac22f8d7997f2110c0a684ac907f20fc2d0882a9aef16942ce8b81121601cc4a38d6183f20dd46b04d758d02142a5c0c59d170135ce46882e1128935be05a80a71add220e18f83b71ae613ec44183751aea01cc6ad4d759042168440b4883910616844354d7390ea168444f4d5b87ce356c3234d7183f20a9c15d4d6f85462fca6b6cd5f1ad7168c2d287789ad304142d389a1119e13f42bd82a705c231cc30485b3088a260a6b3c1050b46169445a8939054e15d468a84fd0c1216cc222891e9a4b16946924d638d061a14309865d1ac60aea6b2c1f70fe1199e17a86669ac7156c22f4d6199e219241f34d459a8a342e2d18d0a9abf1e842d387809abb24242d389589ab719fc2844bf3881e2fca6acc45302c612b26abc1f71845344e0828d129aab0ce46a9c57f0b2d35461ba8b269a9f0da420b83d49a9b07242784d4b8dba16943714d49852a153a680c06f004a04246804d07837a1dea682c68f0cfe322a5bdc37f133603a4237499b86fe04242374935926a16842ce8932926b24d42d2899a92f725ec2d08d0492f7246c2d2897a92e3341c4b849b396f616844d94d479a8e24fe2d185a50b3a24fa6a3cd470b42169c4d24d4792a6167c49e4d299266252c49e8927117a111c6944d45929e169c4d148a99152350e2d28ca2915322a42d0887a9a7f34fc6a0c5a30b4a21ca69fc8990b4e21ea452c8a50b4a21e269ec1ab069134ee0108013021d34e600982009a6f0bd417388b69a6b10cc05b40af803202bc1ed4d31867234c2699c2a10a9d34c62bf859a9a5f19743414d2d88360a3c125802307b534ae0d480ef02cd34a657f82a709fa2cea693c6b30c16195c15c855b08b930d661a845c9a4b16743c14d23819a1722409c2f105ea204a690c43517c52fce20d854e91fb16842d288fc968f2fcc5a38b849a3f09742a74d1d8b4e16944d14d1b85c231ca68cc4331a2f0e041fb4d1585ce31ca689c61318e534462ac82b89a1f1a5c3474d0d834202da4b8c9710b4a2442685c5a51275305660a850a8ccf0b9c45d4461820a118433381789a1333742304d078b4e168c48c4d058b3a2462670c59d128d32d62e7854e9947167443e4b73818e2dca1c2c0470709054e0cc81528bf706642fd433384f20cca357c4010d5d2cc62b38b30806300c467045ab8b5632d255ac2271569326e0cd8ca298970c0464d4bab81822eaa623c287188d1aae0d38c4a8d4f100c355427b84f61a9a595c3fb165502f60d68730805f00bc05e4d038346046a657c0ef195d1f3e0d987ce9777069c5dd469f81761a7a253c1ad094d34061b1846e87b3144c000408f87b2022c04780a717de0f5a67fc06300ca2fca1ecc013007a303c1ec4ab9814a) (q (ReplayFast.packedGroup 6 0x7e4188866b15fe249a3adc93d10a61d6c467475f9326169c49947538042004c08445e7807a034c043446188c2023c3de8d3e88c3023c3de8461064235aa230c16f011e118418f85e688c31d4c27d8d471aaa0c7c2d285a31062118445a4753811e0c7c0b7882d0bcf1ea4278878501661e621f3c2a705ca0ada188c60d0cfe0aec3c4850e811f080c5f7831f0896356425681610ebe1e6c2f3808f076e2fbc22584ad02c220641f3831110710f9e1db8bef089612b40b088190b4e214c188c3b71a8e0c442988752811f080c5f7844b1ab212b40b0875f0032357c101844b17de356425681610032179c27d831f0ebe1e6c1db8845121224f441c807303f20f9c1b9808f08de073408481bd10852116101844b17de356425681610032179c27d831f0ebe1e6c1db85a710a625640fc807307ce0dcc047846f039a04240dd88438af6289a2f3c20317de112c6ac84ad02c21d7c3cd814d076e1e9c4a288430d2610d427881b5039203f417980dd02f2153c2f285e70a6218343488d110a35210e00c86928f370edc44e879b1a7e206627d8435103213c2417c84b187120660e480dd01a2153c1fb853106e6305a3afc203089612b45f7879d0406112c5f78d59095a058400c831f103216944168d470b46355441889390ebe22d240cc20317de112c25681611ab21e6c3cec37f16f610c4237803d07ed1e6e69f80198f320f540118019002634023ccc0a7081e35323c4c3730ecf03e4237474798f20af22fcc0f9182115ee22582e1808e010c237420385c215ec101831f122e20643a342318bf208c22bdc2e10af61e6c3c4891905c2355418f87668f1315ec3cd8d5505c20c7c3c4475b83f21d6c62c4667855a0c722bdc55b05c315ec3cd8d5504061e7418f87990f5213c427681b508fa0c8445282e1129e20dc4a1877f0cce20ba170c5a511ae216c4d482e10f5d20be0fc885c8f57158c18e479d8af61e6c6aa820307ae103c5ea856d063e1e64276847d114a1e742d28667106e250c4a48931117607e427c8447054e33223cec98d135e235c4d48961088a13e41538c808f3335142bdc2030f7a15ea170c1f905c2217239ec44512f91ad60fc81f70f6d1a4e4cf85a7128915ee69f82030f361eac18f8d55076e35bc4218531064215ec27d851b0d2619bc41786b50f321e8457f879c8d6b04146b486b50e7a252a417cd671ad515ee416882f134e15ec468484387b60d8c057806f0b320cec19e80b70872153c06983f6905f20b44cf85a71a5120b62d185a5126d209e080845c8f7b1ea418f87bc903b0b8c15b47f98b4225123d4c40f0ff11e161ed878517c5155e1ba855688b70dd43d4865b08b520666b787bd0ff310d41eb47bd9ade1ef41eb479b8f560c7c101879b1a8d1ef63de84f08f87029c05a82a28f7b35bc1ed87851a411e6e6b7879a8f57080c1eb87a5863e35ba3cdc3db1a4210d4278878580260b723b3c5a5105a244c48a88b10ebf07e415382e719891d6e63b87848eab0dd4645475183ee1ef23a3c5a712dd080e3aa874704060c44298831f076e1d4448989170ea620b23a8c7550e8e080c6aa831f0ea2210c4b98977118607e43c2860f0d02316c3fc4751862214c41db875b0ea11d760b0833d174212b23adc7530b4a25d23a9c4fb03f220ba3a8c5a510891d1e1018755062214c418f83b71032222444384fd0a361a3c33f8885110e316c3e1473d854e041427e857b0a361a3c30686971a2a21e235ac8bd117222cc27e84450902209a101c7550642355418f82030d6a1d7c3a887a50efe1eac40e87668d6b0c442988321076e1ad439e84fb0a361a3c33f874711361d223a3c5a511361d4a39ec3210ef616943d346b5876e1d6c3a3875d09f6146c347867f18b61cf2101c7550406355418f83b70d6a04143cd8883114220dc4a488bb03f20a9c15d88a78c1e1a0461148a19aaa16946a288d710b610d427684f105c207e423e81b510b9220e4a185a513511e6e18885311aaa1e6a413cc350a35208e153857b0b651e6e08288270f3613ec28d868f0c1a19fc41188391ae222f2411c1051a2a226c411479b928a250445b84fd0f363452413c1050b4a220c27d851b0d1e183433f8d1b104e226e0fc8c589107269c6b988d109fa1e6c63943118b32164c2b083108d6b22946aa83c500de0edc69f843509da13c423e888310f621d436e887710c213ec45085710a62146c34786b505de1602441c06f076e220c2d28d4b113a228c27d88a10a62146c347867f113522862cc8c470a9d226e62d87ca9107169440f47558eaa25ea43fc2a7056d212e63b82bc8eab1d54190884b1a4a1e02425c755064216942d087b28fab03745de82a28eab26cc18f820311521f544128105109620e40fc8d47086a13b4278847d036a1d5422e8879888a249a3aac65b0cbe1a042f587551871217608282bd1a1218441b985e907ee01c40bf484b8b42217c0fc85a110960bc440a484b857a184432e8c69132120fe6318c68904b25142d089ac8fab04142d2859d128e209441d81f90fa920be60a851a8fab13ec0828c791a2a0af417c87d4904b13ec2ce85a5078a20ec0fc8cfb055a13ec03783b70bca1a3c5f4851b046614c46a3871f086a13c42a781b5188e05e40a6831c8f6310d4278475582fe0dcc03883f68b0f10d427642b983f213f43d84203863e) (ReplayFast.packedGroup 6 0xee44b9868f0a35225e6288ceb0a51143e12c89490a1d213e44583751101206e3e3889703ea206a188c311109e07cc4034db183ee1d126d7c5a7124d36b62d289209b57156415b4da989f2208a3c7c78f02021d826a5c5a7134133b62d388bc932316844c84459806a1162186c2a9046a0c3264fc1f705c60a9c641436f86de12941ed4c6b85ae0b6c0d78c9f023516e62588ced0955022e2108d4a806f00dc0454509888e13ec1ba8509077216e2541c04508d505de2248c6a82e305dc0b881751505369e07480ed095905de0bb81709a0b158468243d988160f6205dc0bb00b93586147824a945313b406f84ee944b28545058a170816075c1ad8d6082e328a40b88a248f7720343e581f90f7529f60f981f51139272653e89c9025e04b44fd49c994fa27140a389c894fb05140a1812b14f936961d184f49b4703ac0844da183d609126cfc41919512cb60f58b2c998706c408f4139827206d465d8cc3197d28e6200840b147129be53882c114dd367631885c69b37105c1b483929b330d8c3df4537881a14da6cbc3cd0961365626284ac9b27039c08e4d91852608626c7c1af023d36360828c729b170a9c17388189b1310ec5fb4d878aca12b425883710f7d361620c83d2897f12fc04e4d8384662eb26c0cbf30a76149a522c04714892dc60d0806b01be2dc26bfc1a102c9173602485cc9afb149400c828f0a4a09741244d7b87fa11dc5d84d7980da0a2c05b4d7788060d7c1c441ed849209140f68526817b03bc05e4117833a045a22cc35b08b20dda6bac5390a5135ce6b78b8a9ae331cc6b7cc61184135a629283d48b670aa42d949f993d2144c4fc4be3874e11ba3d4c7a917c50cce0cc83329a5b14946964031817e00c26b3c0e71a05358628986bf195532366468b8a9abf03f45c54d5b820a2e2a6acc4c909e1353e5a58b3717152ff629f8bfc9a930a1c6a44d4d898e2f526a5c289188534d626284f09177169445d4a59827a29644fd812514f934be034806f07e934a6035806f0961022e067808a8e4716742d2872288bf111c22f4c4b83660d22555c045021d0c0e5558c4b0605348617787d0958f2b1c44a4d1b90e20be43f24255846a0952325c64b10a532fe65d89d3197e26fa647cc8f0a39345621a83f6948b01bc5224ce385060a242944c0385060912184c23506112d960588b64975700cc5d5413d980604f409389c8948b0d8c0124a3f86c62fcc1e9466385f6198a4e0cce3148a27040958a3e99c7344467189c89a23048c09289d6954b034c5524d0986de0f4a597c2db05ae06bc08d4b0981462cba55ac29104290c0e17d83030f811e6e3cd84b092db0a542a3473d8f7e12c21a8cb090e7a25b20adc15b09590cb619683510fa127be4f789df156a2aa2680c1f31709327e16d832f81e615aa157c2af065d2a962a78a7f814a029c2a349ef993e27ba197c2b100490cb6196832f0fad1e763ce8d0093fb29fc55289fc993f08ac10e89e8992b327c64a4d058ad20b5a4f7cacd156a27ba555caab18960bdc3f740eb81d603b42b548ab85520a9c455479d8f3a24f417c87e69a0322643e382ff10e517ee0ed85fa99f7202c10489a08f4b0bec3d24c95992a246264fc48f193d33c622883d4999310d427a4c9f8912243264ac483124d0f0e1f98be307862c622daccd7056d11ee2be8449077212f42da847a99272e341da4c81814a028c1a54c6590b207e44514c6383f207dc3dd4c3989f2191a61ac4ed09ea131c0e24c1789f6146a60ac9df14e2304e0958a8e88f712f423d456f8ade16025f7c11514f92e863598580923b111c222891c88f7112423d4b9f9072168442f497d8afa25f25bdc94904b12d9e31f864e92fb13ec4be4b2f814e135a4bbc33b0a821652323c57d12ee191a588cbff0b252c26223844912d125fe244897e9593324c584499393260ada4b0c37f173d0df61be846e8c1b19fc30682bd056e03e42ac896108dd2b1e49982f110092aae625887a94c72dbc2114a618c52170252fc5510a15293e2d38838949734144ad4a2798c2117a421c8430c111d460fc875093570a9c1728818932731dc61c45b98b7219ea4bec1f9054e16cc33d8c5892ef0a9c5b34973854e15f434b47518ea220824b7c4f90be9258e0fc829b04a925861b9850e92b713ec28e49498c0a1a1246ac1f91905176630585d89187106426848a188361ee41ed4429885234d244dcc930a35223e22f8d2f191522260fc887e910f16944804885854e111c6324883807a043a43cc0f3023902be0578afe909310641eb4845876e0dcc1f748439682127a40ec2a703e6207241fc449096e2cba40cc101107d1efe20c83d48b5316a43158378894314c425084b50b251ef62238b088f4b0bbc3df82ff10c11e7617a82f110151e6e20c84d48adf15bc2ba857111a91e6608d82d48f131244244888e8cc721f417f87cc8c97121c42442b385660ad401244618aea15cc4594203816a1342057c6630cd5023e167831c8033006405782028033080c047844b095a05846ac8bef0f3a0062047c08f1a8902be05783210f4a11841ed431183f2192a047c08f0f7a0c423c2c1f70eb71fbc2d3880a88c30dbc009802100463402188cd3f011e080c6a383110ac211345ea83da8623023c23082031a8e0c7c3af83b71aaa1a4c27d83050eb6169c45e8b11054e)))) (q (q (ReplayFast.packedGroup 6 0x285c2898a1105820844003838a83af102c203838c831f0f0418285ac813700ec08f4095812a09b404cc01f0429025e18f8ab70639025613680150036007c01d8a0b04e209dc5078a0d012a025c1508246812f282c13b8a0d04fa284c04b831b012a09fc510803b0132287c2c885c908a6135a04cca0b04ee283413f8a210a4a286428b827d1426025c18d8a05060a09c4507803b003609b404a84dd136a00546238a07077a286c04d80e30932326c2f1864507820efc1af8c37142e0e540a28a1c812f282c1388a0f0076006c136809509ba26d413e8a13002a311c5038277141a09fc510801f04960d0c60282b106de03cc2064095941609f4509826d007602541a48277141a09f41878a12812b09fc510841b1432107c50b835f0842287c00a83bd143609dc5068271141e09f4509809b0132025c04a826d01c6007c2c18543048e092c12d83050636282450281d70932326c2ef85e30b5e19dc01584c3136a137c0c743bd84fe288401d841508490dbe2c685230ad50d662c9855f0a4d0bb608d8a02849f065458641a1818e032c1ac418f801a281a01dc03b142e063c1d089b4831f0dbc1de803b8076286c0d08a0303522814031818f049e282c02681a3140e032c0d78a1304fa06c45868a1e83430684503812b136a18d417641a18076286c1fe824f141600340d081a7034a26d45028a1f1426031c23c85d68c6b00ec50d83fd049e282c23b812f140e00340d081a5136a281450980c70bad00ee01d83b1136900ee01d85491441189e062854d141d032606480c506b3281c00689b4849f093c0d18a070c720d64127c24f0c66280a127c24f144200ec4da424f8c4e028c0088b13049e26d4206c12b1405093e0ee81e5141a079c2068a0703420694502831d14260c1c2a58a0d1412283c135824f0f6910362068a030346281c31a8639936a051e508814705d918d62068a0306b3068c1ac8a06881b02c431989b500762884626840c8c670034503812f05d9189e0588214881b28241158632807700ec1b7ca1d186605140d18a0680770d6401d8a0686b3050c508403b86de068c0d081a7034a280c5028a1f14260d64505803b0bae11e41dec39f142d0dbe206836f143e06c4619436f8816100450b839b14350d660958a0700960d6401dc0c5018e00ec5074359834a284c14081a7143e162420681a1140a018c0c780b1013a189410c8c51057e0ccc506420b8a520dba0eccb131369046620f83928077153450d402787f60d741de400d8742285c0068a210c660034510802707fa152450d40278756285401d8a0b001a28840ec83591762009c31c8a0316be046415f862703ae082c10e86338a96283a313cb25141117b61838158865f03c419745cd873a286a2e4c1b30b22149425884d68b5b145c12544dd80a2036405b447380ca09e45bb442584e209dc5078b9b14190e3e1fe83fb071b285c6cd8a18870f03bc08d41d984da09bc1388a0d189e282a02fc02b00b9009e01d8a0b04e2013c1d983ab143a28541ad8135164a2c5450480270762075c10e8a1b07fa03346bd85ad0c6a18e45028b6d0bda2d7c10582bf0592284c0ec8c25141900ee0068a2101ae0a4c02f8214801b14c40068a03070e00ec5074387875628542058359176218e45af80d70c662c4c504801119d2282c13f851303ae08441648a1303f70a1c0d28bb48077035c58980d7075628541ac840b00a2004c01d8a0903f6282c1d98a1d07622ec450d86350c6e03345b68651084a109c1ee8a6509b6287c0d384190f7e35e428b8c29141907ee10e81fb0a2618e45af8cac801b02f451080d70756068c1c3838d141e18cc58a8a09001a0e3c05a8bb4871f01445ca8b991416289411b8a0c871b2884205835901ae0eac50a835b071218dc32881a3019a109c26c81d086b30d6450181a316a90d6623b82ed8766287202ec0c700b909ee20c836e8327019435b4005843a089450489b5000a02f61d88a1a800b144c20580cd032626d41d98b25143a281c27186510c6e0e2c1c6835f000a11cc50c80bd143d064e066827f044a0f6205ec18f032606445028a03095202f40778b52800b0d7c50c835b142a000c002835904ea03341fe804f0ba617442e486550c4e17fc1ee842704f614cc29a851314160bb450f8d9f094a0e145048c2918a22832176c0cd084e09d426d8589143a284c1d48291136a31342e6822b141109ee1ee835f14320d6428b87bf09ba287a11bc3ab142a0e841d88a171472144c1ad86bf04f60bb450841fb8a260d6c205838e83b3076412781fb046e302c5c44a4f949e0bec1798908949f21ac18088808d2720b43494a41949e214a0b8c1711481275e66089d7154604c45354cc1998204cc0a48a66947704cc09f81451475370e224889a94f713e444d4a6994f6050c0988a6894cb370c53283e31435370e1f283df1431138e1fe84e3084d370601e81109b7f1094327863f077936f65b784249977070c3a54763820203fc3b14c07888e301c24e49c381ea059230fc7c10d6a1fa209cc14f0c3d049e65d8cbf027226e409389c29b7701cc082817e9b731114240845c8e4703fc22e47178b4a1c8c62b87169b6f124c606401d801a00741004db5892611b244dc3b911361272680cd01174e09526d9c06d00d60ce43334d1f80de01b42964ceb8a72347c6ba49498892) (ReplayFast.packedGroup 6 0x840028a2104da00040028a210526282c00d828f141a003c0528289141e01345ad82bf0135013611281d8803700040028a210526282c02680ef140a0a54509828f141a0c1c0ed8289141e032400d80b500c6025407180210be217cc5b685dd16ee08ec0ac84030a2e0242002c0930be200040028a0f050a282c02680ef140a0a0c50681db0036018c04a81d70b96026450b8cab046e016c4da40998002001450782851416013400d80ef140a018c04a809303ae172c0d085cc812703bc5028001000a283c1438a130506283418382851416076c00d80b5012a038c0108b6d0bba08ec0ac85170a32024624b83db143100160778a0500020014505829114260a2c5068307012226d40788093063a28441a787d6812708bc5084091800202945e140058122089400289b50742285a048c1d70192006c0778a0500c6025400080b5004200ec1c98a170a26096c107401b800202d405280ef140a02540108015003602440cd81910332287c5038a13162e00346238291144226d45078a0b044a0e4c1ec8a168003008400080930726285a049c09d1442038400d80150076000405b80b90126284c04c8a0b01de281404a8513081602f4503819102a502f605c800d07b226d204ec0e10036005401d8001016e02e40498a130132282c02680ef140a018c07980f1012a008404e81930a2e06fc50c80bd042215ac291834b141a0afc0ed8b5b0be217cc5b6863f16ee08ec0a8836e817b00ec04980bd142506fe29080bd0ad5064e04e8001012625b4509415380c6083c15f8d8e813b038400d80150076000405b80b90126284c04c8a0b009a03bc502806301e603c404a80e30042007c2c685910ad6287c0cd818f1432101424c809d0ba2174c2f08b5f0c8a326c182836f049628345bf8b5a81c3006c00a80010126284c04c8a0b01c2285c1d0839f136a28741128a0f188e051450340e1803600ec0008099141603845108005141e13740a940e181320384505418f8a420a72070c54b141e088c50840bd8b1a0b4c1a540018126284c04c8a0b009a03bc50280950036029c1fc80bd000203840c78a211706108420d8a1b143e28640cd8c491739063e506823702a7063c4da40e18132282c05e8001141a03bc50280f301c2285c20e8417083e287c2598a191442066c24c851902a6200a070c0e11436026450580bd000228341fc8093142601340778a0500c60254071803b03262884210841b143e28640cd8499013a17442f0867316be326c5ad8305057e0d342c18b968327076c1fc80ef140a025465585130bee064c31d819b037e287c1af84191431038605e8001141a0fe405380931426026450580ef140a025400d84111706104c50b8a21143e144c0cd8192817b068450d80bd0c4e26d205ec1a1017900061fc8099141603bc502809501c2066c0c88a1f140e108420e800d1442285c4da85130002063e1138a1081c30fe40498a130132282c02680ef140a018c04a809d0ba2174c2f086750c8a0384510818f082e285c28981cb0a2e14ca0e5c01f061e092a0dfc3f90715063e0778a0500c602541fc80991416013404e85e10ba619140708a2116ee18dc071801f1432054c12583051936287c20e8a170a260d7c1c54153943228841fc8063012a01342e986450ba219d428b81530932287c20e8a170a2614ca0a9c3f907820d7c1ae8a17072e2852070c3f901c6007c20f84210836285c50f8a190932326c1af818e81270264505804d01de2814031809501c6007c0cc8093039603842f0815307f2107c210841b0ba6285c50f8a190c8a126464d835f060e06fc1e041538036005401d80b701c2178404981cb01de28140cc80991416038c010801f04220b040a98a1904ee32c458c8a0d092e17b20a9c02101260b0408c8a17039603bc5028063012a066404c8a0b009a03c4079801b002a00ec05b82110ba6191407086250bc2038c00f835f04e232c42a38a0d0b06162c1838153066615ac0ac833105960b1c27b849b0d2e17941aa817e84e3013401d85170782125c1c6856b0a4609c21c6c58b09ad0b0604981cb01de2814031809503320264505804d004203cc00d8015007602dc10885d30c8a03842f080e3003e287c1608a190932326c1838a0d19620dbe28b83c106be09b2160ca0504ee0a7625683da84ef013428b852504e317ec50642118422287c204826d8232285a108c03b0232285c1fe8a1b0422100c50c4211887211043df853909a9038604981cb01de28140cc8099141601340318095013a0e3c04980ef140a066403180950132282c02681cb013a006c00a803b07f202dc1088a1f0c0e286c61880e101b6281c507829d136908461ff84090b9a285a0e5c015003600ec05c81a1016e105450d409381de28140cc80991416025407180150036007c01d8a21042202e40d080b714361044209840f142e287c50c85130b12126404986990c8614dc35381bf8a2e32c450640938342286c2098a1f081e286424c80930bc219cc0aa84c302de13640df81cb140d084651080ef140a018c04a81990132282c02681d70ba619142e8867516be084450f826d0a26285c6cd839d14320e5c50d849916562852136c5890132282c04a801f007614dc28b8cb1141a327412dc2bf023d084604c8a0b009a03bc5028063012a06640eb8b770c6e17445af8021179a)) (q (ReplayFast.packedGroup 6 0x2d0c1a6428d8a720f340ec8cd103da157c106c28d03410236106808d01a6153a161c00b016a029c05982c28d7f002c2bf859706822c421bbc539098a0bc41bb8ba30ac215fc6ba8c251b2903de07b84ae8d6f155c5d0438d801631c421a84c90542153c29c838d17f914be2978c7718b5107620e882685bb10d42c384f50786034416e85a900262c620bcc2f3037605e2353c00b1a9a2fac6994699851a07b43398b2c84b32f0412c8d748ceb0ee464446738ac234242528bc68b9b002c6cb816318120f3418d82c10a562c5c21c85bb80f60fca1e7c03d08dd0dde26285650abe12ac29082f0865f002c5d4409580161314637809505e313142c942c3879e0d320a1c1430a4d0a7619d85450b2909662818d84821f131427740ad863605a2050c0e70235015e197811a80a70a741618a6f14e501461ad8376802f01cc12c401587fe1732005c0170b4a002c00b86e305e21b3a005c01700ae014c02880150016028422b810f0136049c2dd84e70b4a1b8c3948101147a295423c8a5a8143005c2d287270142124c38340a1815a02840298051026a07240c3809a89ff29a44fb42238cea2afa096c22313b9015653489c7025a275200bc7110e32015c02a84ff0d96005c33986dd05f21a5e55f8aa90ceb144c56246738e161b2a32dc43b0a9d16ae1ba82e889ff1c642b8805500a616ac37482d50dba13fc65b85390b221bc438982a909fa1bfc38386730e3210ec5fb86fd088a17d4359865b0b0119ce23e8707087613b227fc4ff0e3116ae36582090a96005c2d5465b85f21b2a27fc59d0e3d0ef627f83bc8c0b08ac4f640f38cf61a1430c86050c2603ca321c44b160d04e622481388c77106c2c94639876e2bfa07fc0ff1b7118d619c81a08c670f8434f43118622206a035c06b1a19129625284191a11006e26f801a80ef0fec1f0842316de01da311c49308e11776582846e8667066419983070c4617740ab46278892243a312c45308a20092303c5a50fbd17ee2ca84d68917120424587fc88cf100421341a789ea069c276445588ce11522fbcc0d0876324a04ac59709de025427645f381aa106c5fa45f18882153a2f6c505047e14a22efccd50639176620d8d688baf01b44f945d180c61b122e6c02b04422dca00dc3fb0196006c58d431983560c644e142c580323002161c2c5058517263a887cd03ea07dc41045b58802348a2d7c5950116165a2d6c06504de2dda0dfc29b03ea06fa2d4c3f319ce0fba2c4c1f7114e14ba169c449029e0b4a29bc57f098a165a299c3230f0214cc19185370f4d157622781088a6f0c8c3b0831f0ee20aa43a281f7198a1eb2299c76105e21d12297c2f11995148e0a78b8b0c12184430c85e917120d545a5451987620fda286c8710eae053c433450780fe3242280c1f70fcd054e0a9854e89cb106c1e9426d834a09b2097c12f136d138e034826a869335241a444cb8ec61e4407e888c82f3053c6ad8b3702f1130e51481c909dd12ce3c780ff01fa222a24dc567061905661548158891b0aa46414417875e0fda17bc41710ea0bdc3f44425849609aa13ec27d04f22b2a20fcc990955107663082ba882f0bf417987c8812b037c04a44158196138a209c403199d10461ef802683530ff45d840bb805202ea0b6c1a902d904a60948d10881f13343ae440d80f634620a1c4a90285102e0218b48850b0a146214405821204340228c1887f310141ef84df16562d9c35643d986420c8c60143c189522c621c7c28f0a4a2fc2148c29104310ba627c8481071d0aae174832905550efe19382cc877b13e428085a8873b132c5ea438f871e2c9a155c2ab05990b5e16b82d91a56025a04ac41501290e4e2448bee871f317432d438d80fe0f0a0f0c44b0af607820bcc10502f10dbe48d81050f050d3e26684af095606ac2b0859a869b02dc2658543095e12ac07b85610aca34c42cd8c250a5d0d2e247896a86630454107430d85b20b6c148809082572a5453a812b13d10bb60e6812685a70ee4564851a85970aac2fa42c980660ddc6ce8074858f07e433e860b1b56142a064c0c90aca365a160cba90a590a765548abd059229c2149c0fd02021dd2145c7530a0e2ccc0088108851313e42bc855c84ef0aa42da4271814a2ef2136cb5d0b2d096e20783d284771014617423786ea223a108c0e902cd022601e8088841f03f4172814b0bb231ca0edc1f70e8d064e0fb8193057907661e68bc083af141406441cb8396075c4e882211525075e115821d139d072e54689cd044a2a2a0dfcb7b0a15068629c8594833f14f45d7419398ee14320acc1f71905054e135831f1a5a0fca0a3cce5028e123c248896682a301bc20c8c40828f33944c18ce5091a25a20a1c1ad1185026e52c809b028628f409f89c4828704cc09489be828327f40a08a6d026227620a0c143025a272a09ec5610ad20b6209ac9c913ad03ce15481f9061a08d412b8175057503c62408d5081c312242c040d5848214b2064c3cd0a5902f60128b0506f9027606a8086813704f409a8149028102661ff819f0cf1025614a8c448127043465f403b81962f2a006c02d00b90006508800d136a000401d813105d902465a78214801b00340a38a0680b70ff458f401b832a3122000c0011406006c31989b4809b14946b0401b8002280c0988a10800b104c27284d08003) (q (ReplayFast.packedGroup 6 0x28d660783a7182128ce47a8329119d28be1c18c0e945714a4295850307a528a6266815a91872ee42c942e98b4616944b88693123e230c1748938944f067c294406f80de027c21885a8944b34f462584ac9433286468f43d1804a0f441604a2189a22e8a50fcd8507a616640598bd8943b0eac2354a1b961228223a5c1c30e95145627c851494331594694479f8f3e0fba50bc56117ba3652509c3ad074e2ca2243c539090d1d2e0dd874a837b06f450981c30f41285653f85f0942706f43c04a118862201a507c5a112950116022803d1a2928362d883a91a29282e21084d69413069c0e484f4940f057c2564a05984e330c6774a03974a13d24fec8f7046a21524fac6870a1527b64a585a1136106f60de81bb12791e6e3cd84ac8b0b01cc1dc858482930f5c4248bd4826727b43e9413182622b7c0998a74826305240988a76865f14a4295806f065d181630289f513ca089455d460595a6181455840b5816a17ea113c22f045a089c55349f7990e31624f9c47915e527b608a87fe93bb0454467406980d201bc1f849d9956a0b6a4ebc43b181a069c5fd45f7886a0e3427842c38586244a1a3c471087636242fb81a7068d2626244898893ab122447f42c3890224820b2c7270afe247426282f101ee106c1ea82c30042059248ec3390a6d24462bf82f0908b19f43468c8b108a305a480c4350786161a39ec44b0e7a0d8c25845718ae215cc49148c392020dd44884437830a021c21b84f49177366c1f746b789021ada41bccc9030a345240ec3190ad51e7e6cd83b48c4f2474313473d88961cf467742ef86fe1e7a07fc0ff0912230c07f82ef0912169445947ed86ea19d2177c5a501fe12244378921193e1f8a07fc0ff117616943f682ef0aea1604359860b01fe1dfc0d588a48fdb169417785750b021acc30580ff0fda0c8c41b881d11491f460fb887e81ff03fc3d285a50fa2218445b81f718b21a1434086130d72155615b85550b01273e0de88308f2333dc1c9cd910a9d03fe2d285750f4a1604359860b13aa1e4432b839301fe0a4c63940ff8eae03fc43643938aea1e942c086b30c1627543c883930aea1e942c086b30c16273a4eac7a50aea1604359867d0c160c8c4ea87e91066207443a49d598b21ad635a861f03ea205a4e7c5a31a7e20b43f381f70cb124362d288b69217167448548c38b4a24923cfc42f18f60fbc13d8bf68f2321bc0d587768b6b1e7c0dd8d07126d119e21d89ce866f0cdc3c8438d898a0e32066c0cd08cd082e20c820a831f15940c744558196230a18cc563063106ae1728c74815b06ac056436586ca11521bec44d06f9076e17c81da86e309d42da403b832a00ea0c7c371031d230e1fe8bb28f3f1dec0e1879e8b7316e41ea80b30226230a18cc569063236521a5c59d0695189e313890c84db09b42cb4393892627541c9497f892225fa1c9c2ef0725275608e8d93089e11b24e8c5a51929273e2648bf6900f0dfc1fb47bf8f7e201a4e6c383008611c21bdc109004a0dec00549cb803212ba4e4c0fd1a9d231e2b888c6938f010c01248ef891223ba4e2c5a50b3a22fa4e1c0731455231e2b98575118d107e2af841e936f16e46084319898a0c642cb430186023482175cd3710c60bac43a49b581ce2e4a101c0b10405261658c8592883f1594262841f05e125b62b985710b4a248a4b5c5a50b4620c2245c119179a164a0b8c1711ad50cfe19f8541194d10f65c684f5087a1b0a242c48b090925064a089131242250c481892d088a259e27e889a81d72ccc07547278afe0d04393495b8b4a338248dc5a50fd123561a0842c8fd7169c3f548c399de10642dc428b8516368a3e6c3d3004609120f6c1ed0a5516e622585b88ea31d443e647f586820cfc216443f889615aa216c42d087e02da242c7f5090a1fda447c33f016d223619a8337016d210e2ce85a50fe1209e2ce87f090430fcc255807b0c490d3e1568cfd069e025a40dca8308d9200e59f84f4869712241a547df838a30323e4c489092226123c1c78317150b7e15683391aaa0b7c2648caf02360c7400f8cb08f7f169c3f4441d888a041420e47b5888e289c5c54791855a06c40d6809705bd083e0dd820e81e713ec079850a8d33112434c478f854e33121c6c4c707190b161bb84c505891b3e244857301fa323234ccac918cd0d36367834c890f06842c9869904b10cc60de848706611e0e0a788428d1719ec345895a8ee308d45f444638ad6228423183ee8ec716640d28bd88ebb068c08f474785522352394c7290e8e0f841ef8a2e8e8f2bac1f28a328e5328d457a83e315d91c9e26485968b372c2c102859a8e3f01cc0df45dd861e0962005c00b0bb9175e00585d680d7002c035462580161892205c00b081516be00585ae850b002c14242c180160b020a8c00b02a11c660058c96833f002c0cf47138016291205ec00b01791c460058b708e17002c5fe408b8016022a383c00b16210abe00582ae8853002c21442b380160aca37fc00b17311bf60058c428de3002c61546e98016311a150c00b05411b8e0058be6838b002c0e246dd80162ffa367c00b17d502de00580b6804b002c01246cb80162c12362c539048209642c942f398d20bcc66e434f995e0b621a6c00b18690b0e2628d9519e212ba0ecc00b0a72315c1e681d905860a341a7823d0542) (ReplayFast.packedGroup 6 0x157c2e681a08127011c049837f09260bee41b862281270bec02380ff0a7210d42a7837718ae2d941808a0d17f6047c049430196ca1f0c664858710061ba42af85fa85f716743c742df885e0dfc5fb849318f6188c27a827b030a0fc20bbc531108905961bf8346808f16943d2859d02ca00040f881770b460b7c02382f9916a0a9c175ccc51271011e07f81ff03e214e41bb85ed011a0804021804708de0bac1538cc5122a17cc49142eb916217cc45942df938a0a9c339417781fe1674000887d10c234fc1bb81ff19ea1f04120887719e614340b58c7c82cb1d5c17d8757000207c43b282a7198a1df2078c65d01e100060b280010b4a240a000c165105a16940b2887500020b7c0b289210ae61dec2ce8301128e15fc20f892d09121b3c2c088e30d660ce46aa8669034212d40bb8942800305943bd887512420bac00088330d9e0be2046c565136d00060b2877b05d616744a3824d00e603fc3bd8539011a22dc43a892101fa04540008d9314450c0648982c30aa50be618f88e285bf0be43f442378e4e15fc2a18593194e131c4474165860605942d2877310d6275447f882101fa15cc4158c8d063e23620edc48f0aa505f62bf87270a72315c23041658602059415681db0afe0ce411b85a50b463554653842106ea0cdc16f8d3f1ad61344225843f063e361c418814d00e60b1c0fc86b30c1a25b42f2847d0bf205f216fc3011aaa15fc19b8339194e0ab420f82df1b6a15ac1088b3085bf0ce42bf82ad089e190c2ef8097051e0b7a1bac30105d30ce44f0423782ca0c040ed83390afe0dd42d28d55194e12d429881a105d2247431385710aea08dc48a891714f6243a11bc1050d6e08dc49245758eea1adc3bb43758b4a21b443785710d6d076e0b2859d03b6350c2d28d25063e20ec1ba850381fa336a1bacd4706df0dcc1a3c493068d076e2ce8d430b4a25ec1b783750fe207dc66c41658b4a05942ba85030b46181c0ed88e10552140464141db8c0e13ec0ed82a9190607dc39f85b319161a143098d5e8b670dcc3118c7b01f2110c5c586090b6615cc3f141db89f61dac07e81db0fad181e3bf88e50d9e24920b2c5a50c0e15d428183010d320aa40b28c8303ee1cfc3538c8b0d0a184c6ad87e08d4f0dd43f041659a8a245c3bf816506ea04143da89308d3323943b588db09f60dd408281930fad181e2d285030aea167447489510552359464145758b4a140c45284fb06021b843ab88670b3a21f42bf857510da181c40b8d3f0e4e107c19f8d4d054221bc43880b705a614c42f8460790ce167443e8d3f083e21bc438850d0d3115d645287550b4619ec4398b4102ca1ef2281c5a50a05107e225841f1039140e28b83010c0e0c942d1859d0e2e15d40fb86a70a060aa4662857f0a720cfc0d085930682163c49c46a78b3a23a41548673998a2532281c57f0a2e1c5c2d1850311c10d1e60c83471a8d181e28b8301064a168c38b88270afe14e419f81a10b260d0435387e68aeb21f469f857f0a071c9c29c8461867e1a9c2c943018f4a16942308301115e21ac0fb82a7198a2412230c5a508c215d418080ff0b3a140c0fb82a70836168c662860f0c261a0435e850b0a22160427b837306ea11f44a685390a4e24e448a83770ce611aa281c4610aea0c0407f8ca31a7e0ddc29c886f0d6e21b443b81e90cb6082455481f51b12205c12e825888c303fc376859d117e168c45a853906ee118445986b71162362421d8db7098e09642a782830df90c0618086070b4a03fc2ce87f10b461f9c29c83770f6e0c7c32d829f04ba140c6ba47b78e7e187c3db808d13851e3e2d289c5115225343c7883a904307e417d80fd058e0af4359860f0b021a0452f47d18b3a2622240c48111210bce08082f288370b8c3e8420b8aca082a0c7c41b031d118e21f8462849f027c41040cb8196093a3c7c1f90f1d17ce240855281ab03542f983d2892312444c04a1786ea144250ac1f70f1d0d361a6870692db25b42c04077818201da4fdcb1d0e15221e2d188868f7b21ac28687bd10e1111622285b293c315fc0d049b78ce6149a10ecaad043a278224dc565093516e64db8c1118320d8c2dc4897912e303a4f8c1b119dd25761d38da487470e8c1d384ec8aa704142a98d270b01225e3a985b8900715346718802902b1f0c2a747fd967e28523adcce3172108864fd8ac3044208ac56f8ae70a96225a325c5a11029166e4c38997135205dc4ae44178ffa1d6a124c42907ed08161d4841683df07bc2b540b596160924102859b016202d20f7c1ef0d951216242864a93d70d04447441796c6105a28ccb6307561462281c5030a72287c5e0421d955a27ac10e89f08d8b25744cb83b913511a2e3458c588b1f163c2c886a68483090453486c48a8b24244a783b9126500261af80090825150e2a28543016d19962be866491df1244477479389221e4a332c665107d1e4e2448792908f169445a47fd8b4616943f34095821e285c04a4485892212244234217892212243fe41e9842e2c040f48d7488ff121440587ff08fe1fea522c5391782149c2af820c930312244c042658a9e099461f83f7008e0cba106ca45041a230a512c2951449230e29c88c3034127f64fe89a894d735741ba897094d3157c6ba4a659a96252a52cc8bd022a249a522cb0b040a165251cc1a50b2d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c1b4809f06ba27a406c80d7159a2a5413a826f15c62b2c2ec852507ba2c84018802f155229446d381df138d0d760568adb01b62b741ff84d3159a037454a835d026e2942269c36904ea09bc1cc8ae3159619442ec85bd07ba02ec14c869e898305cc543435d80b2028c1ae40ad81b62b741ff80a30982194432785bd0c5e18fc2e180ad159a034c06e80d9145a2a541f0802f14a20d76050812a815b036c56e827304ea09bc56a8acb06ba28b42eb8b2b1756125c24c816f015a2a1a1aec0cf13d2036c56e839715ae00b41ef800d06ba10441bc822b0d15130606d8add0172108c1ef85d68097036c56e8ae107fe012c51680cf01a20e644f4804901b62b741ff80b90c9a11d62e8871902550e6606d8add072b02e4213404b81b62b7457083ff017201841cc8a750096067433c85d30c9a19dc21183dd07ca0f8456b8adb09a6125c2608475072a2b7a1ccc0db15ba2b841ff80b907322a5406b89e900921bb42e88719995e2a1a376c0db15ba02e4326842307ca175e1cb8ad6813327a40148049159a018406d8add07fe02e405283e100ee108c5b9824d04a219343218acb0ba2026461e8a8706362b521ccc06101b62b7457083ff073200ec02483a113d10e6606d8add0172193421183e515ae0e5456f83990bad1a065288adb02de05cc54380e90e6119ce1c78aca8c4b028453a40df825604dc4da8a5081b7036c06f85fb814627a454a845f825604dc22f45d7828a27a222fc0a114a10f5e5438caf14e90d5e0fc8672865731dc5c242318462316a17ec4cd140d0026033800885f712c4659862482d31bc42eb85fa802f05a419587ad114603f445188590dda252c53283d712f2228c42c832b0f5a0bf415e860f0c221a0430185e9002e257c2498a651146216422f82fa802f01cc00b835702fd117e1b98ad1134d0f5e4a589ed14ca228c42c832b0f5a0f5c0dd832b0f5a0bf415e86110cba17a46dd817f12be01c421a8d1510ba0dcc23e845f0b0e13144cc43d791461bb442c432b8e7e0cac0b4c94b0b4e05a44d0432b9022283c4d888a305fa269c6328b850c1e180c3408859129619bc4b189af04661c646ba4169863e1d543a8832712961ce447c83290656234c4d885370a7214fc6a98727133226bc1c682a10646257c1eb87ad02d20ee40a7835315111d563a8832712960c7c47c83290656234c65389b08ea30c7c3a88979114623e417e8cb913151d4617e831f11f2228c19187ad0ea218246af47518c322e240a6814f1332112c6ca89ec85fb0bf440843d182c60f423a3c26f01951cfe19088f88e3313dc28546ed83e62042370caf713e62a02367c78b02ca12ca35bc769020a23122d9c1050b6512a62548d848d6b0d741f1823b14c201d2356c46915550bfe22482fe8d5300445e446a78f761a9c53e8c63103d1a9e4068a7d10a912f622484bd17ad1a6611a8c8f171519be14d866e8ce731e45c2466f83e63402325ca3312790fa66cf83e909d90ace159831c826b047c09a41c38622070c30fc6b50c3e21d40f988328c8704b44f7463b8f4a059231ac7c31b0105de21a81770a9d18362498c1c8b5b0294051834287f702fc2d643f187f60f7c356412f81b6033c1f84129938228ec0978129199904be51d812f13710db61b6848a895b139c6bf84ac827b02dc5b581a50279023e1568caf011d0ac61588b388c0f0ecc50e44618ac211821b2c46506ca0ed22fccbe308d9102656c840915c117ce2bf8d4685eb0bd456342ff896e226a17acd1b05ea0bfa113c42907e5087e10f82268bbf10d464845cd8c961fba17ec2fd129516ce6b185108aeb0aa409c455d8c3214c467c8bac8a87129c5a7422f9b0635d2116c1050ff508a65978b57189a0b64058811a844f291c11789ba843f08a411689bc825b087c113812d13b5087e114821f045a279a28cc14f171114363a9837c89c7041c1c1846e808b124c60e80450601135e0848c0e891f041c51744618aca15a463543c3995e27c41e144478cfa308a079c1f901e510fe4c88926886715fc31a84868787112c3cd434f8afe0ce41a7407d888201f41e14421876e16a220fc3410851102e6a98d4685ff0bfc3e24375876e0dcc64443458a72314c0d08593036610a2196c06d09c50c065a8855d183905960b282218646011a0b2c43102c9024e2b0856501250596023832101fe011c196834502ca0d2c196804701fe0d14110834518e21464180853d0a761f7c38c81c5074e330c68a818b024d0c062a787c316ca31c418084d7074e1ec40c48d14868b31c4629853906ee2d943e18301185a0e9c0d082f90abe1bfc513432d808e03fc1ba8d4684432ca40ff834514260eac5748ac304420cb43a8437598a62d943e18321051a30b451040818102345a17cc433169905460a8863a85831d1c3c4420d881607660118d38812708346ba40478f4a024c18f804701fe0b040ec853901260be41ba85a3118e03fc45585a511c222d43bc892b1272247c0a784f908921aa459e866f096a128c1db835886eb03fc16080470126350417cc5f7071a10d45d18c3b18a50b066a3804702ca011c07f809302be24d44bd88a90b3a16944e284470fe22d844a6415f98e210d41e68b2907e6010403f826704c6153c06482c102be067a049c09312d6024c69f85a50b4607e417c41d998ae14e40ec8cd10aca) (ReplayFast.packedGroup 6 0x2ed2014c00d152a00a41f280c1006209346de8bda8063003454a802907ca0304018816f1b7a2eaa018c00d0faa2a52013c03b13d228b456680270c5e00ec4f48acd145a00cc013c3e50b8a1904328869f00621abc126825115522b8c56581df071e0a3c1238adb0a2e009a019cacd13d201241f2803300c2003454a86370b7a02ec321822b00962944021804d00b22b646b3839f02610166528800d152a0d6c1fe838b00a206a41bc857908ae13e40858d67183e060453a8689150e065c1b88514809b294402480e301ce03a453a8131150e065c1b8839f15b20d6c1fe838b03520de42bc83bd13ea1452025c00d152a049453a8cf51a0500ee51683b307422b7c3168ad8805310041ff8ae301162b82006c003001a27a40148a7502461b0c528402f80062c4a014c00d13d200a4528813b07662b7a014c00d13d2000c34d400d836a016409b81450256294456f80e7001a2b84014811b195e02cc54383611b362b5c56d839b09320fe456e402980b206d40a28adf001a2b8409b8a510256039c0618ad900762a1c0258029021a115c2348cef15ae00b41ad81090ea600f451681730d6a0b241f28adb07ba096c56e4029835e0c840b780b3150e2b8407380c30d5a2b5c016811d057e34140ad80291a76220c24a8a2d1a2a1ad41e98ada80532b641ad802d02de06bc56a80b301622a1c2048ae1032a030c0248457031628b401486b505920c8c0178adb07ba1f32025c059036a117a01dc059036a32bc095402f959609f40174029950e2b54014806115c2012435a8bb115b618dc2398b77159609cc1408acd1afa2b8a017c30700c612ec183806302ae0ccc2f084be80370f945318baa800f0e9c0984003800627a400d8adf026204fc52880a30141000e00183a115b1000e0678a2d01ae2a5400d8adf000e036c56e803b15ae000c1ee83e115b60d8c6cf84a9092e2a1c0b98191005e055407180e5172629d2017c5e30caa1052001c0db15ba0ff406b8a95019e28b400d8adf000e028c22a86510c9e18dc31f85c3005e29440258003071211dc312404b819e28b406b8a95005e294405c80a300ea012c0b78173092e0844543403b81ae2a540678a2d01b62b7405c83e500661154328864f0c6e18bc2e18d7b00a2116403a8a7508ae29440b781d280370ecc01d8a2d01b62b741cf8ad9000e029c052809f13d2013454a86fd00ee017c00d81f1013e029c0528a950dfa2b3406d8add00520d6c04c85c50b8e18dc31786550352016c1bc86af0af214543438c228133139c01480b900ea05bc0e6405f959a2aa402f8b8f006101de1ee8007007628b406d8add07c22b6c1f28ad71b32027c05380a5009a2a5437e8c530d5501360da800c809702e4051802f00ea104c340403b800e033c068800d952a037c4f4400781b62b74570800709b62b7c006839f15b1003605180a5014e036c56e8ae109be2a543718a2d09b62b7c00683e500370e9c56b400d801a2b6c05180a5014e036c56e84df152a1b8c516806101ae27a402480dd159a0ffc00d824d04a609445548acb071e2fc4571851704ea0dc435784b916ea194a00dc0a3014a029c06d8add09be2a543718a2d01ae27a41ff80b91b7a1a7a006c0db15ba137c54a80dd159a028c05280a70dc628b406b89e907fe0d7c1f0800d0c6617142e086370c5235dc25b83ba801b036c56e83e101720294126825304a22aa45658bf10a2e36fa003c0db15ba2b841ff804b15b20034516803b152a035c06e89e9159a00a40038adb07c2026403b829916e5001e06b89e900520374566801b01b62b741ff80b9000e108c5b9864f0c86170c34f824d04a219ca003c0dd159a018402780db15ba0ffc05c80a701460f741f280cb15ae2b2c1b18ca904de0f5428b800716da17fc2e58ca1033629d41c38a86800f09441378363009e08e461481d5000e2aa43898453009a0fec0cd819d150e03bc53a404d8c6e0e2423c83851ace29d201dc061009e036c56e83ff0172013401d864d015a108c4f483e500f30eac56b404d8036036c56e83ff015a27a406c8acd04e609bc56a8acb0732194432786370c7e170c0268adb06be0f846bb823b077611e4543849714ea0c6c0b6404d81b62b7405c80a50a4a032c0188aa903be2fc4026824d0636130403c40cb87ba0f942ec836315ad02b602c81b50146117a00dcae300362b3406c80dd0bf5006e030804f01b62b741ff80b904ea033432686790ba206741eb400d80962b640278ae101b62b7406980d1159a2a540068adb00ce006c57182750195006e56d835f01a22a540698acd019e27a402780db15ba2b84298801b015a2b5a00dc3ff005a0fc41ef8b730ca2193c00d822b0c5e18fc13783790d161042056cadb00ce034454a80d3159a013c06d8add015a1d1c56540ad8082034c06780db15ba02b4130805f93d2190c02f8aa8801b0034056c5bf0caa02b2006c0db15ba0ffc05c800d084d02b606d8add07fe0e52006c0d1019e013c06d8add07fe02e4326847501a62b3413a826f15c62b2c292800d04c62ae2006c0d3159a09bc565827515c6033c4f480db001a2b72025c0db15ba2b841ff804b015a2b6c1b4835d145a033c06989e9159a09d4137839915c62b2c32885d90b7a003603f83ed071e2b5c321800c86bb2b8406d8add07fe0d742e3865507310d76570804b015a)) (q (ReplayFast.packedGroup 6 0x9a02dc3230d4d0106249805b00822264249805b0082260c2248961076e125c04588cf00de268c03a80870afe01dc4d08531114215e428d82a51a1d021e4c183b7092e26942678577097a0064043408b8926260c08a847d134224f4107853310a630e44cf404192c20edc2d38041124e02bc41f40418926351c2d384311422022c629826701a6010445e408b802e169c4b083b7092e124c6a284fd124e22f422484b70af215fc5eb82a511421ee44c2405b8926016c04580991a8a124c69f8d470b4e125c29c8927117a12dc2198ca706462c3c19385750f0102662498d3f0926351c17284970132263425b883f066219843d7860b0cd20c8c43f859b03f2216a04cc5a7002e02642248926813314e41538099013f261c5b087fe813320fc332866109ee19a431c85268117016c2498983134611244cf806f119e226417289a109f2208c30481ab11121e84191885280df124c44c8493133e351c17489a1127a23d42c4880a80b7124c23e805b12b2260c1dc844900ea01bc46788991a8e01dc2988dc30a36268425a86910af235543518087855223d203bc57f194e164c1938339096a23d457e82a9027219c43d0862106460c24429406f88f62694037889880eb124c27d899e80df0a9c172857d08920ee44a48bd70bea14c425a8617077e166202dcdaf0b4e21ec2d3805b0a2e125c2a2878115fe0c8c190866d1072251447386910ee1016e25b84490b3e169c28b8497092603f4198830312a622f438e87830afe239c19c804f9aaa0cdc4fd859480830cfc1518c52804b1e543ac876f091a1e5a007c6b710c9002618f81ff063e01d4045832100de00241e283c900320f0413d800f004a0104333833500b5010600c804119ee364402783eb0a9d01065dd82850725009603a808b063e021c03a808b001200641e483c1063e187c33383390b421724407885703e6227a007c025001e0c7c03a808b064201bc020800900320f241e08667066a09241e2888d067201dc26a407993be04dc5244041804a01d4045800900320f1418f832100de010421a84290a92153414b833b09a9013e07f830300f62a145474041801e01d4045800900320f241e0831f064201bc1fb804f0f9e0102027c00f07ee01d4045800900320f241e08025078a0c7c190806f0a9e0eac027807901ba0e9c09a407b8ec21ebc3d38769193e1d1203cc0b717a61eac4bb404f8a9e0c7c0278c8117a5013e00783f700ea022c004801907920f0418f832100de01061c082b2801f009403a808b001200641e483c1063e0fac027804100f2153c0698ca5001e048203cc7cf063a0ad4090404f80120fac03a808b00320f241e083c5063e0c84037866706722a944464041863e0c842d88025009e034c2f38040809f0c7c03a808b064216c400483eb004a00641e483c100de153c3e782b300f600f4020c1c9024d009603a808b00120f1418f80b1081e2d9421885470a9d002618f832100de10c403a831f064216a4052807900121e4410a81e7067215fc6a985430639002618f807501160c841f985a901a2034c03c854f1a6a14c41f78397017201041b985b100e2125c1ee82fb029a058c04c84a70b16164418983670ad6009427b81d5013e029c05481cb043a013c2da8009114a292c64480650806104c32280ab0ba609bc1038279159d02ae0db81b910e50026027812d03ee064c08180fb0012278c55740a98f7e02a42f2867f197902a605487c117da1f1a054cbf901522fb44b087f6815325843f040a7814e1d042d18744814f072c05387790b461e02053c5b5037e32ea04fc09f0e861df43d181bf0e9d027e04f81cb014e24e42d18a64814f070442881bf1339027e3f5880880f30c7c03a808b064201e204cc4ab1966093a045c3cd143203240eb852b07a2058429e819f085216ea03cc3f3154a16a203ac30f00ea0f3400c827b063e2adc03c8a110bf2181c0c28303136a0b5460a808781fe1a9a03cc075079a006418f83c500f213345b28431196901e61908075079a006413d831f078a01e4141828f0862153a03cc06d048e004400f81eb00f2162c2e74079822202dc214854f0dfa137406983f7074e25746a3857f024204a203bc7fd12b901d603a843107e501d618f8321062a0c3c03a80870b52004421a842b0a9212c42b28561095e33442ca8cb10162135203ac321062a12c422584531b820c7c2d8845100da034c068807b087200941f781e5074e257402f807508fe2934548813713c901d60a3860480bf1a9c2d2861e80b70b4404840599b2621e4237404d8a920cfc2a7841f194d012e3e18b650dfd00ae0628c29005617f2024c9f913fd00ee1558c5519bd00de181880b127a268c42988f50cde2262019c1c50063131417882950b2d009e60989de801b087c5248a53045626fa003cbe1064600da001c003001a2a5400389e9004e04c40d18adf027e00c2003c00707622b72017c10d021203b42354027800e0eb456e40078006009c0068a95005e07240038b63001a2a540d18a75004e27a4098812514a2124c086402f801a2a540e68027800e00340c48a94800f009c56b802f0066001c4f44033804e01e2018cbc514a100be017803113d100be0068a950346046c007802e8063003454a8d6714a2009c56b813f074e2b7a014c01d0419009e516800d152a009c01480a90156) (q (ReplayFast.packedGroup 6 0x36c36a40dd8dbe1c3406f86c70e2a0374076c3230da903a6074806681bf019c03180650dbe0c0c07680ef168e1bcc06f871505d2039206fc0df0daa1b7c06e870c81bf1b7c032830300c603bc5a380de81df1b7c38681f70d9903b60b78067008e1c32074c5a30e1103962ce872081bf0c7c37940678e36037c38d80e50e3603a4364806300c2019c33885eb037605ea033c06300ce128c224872a81d303b4300861901d20c8437b40ed86461b6438d80610e6a321436840e58e5e00c407240e999fe1b92072c5a10e75037e2d3873281bb0184032869481b707e45a340d9808e0254191896a812b24fc2d18d3f03f21e7404a80b3054e169417540959a7e07e43ce80950b4a35ac06c82e9006e0aa417540d98e0a1c2469f8321127600dc27d803500810256126816f008e0c0c2d285a3127e34fc18881ff058e000435980d9004a34fc2bf830303420ba404a8327006e2df449540d9860616042aa855118f1035e36986ef01121b9a067c0230a0a033a068c20103c6033e11f80ca819b0c8c0e640cb8a52139429640bf9a7e2e1401b403988e200e401740bb8eba330c277409b983a00f4180408984120b8c00140578dd216ba027c323039a124c19181cd009e11c4044805708da113c2768b93013502260e684e9074a130c0d1809a809f013c19186a0809f0c8c0e6849301760224027832304e2073418f8a09005e0374008842481770224027832304e20734275802f00220c7c12580be8113013c1918271039a02ec27584e90986068c1d2831f0646022205fc54d04d502262a6826b0496004400f80888177013c18f832304e2073402b849307062fdc50480dd04d6092c00f8b930113042404d4057839a0ea405d404f8646073417780d101122f943114025809e00943e8404f804a25fc4e8802500ae0c0c02785a5064636dc18f81b50ef621d449689c911c5013e4e882ef03fe000405f80fe804b00940658489004a12444e882ef01fe11f405f88a5060600043cb81f1139a03f401782bd06e6335a012c04f0646013c01283030642121416088ee809f009407f80570f2616743e4857f0f12033424280f311de0ce46d9804e819b1e24181831f11de0aa464181f7042d00962ce85a5019e03fc2d289d105de02fc012848910dd02fe2bf87270b4a11f419f834d09121c02012c9d1060611f400081f1139a00bc1b9882f03fe0c7c24480fd0049015e02b80bf12fe00c43e840bf88fa306460880bf0e7a03a41b980f9019a322c18186850c26035c202878902ba2e2c47740d78b3a00c42d280cf891224a2066c4910062032e2ce8489131d02fe23e8c1b00af051c018834a802b10bc00a80570afe356408f84f50766049a00ac057060615fc306842f07ba13643c880bf0006032c1d18d1503121a9436789bf14ae292400a8a5a8197157c018858b0992139c2a78bb517f6338c0c4890080af10bc06280cd0ace015c6a68c710186033c03e80cb1992081409340cf885e03146a68c71018600c406740cd885e0314018861d1a9a030c06680cf8b0e13c406480d11921033621780c51a9a1874061803100fa032c66480c91922034c1d3854f11420fba03ec0a51a9a00c43ef80c900f9032e1c6803109ce037462982dc819302941a283a701a63452062c4c914723562061c70b016e1654143854e817f2d8c1d583f68177035c50440b98e96273c3a4405580aa13fa059c847119d02c662c88a4815f0dfc238842f087a1e7a056c4f9083607dc63c40ab88962d442dc40a9853607d4118402f805e11c2053c2930b42132a015c22b005502662af849a812b0024146408b910e3572043c03d086d01de264858e80eb34bc124406f99f6233a035c3410541016e3c88002806b07e427d82a9046a2e145a389930c1e182401a86030d22186412b82550a3a147c5d680bf02ea0f8c1408407033217ba020c23506062e2c34c855d0c1100de47085a511e900ce0fb8446806300c469a83ad021d00c663784c5006e01040e381811b2a12bc2b0803102a200ca020c4c5006e369c020805b04da02542b084ac80b700dc162810c8083131401b87271aaa044c677810c806f131401b8d550e4e31bc2bf804100660c6429b80310dc61ba402d8bdf1afe007c4ec405b898a355439380f7063214dc488857f1b2a063c229805713b22cbc11481e504d60c92020c0370a7e244201bc377098a01040d2803705e215842558d95003216b40c14037808206941bb80ff18de131429f82950dba1c2c374834301ae0c0c16289cb0432000c2598caf006d01061bb8c6f098a165c2cc85610a7e15042558d9500d61c440e2801901a235fc01083d507460fda01bca53137e28f41128132804f124c020875f0926351c01384931a7e00dc3c28692806f124c0de81cd060634fc23e8a8f0af600dc2d387a101fa0af45218611164604242db80e7029601bc2bf833f189a0b6a01bc493037a07341818a8f0af634fc2258c5f127a249c3c080fd06620af452188bd0c2211a4084833f0bd22a7417e842d02fe2a8403883e514223572013c44b09260c84191848f1452016c18180270afe0cfc0f08da1156601d401b849b1ae900de6a280370b4e239c11a883880eb112c51480a11469009e2498a05004d01be52c85a713ba260a013c30303fe29c401380a50b5a086455e805319da192a013c1d11626) (ReplayFast.packedGroup 6 0xb61bf839b1175001618189d3005a299c15f80510c5618c42ea85bf022e01740a08aa1099e00140d9857f05b1027e0138470812b028408d844f08dd01ee00d893e80ef14e42c9406383b20342030c2ad05ad007600e805b85d20d3a00ec01d00af0afc2d280470ef621d40d582bf0b4a011c18189210c261af403040258b0e057c21a8a1a8037006c0128d450036009402b80ff01c21acc33e8c591a7e168c2d28500804b006c416805b0606009400d804701c21acc30582e90b4625c401b80bf1ab607dc3a0405b8036350202bc01b10590096191801b004725ac04a882c8037006c01880070046038435c8691064616940128c711b661c5c37a870f0dae1bec6338702804b001c00d802301c21acc19185a500821aec32e86b116821ae4348833f0e4e35340188707038a02dc0128627096a117403e843301f20c84074849f029a063406985f10a6225042ab88d9105631b448340239a9a00c407f85390342315c0248593145613240b483210b59006e07d802301c21acc181801b00ae16943bd8749058e1d5a02bc5a5004603843598657006200943138722809314e421a8b87018a030c02b80c909e9008e02383030062169402088b710ea1dec49681050586221200ec0471219006e00d8c71003a000200dc01b067e001c6a6817d01c21acc305867d0e4e0c0c01882a1016e17c403184410a6200040f880490b2e0c7c25a80250b4a01040118941170a155c0794049800207c407086b30c1619f418183390b2213b423e85a50082008c5c285530ed5008e0588874803700c400380ff0342353462b85390b26132403b838d04b2029437840078afe001c024801b0646011c2d288748037012400d807b001e00c42af85391aea149c21d8c5303fe18d400083d300460f62024c007001e15fc02d401b800e01ec007857f0abe006c00b889d0a7235d45c3825d103e21ec08787cb060602a200dc01b0d66001c06d857f0ada0c0c0b284810b01006e007807b000e036c018857f0abe186c33485391aea149c1db863b046621d4431889316062f3c43484b5061e2e8a003c01b000e15fc31d8dad000e036c2bf801b0c7616946c588b68037001c06d857f00920c8c00081f10035012600380db0afe169430f801b8b4a006c02488af116616ac45c40498b4a0b9c1538659198a184448280f10205006e45b8d8b1241001e00b807b01b6003c2bf855f013e14e46ba852716020edc6cd8007086a33ac29c803101120c0c35381ff00362afa003c07b0abe14e4293800f006210ec6298007074e367c5d181fb09e5001e03d800f0062022429c855f0a4e366c1db857f1aea2c0404f801701b6001c00dc3030202120c0018c070a2612d452e8d930dc1001e03d800f0876314c29c855f0a4e366c2bf8d751602027c00b851701b6136400380c1060604045778a550092043412f80c702de28c400d840115e5030629c855f0a4e366c1d9830309062bc2003c4d90b062b9457c8afb080209fc29a863d0c9a109c06380c11402001c51b409f801e00c41a880170afe027c464407b8afe03fc007807b00b710ec00b8303021e016a03dc0df0afe03fc03d88d101ba07dc3e9407b801e0c8c2bf80ff0062005c033835101b6208c30483031b1a01ea06fc57f01fe005c033800f00620d44353830301ba208c304887e81bb15fc07f80db11920bcc45e40db801e00c42bf80fb002e0d4444588c512ea2d843fd400f8afe003c056c0d90d25019e27c84fd1351003e69f8147001e25d4033831f0afe234415389870d4e107432440678606261c65c88f6801f003c18182a7002e13e42bf806710161ffc3fd80ad01be1f740888609056e0c8c63140ad8ff61ffc405832101ba35c2033c0ad002d003e2bf87d3119e232418181f7001e0c8406d400f918a003c033411d804e1252089c015021a02be24980ae822315e4222404d8a9a0132087c86504121f2a085c4cd1aa501ae653806b0a9d040e49185a5002d03ee2d280418fc2244c02081f710d9010648c804111620384359867d1226308c48a40418606244c48a8a1510d900d601a804081ef25ac52040f391d6154c3b640e181ee03842d180f30606169469f82a9126e1f9c663893881e70c0c079896d004b15fc6a6847d004a14e462b81a1046e17c43748c0c81e7169407940f781ee0c0c174802512d903de2d2830301e71674030892881c3169418188dd00c315cc070403580c200d205cc1bd017202542da40ef90861732076c0fd0a45022649a80ed01de265c3af8805002e2254499808902fa0ba4426852f11e502260f4808881df24d40768895132e005c4028d570d0a184c5638895100a07dc5c288f3063e2134444834f1199022644a8017100a022446640ed81da03a607480ef0b4a237a077c2f505521694496892f198a07dc3f2407d867e15fc218861d0e4e1afc6a6807d016d03b607780ed069e03fa076c2f505d207a40b280ec81df0c7c0ff8321000103b644988cb132a022440040e98b4a21c2072c5a7006d037606e874481bf1ffc3a287fb020a35cc61088ad1a26197a06ec22d0f95036e00b88d10fa6219445681f70656355a033cd6f057901964d68031133d018e220850680c3019c2d2830301be1b1c38686df00c61bac076806100ca095c5d3888880c7019c07280dd0dbe0c0c074870d00c60194174817d0de6)))) (q (q (ReplayFast.packedGroup 6 0xc7c005885b0c8e019c00b401b8002229447d80110f5e169c4d1803101da0222008cd4500020c8447d88a506060c8c42d800b03f22e1430980010062022445288fb055226342248289002d003611e853d145500060148023003a006c017800d000215fc29c833f00ee07b400284a50bf2368403c4001801a15fc01780010036008c00e8011020e14e419f80770bf2091410581ec801b006c0028023005e00740068047105900be191800080470c84000c0010052007400685a50d2605f4017400183fe000401c802303fe00fc02181f306060034086878b1491010e01f8303001a1d340ed8840807f07fc0028000807b013c3d8401d803a00a6006895a803b003400e832301fe0384359860b06060c842d288750c3e2e14471401d81fe15fc00d801d00521c9c01d800103fe013c6db403b9a9a00c421a8c710bbe0c9403f80c280530034416402593d6042c05b4023923600361818023001a00940148565089a112c01d80e10d6619f4305803d000207c4288850b06e6156401f804b019601b43658043056e188c69f403f80760384359867d001a00f400081f10a16156430582b7016100ee11080228053008c110800d005200f4000402981c21acc33e8025001a008c0f88cf503b2142c28884f706e631ec02880290096080401f857b0086073406a816b02e100a663d8cf508de138c01d802900c617b40ee857f06420f0c51282d480a30384359867d0a220dcc0128c7b18b2342a025c011003e135c067403b85c20802012c0230442006c4bd80e10d6619f401281f10036285c2d2800d12150096011800d06460002006c0230646001403d803b000a00e4086801b02ca038435986570c16008c18f815f011227440258025040a0e9c68a826700a22e2c5a2800d0fb1014600d80a68077001401c816501c21acc33e802300a20c7c02a8c8b06e600ea02ac60b0f1a334c5c581f70fb50146002807a809710d418f815f19ea09a41328d150a760e9c50183a2807b0c8c011403b9a2a099c0bb40399a86001400d40238076008c5c0804b06060b1c6a18023807200f403e8022807b0c0c02580230b4a00f441582c710d500e6025803901fe0364181863b008e350c1638b80809700e435980e101fe0364181863b008e012c1a580e10add012e21d8347092636dc6c481a7030e304423683e90aca282c2934047803600c45228093008b362420c8ca918f500f601c868d007a00c41818089004215c4224804510ce205c43b8c6709f22294165843310c1011601c82c7105220d4154896e807b182c01c8d430b3a2e043318c7f11d100ee1928039864200745c080470606038435982c7115100be0238057116d00b66d8876080172094005889d005a1e9c07e894503760bdc2c185a700ca02246a7805b11ed002e44e802d0f4e251417b88d1054e06ac3048615130e002c08a82cd041e11f405d835313ae29e2016c02d06461a4c017807d11a222744c389ab000a25d2017c8550d2622741548305005e251439b80390afe1afc219833f016a353425a8849135227f436281c50b362a6433883550c420c2201cc8d1130e25141948855060a227401d82ab1352185c243861b0abe08ba015c46d1822110c2b0802b011100ce2248b350af22cea017c7f9128a169c032402d864223da015c5970b2a005c25a853112cd008643787e3124207dc1818103124e331415388b301c200cc3594005800a02bc0568a11004e026c002837f00b2008423883b3075a049c0c488068043062c5084013863e0014010801301fe0dfc0158059039a00b42d88127007a179c04e8c52805b0eb4403402b86fe11ac2b08569053a00ac1fa8075067a16542cb8525094e0c72015c37f183a00f404e85b10f3d00861bf84930c1a345418f8086802701141bf809f06fe00844038013075e00e2010c03d004e0c02009c11d00b9002e44e88d1133e261c19887a6800b10c41bf80051a5e201c042850d00a22d8c3cf84930106004c365800b06f6039c2f9830c802700144038b6306fe1e7c2498083010a007c4cd86a9003e2d8c0e68461024e046c0d882cf081500161bf8005181e284459482df1a8e00f42bf818b05150016002896100260f6c015881480270df4508801300421b02015c005005628444b0854b17e60f6c0c5850c805700141bf847108de15842b2856908c50016002837f1a5e201c1f783cb00a20f1c5b18517005e00ac306846f0ac21594227852908c208a4047802d05d900ae002837f07de0f2c4038b63005615941b281190a5100ae4038185007a0dfc1f78b630a2e0c0c63d80790a421d6c025818b017200aa017c807005e015203cc32f0a52039c04c405586fe11bc0c58324809707f40c586a8805f00141bf83ef0796201c5b185650a520284403837f1a5e00bc01f800b03ba1182017c8070aca0014294837f1a5e0fbc1e58051078e145c192802d8aca18342278561100e2d8c1bf8d2f06060be404080bd177e07bc109813d0056070c03c402b952e2a3c4e9802b15350016002837f08de0fbc2928d2f005a002c206804b0a9d00b60f28460800b0dfc1f78d2f100e0f2c028802f16a231ec016818b06fe2d6404a85e7007a31440c28b630606115c1ee8b690212038c05c864300aa001454f402f900e0dfc232818b007a00ba050c11906c901761bf84310f3d01462b483cf055d) (ReplayFast.packedGroup 6 0x84006800700262e8c2cb80190b32003c00885310a92002c00f837307de008e02f803a803f002c003867500370014045401380420034003801b0a7206842b0855f001e149c20c85f900261d4c1e9401b80460004010800d000e00942b1831d012e080c5f88247003e1a7402f8053003500962ca85310a92009405180890002001c008800b00be00ec21089f6804b176c00384d0804706b4011802d035a08442538d2b000e003c58e81cf024e0eac2374023800e14e40d0855f028500860108001000e0044005805f0046000402f800b0042004419f857f0a621a2c1198325067235543338337094e0ac4048879880470c0c65383390069008600082e9064900060008c570046068401087f5004601dc62b853918a601ac12e84191781000600080238afe0082000c00100430c7c0064001800e0c0c18f8011002e002c010839d004600d40008027112e027c0128cbc804f0dcc1d38cbd0156009634280811a7e25c43098d5a8047002c18f830300620cfc026802500d6028c03f853107ee0dd411340218022002c00b8067063e0c0c0038089006a07c401380290a7e15242a5815300e201fc011832d13d60dcc6a98cbd013612d40408d3f0cf61a0c154814f0c3217a401980b102f60d540104023804e001c18f83030016004401a81f1005215242a5815300fe14fc044801700ce01a44f58d53096a008a014c0110112164c25a801700ce002c18f8303000e00e2013c007063e0c0c0058011006a07c400b833f00520dcc01385490a9a165419688d48053022465e80811ada022c33d814f077219d45a084a0804f001c008800b002e0c7c01e8029006e0ed423e8027013a116c4b84037863e005c0058011000e00a41818035000200c4044806709160e7c1b5839100d614c401b82d30fda11ac043403d82920c7c1818be10016005c3948029809600a403c858900d900de01b808505fe012a01cc035004700040408d3f0552053c0ac8033004500d6040848d1a7d00962bf839d067e0092018c0430022002c02d8098805b059c58380f5167100ae00b80110016015404c808f0572025200dc0b701650036003800b001a00540fb8d3e802b001c20b400d8016005c45380071a7e002c00a83030836003200ac0b5007100365c28046800f001c018801b017a0e9c00a811303163452003c0070016006c00884fb001a00c4044806500f201ec03a802b009600b41818034805b11244be807c805700c4044800d00ea1124003807b00f2002c00d801109f601b4323834f00f9001e1918031000e0034031806d149e01e4044831f01da012a003c01b0bee0e34016803d000e165a00dc539003600ac5c3831f0bee0e3414f87628057002c00d817d002e13e4191800d0062022403c8075048201b4031807d0892012c1538973029e0ca4185401b801a00c4044800b003601e403a843300f6112403e81f9002e36a430483e68037001462b80071a9a0124018809d001a002c03c8075086601ec03e81f90afa0a9c5bc8016801b0034018808900220ee4015809d000e01142c984b5093a19ac33f800b0a12316400d855a808b00c40448011005614c41dc800b182e1a3c33f83dd191631643f680a1003707dc00d402b8062022400580450a62150429f8539002e004427c8db71b12124c25a85910b16226c6e1802b0886024c075881b038a0422022c045001a0042022c045006202241dc851707ba02a400b857f0ac200c421d8d8918f621240ff879100be0e5c1818223155d02a62ca8db717a2196a022c0450b2a00b46db40458afe005c21d8d8908ce196c263879101520a82006c3dd008a00340608493000d011629c83dd006210cc022800700ee1654243825906760c5c121821b06da005c046c30303fe017c34b40458a720f74018804500ee16542ee8486808b0f740188539011a157c0228526818300c429c808d001a157c0038d750a4e11ac12e8a3e801b00c4120817d1186353400640bd8b0e3324480838d03120b7205dc8fd010502e669f82bb057a0a9c3ce80b78b4e017205ac303170902c669f8081055214641848d6d064603da037cac309c201ba057c01718460c0c42540ad83ea03ba040c0e50105007618183390006190c03785a7003900b601681a5053e2ed202dc15900b500ee4fb83b9011500b60668323005a11045db402d834a0c8c18f83030692153c0188c53052a14fc2c6859101121b8c01d87a9013636241d1872900da020403c81790095004600889b280030004016400b8002002a015c0010055019e00080668153000406b406f800201ba013c001004d005e0008016814f00045cf40a5800210fa050c001109d027e0008a6a813b00041a8409b800214ca04cc0010dcd025600086ee81270004396408f80021c72043c00112d1021600088f08107000447340818002255203ec001118101ee000883c80f3000444040758002255a036c00112110196000872480c700043c34061800221ea02ec0011179016e00086d280b3000441c40578002217a02ac0010db501460008952809f00044b2404b800223b2023c0011159010e00086f8807f00043c0403980021f72017c0010f6500a600087f2804700043ff401d80021fba00dc0010ff50046000894f1a3a2294409801b003a0ce42bf80110062018200ecd450002229446b8813003600c4044898d0892)) (q (ReplayFast.packedGroup 4 0x140038002800b001400585a1001d00160028001005e015c027800b0022000c0038001015a01cc028801709f2143c14d80ee800b0014008c00100220104030800b0202004c18f8059015a02ba009c08300260182008c01500220004454805f00020bcc0524015800225ea008c00112f60c7c004801100270aa4000830310320292008c00111f9003e0308503007d003600581f71151002600088a8800f00041b740039a8e00060008007002e000c006800b060634fc07b85a703f2229c05f400180020c84004400d86460002004c00106460c0c0418061002e016400584f906ad000e1908001802a008400680030012000400380170016017c27c8c230d0a184c69f8d6d01ee022c20d871f00b9000e0088013001e164400380170042003419d833d000210b4148805f060607fc0468ac100060e7c03740118042000462b802a801f003c1b98007011200040058019002234fc6b680f703f216cc4b885850035006600b8021000214e400f400f800e005c01080010032164c2b0800f003a007e0f483591b36023200ec0010016001c010801100be316434286130ece02e200cc021001a14e400c85310a721524009858d0a9614fc0058011000e00840068013067a0224000802b0186007c097829103fe007200fc001000e008a009c0890002) (q (ReplayFast.packedGroup 1 0xc0c0028001063e0044454800d0016020a006c00111520044007800b8006001e0038001001603bc0068276801f0014000831f11f9001600080a70022) (ReplayFast.packedGroup 0 0xc00480010606001c0084001800a0c8400080ba800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19780 : (runProg 6 (evenMask 217) (s19780,get4 s19780 0) p19780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h94 h96 h100 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s19780 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5166 u84 84) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6856,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u7 Z1987 7),Z3527⟩,⟨⟨Z291,(R (R Z5371 u90 90) u124 124),Z291,Z291⟩,⟨(R u7 Z1149 7),(R Z7256 u92 92),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2245,Z3780⟩,⟨⟨(R u12 Z456 12),(R Z5601 u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u12 Z1413 12),(R u57 Z2522 57),(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z679,(R Z5798 u107 107),Z679,Z679⟩,(R u100 Z1751 100),(R (R Z3095 u52 52) u58 58),(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5207 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z6900,Z973,Z973⟩,(R u71 Z2023 71),Z3596⟩,⟨⟨(R u71 Z319 71),(R (R Z5408 u90 90) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),(R Z7448 u92 92),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2319 u46 46) u61 61),Z3830⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5619 u96 96) u107 107) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u126 (R u94 Z1536 94) 126),Z2757,(R Z4467 u96 96)⟩,⟨⟨(R u71 Z733 71),(R (R Z5845 u115 115) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u116 (R u100 Z1854 100) 116),(R u64 (R u62 Z3268 62) 64),(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5271 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R Z7058 u92 92),Z1058,Z1058⟩,(R u120 Z2076 120),Z3665⟩,⟨⟨(R u7 Z338 7),(R Z5462 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1346,(R Z7526 u92 92),Z1346,Z1346⟩,Z2423,Z3868⟩,⟨⟨(R u12 Z562 12),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u12 Z562 12),(R u12 Z562 12)⟩,Z1598,(R u120 Z2860 120),(R Z4914 u84 84)⟩,⟨⟨Z774,Z6744,Z774,Z774⟩,Z1897,Z3372,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5314 u90 90) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z7145,Z1108,Z1108⟩,(R (R Z2162 u46 46) u58 58),Z3718⟩,⟨⟨(R u71 Z370 71),(R Z5514 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1395,(R Z7594 u92 92),Z1395,Z1395⟩,(R u64 Z2471 64),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z641,(R Z5748 u124 124),Z641,Z641⟩,(R u65 Z1689 65),(R u121 Z2956 121),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6799,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1928,Z3446,(R (R Z5117 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5173 u84 84) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z6887,Z926,Z926⟩,(R u7 Z1995 7),Z3563⟩,⟨⟨Z295,(R Z5378 u90 90),Z295,Z295⟩,⟨(R u71 Z1165 71),Z7347,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u12 Z2252 12),Z3786⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5606 u96 96) u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4443 u96 96)⟩,⟨⟨(R u94 Z692 94),(R (R Z5806 u107 107) u114 114),(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1787 u36 36),Z3231,Z5011⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5222 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,(R Z6936 u92 92),Z981,Z981⟩,(R u100 Z2057 100),Z3620⟩,⟨⟨(R u71 Z324 71),(R (R Z5417 u90 90) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z7491 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2336,Z3839⟩,⟨⟨(R u12 Z550 12),(R (R Z5624 u96 96) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1554,(R (R Z2767 u118 118) u125 125),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z5858 u114 114) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1859 100),Z3317,(R Z5046 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5283 u107 107) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R Z7085 u92 92),Z1073,Z1073⟩,(R u57 Z2095 57),Z3677⟩,⟨⟨(R u7 Z342 7),(R (R Z5479 u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z7543,Z1358,Z1358⟩,Z2437,(R Z4115 u124 124)⟩,⟨⟨(R u12 Z566 12),(R (R Z5643 u96 96) u115 115),(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1603 u96 96),(R u120 (R u116 Z2910 116) 120),(R Z4924 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z6760,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1902,Z3382,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5334 u90 90) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1119 94),Z7194,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2177,Z3735⟩,⟨⟨(R u65 Z418 65),(R Z5520 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u12 Z1400 12),(R Z7737 u92 92),(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2489,(R Z4318 u96 96)⟩,⟨⟨Z649,(R (R Z5759 u107 107) u124 124),Z649,Z649⟩,(R u65 Z1698 65),(R u121 Z2963 121),(R Z4964 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6808 u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1951,Z3456,(R (R (R Z5121 u84 84) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z6891 u92 92),Z943,Z943⟩,(R u71 Z2010 71),Z3569⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z7407,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u12 Z2261 12),Z3806⟩,⟨⟨(R Z491 u90 90),(R Z5610 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u94 Z1476 94),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4450 u96 96) u115 115)⟩,⟨⟨(R u7 Z707 7),(R (R Z5816 u107 107) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1792 100),Z3257,Z5020⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5240 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z992 u52 52),(R Z6994 u92 92),(R Z992 u52 52),(R Z992 u52 52)⟩,(R u120 (R u100 Z2068 100) 120),Z3641⟩,⟨⟨(R u71 Z330 71),(R Z5433 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z7497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z3858⟩,⟨⟨(R u12 Z554 12),(R Z5628 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,Z1577,Z2825,(R Z4666 u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z5868 u115 115) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u116 (R u100 Z1863 100) 116),Z3326,Z5053⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5293 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z7097 u92 92),Z1079,Z1079⟩,(R u121 Z2126 121),Z3691⟩,⟨⟨(R u71 Z362 71),(R (R Z5497 u114 114) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,Z7581,Z1385,Z1385⟩,(R Z2449 u107 107),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z615,(R Z5649 u96 96),Z615,Z615⟩,Z1614,(R u57 Z2939 57),Z4933⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6782,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1914,Z3388,(R (R Z5089 u84 84) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5344 u90 90) u96 96),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z7205 u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2188 u110 110) u122 122),Z3741⟩,⟨⟨(R u65 Z427 65),(R (R Z5557 u107 107) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1405,(R Z7750 u92 92),Z1405,Z1405⟩,(R (R Z2504 u110 110) u128 128),(R Z4370 u96 96)⟩,⟨⟨Z653,(R Z5772 u124 124),Z653,Z653⟩,(R u65 Z1704 65),(R u57 Z3020 57),(R Z4977 u124 124)⟩,⟨⟨Z864,Z6832,Z864,Z864⟩,(R Z1973 u118 118),Z3500,(R (R Z5126 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5198 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z6895,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u71 Z2018 71),Z3589⟩,⟨⟨(R u7 Z314 7),(R (R Z5401 u90 90) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1183,Z7428,Z1183,Z1183⟩,Z2310,Z3822⟩,⟨⟨(R Z540 u76 76),(R (R Z5615 u96 96) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1485,Z2735,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z5830 u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1848 100),(R (R Z3261 u125 125) u128 128),(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5245 u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z7017,Z1046,Z1046⟩,(R u120 Z2072 120),Z3649⟩,⟨⟨Z334,(R (R Z5438 u96 96) u115 115),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),Z7516,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2411,Z3862⟩,⟨⟨(R u12 Z558 12),(R (R Z5633 u96 96) u115 115),(R u12 Z558 12),(R u12 Z558 12)⟩,Z1592,(R u120 Z2853 120),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z762,Z6733,Z762,Z762⟩,Z1879,Z3341,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5305 u115 115) u124 124),Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7133 u92 92),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2151,Z3710⟩,⟨⟨(R u71 Z366 71),(R Z5510 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1390 u92 92),(R Z7590 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2454,(R Z4247 u124 124)⟩,⟨⟨Z625,(R Z5736 u124 124),Z625,Z625⟩,Z1659,(R u57 Z2946 57),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u1 Z817 1),Z6790,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1922,Z3433,(R Z5105 u84 84)⟩⟩,⟨⟨⟨Z271,(R (R Z5348 u90 90) u96 96),Z271,Z271⟩,⟨(R u7 Z1143 7),(R Z7238 u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2207,Z3763⟩,⟨⟨Z440,(R (R Z5579 u115 115) u124 124),Z440,Z440⟩,⟨Z1409,Z7798,Z1409,Z1409⟩,(R u57 Z2509 57),(R Z4416 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5781 u115 115) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1735 u36 36),(R u57 Z3032 57),(R Z4984 u96 96)⟩,⟨⟨Z882,(R Z6841 u92 92),Z882,Z882⟩,Z1977,Z3509,(R Z5153 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5168 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z6884,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u7 Z1990 7),Z3531⟩,⟨⟨Z292,(R Z5372 u90 90),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z7297 u92 92),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u12 Z2246 12),Z3782⟩,⟨⟨Z457,(R (R Z5602 u96 96) u114 114),Z457,Z457⟩,(R u12 Z1414 12),(R u121 Z2550 121),(R Z4440 u96 96)⟩,⟨⟨(R u94 Z681 94),(R (R Z5800 u107 107) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,(R u100 Z1753 100),Z3211,(R Z4990 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5209 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,(R Z6907 u92 92),Z975,Z975⟩,(R Z2052 u36 36),Z3608⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z7449 u92 92),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2320 u46 46) u61 61),Z3833⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5620 u96 96) u107 107) u115 115),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u126 (R u94 Z1546 94) 126),Z2758,(R Z4468 u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5848 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 (R u100 Z1856 100) 116),(R u64 (R u62 Z3276 62) 64),(R (R Z5042 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5273,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R Z7072 u92 92),Z1067,Z1067⟩,Z2083,Z3666⟩,⟨⟨(R u7 Z339 7),Z5469,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1347,(R Z7527 u92 92),Z1347,Z1347⟩,Z2425,Z3875⟩,⟨⟨(R u12 Z563 12),(R (R Z5639 u96 96) u114 114),(R u12 Z563 12),(R u12 Z563 12)⟩,(R Z1600 u96 96),Z2865,(R (R Z4916 u84 84) u115 115)⟩,⟨⟨(R u12 Z777 12),Z6749,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1898,Z3373,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5321 u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1110 94),Z7149,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2164,Z3719⟩,⟨⟨Z387,(R (R Z5515 u96 96) u114 114),Z387,Z387⟩,⟨Z1396,(R Z7596 u92 92),Z1396,Z1396⟩,Z2472,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z644,Z5749,Z644,Z644⟩,(R u65 Z1692 65),(R u121 Z2957 121),(R Z4951 u90 90)⟩,⟨⟨(R u65 Z847 65),Z6800,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1931,Z3449,(R (R (R Z5118 u84 84) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5176 u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z6888,Z938,Z938⟩,(R u7 Z1996 7),Z3564⟩,⟨⟨Z296,(R (R Z5380 u90 90) u124 124),Z296,Z296⟩,⟨(R u71 Z1167 71),Z7398,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2254,Z3801⟩,⟨⟨(R Z488 u76 76),(R Z5607 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1470 u30 30) u61 61),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4446 u96 96) u114 114)⟩,⟨⟨(R u94 Z695 94),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1788 u36 36),Z3254,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5236 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z6949 u92 92),Z982,Z982⟩,(R u120 Z2059 120),Z3632⟩,⟨⟨(R u71 Z325 71),Z5424,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z7492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2342 u110 110) u125 125),Z3840⟩,⟨⟨(R u12 Z551 12),(R Z5625 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1557,(R (R Z2769 u118 118) u125 125),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5859 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u116 (R u100 Z1860 100) 116),Z3318,(R Z5047 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5284 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,Z7086,Z1075,Z1075⟩,(R u121 Z2115 121),Z3679⟩,⟨⟨(R u7 Z343 7),(R Z5482 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,(R Z7568 u92 92),Z1359,Z1359⟩,Z2441,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5645 u96 96) u115 115) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,(R Z1604 u96 96),(R u120 (R u116 Z2911 116) 120),Z4930⟩,⟨⟨(R Z806 u76 76),Z6761,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1903,Z3384,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5341 u90 90) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z7198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2183 u110 110) u122 122),Z3737⟩,⟨⟨(R u65 Z421 65),Z5532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1401,(R Z7742 u92 92),Z1401,Z1401⟩,Z2498,(R Z4319 u96 96)⟩,⟨⟨Z650,(R Z5760 u107 107),Z650,Z650⟩,(R u65 Z1700 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4966 u96 96)⟩,⟨⟨(R u65 Z854 65),Z6811,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1954,Z3458,(R (R (R Z5122 u84 84) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5188 u84 84) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z6892,Z954,Z954⟩,(R u71 Z2012 71),Z3570⟩,⟨⟨(R u7 Z306 7),(R (R Z5391 u90 90) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z7412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2279 100),Z3808⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5611 u96 96) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u94 Z1479 94),Z2632,(R Z4454 u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z5821 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1817 u107 107) u115 115),(R (R Z3258 u125 125) u128 128),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5241 u96 96) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z6995 u92 92),Z1023,Z1023⟩,(R u100 Z2069 100),Z3642⟩,⟨⟨(R u71 Z331 71),(R (R Z5434 u96 96) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z7502 u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2347 u125 125),Z3859⟩,⟨⟨(R u12 Z555 12),(R (R Z5630 u96 96) u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1579,(R Z2848 u56 56),(R Z4667 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5871 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u116 (R u100 Z1864 100) 116),Z3327,(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5296 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z7118 u92 92),Z1088,Z1088⟩,(R u121 Z2128 121),Z3694⟩,⟨⟨(R u71 Z363 71),(R (R Z5501 u115 115) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z7584,Z1386,Z1386⟩,(R Z2450 u107 107),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z620,(R (R Z5652 u96 96) u124 124),Z620,Z620⟩,(R u64 Z1615 64),(R u57 Z2940 57),(R Z4935 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6783 u92 92),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1919,Z3390,(R (R Z5100 u84 84) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5345 u90 90) u96 96),Z267,Z267⟩,⟨(R u7 Z1137 7),Z7206,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2194,Z3754⟩,⟨⟨(R u65 Z428 65),(R Z5564 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1406 12),(R Z7753 u92 92),(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R Z2505 u128 128),(R Z4371 u96 96)⟩,⟨⟨Z654,(R Z5775 u114 114),Z654,Z654⟩,Z1712,(R u57 Z3021 57),(R Z4980 u96 96)⟩,⟨⟨Z875,Z6833,Z875,Z875⟩,(R (R Z1974 u110 110) u118 118),Z3501,(R (R Z5146 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5201 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u115 115),Z6896,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u71 Z2019 71),Z3591⟩,⟨⟨(R u7 Z316 7),(R (R Z5404 u90 90) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R Z7434 u92 92),Z1193,Z1193⟩,Z2313,Z3823⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5616 u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1487,(R (R Z2740 u54 54) u61 61),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5837 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1849 100),(R Z3263 u125 125),(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5246 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z7038,Z1049,Z1049⟩,(R u120 (R u100 Z2073 100) 120),Z3651⟩,⟨⟨(R u7 Z335 7),(R Z5439 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7518,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2412,Z3863⟩,⟨⟨(R u12 Z559 12),(R Z5634 u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1594,(R u120 Z2854 120),(R Z4731 u124 124)⟩,⟨⟨(R u12 Z770 12),Z6734,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1893,Z3351,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5308 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1103,(R Z7134 u92 92),Z1103,Z1103⟩,(R (R Z2157 u46 46) u58 58),Z3712⟩,⟨⟨(R u71 Z367 71),(R Z5511 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1391 u92 92),(R Z7591 u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2459,(R Z4248 u124 124)⟩,⟨⟨Z629,(R Z5739 u114 114),Z629,Z629⟩,(R u1 Z1663 1),(R u57 Z2947 57),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u1 Z823 1),Z6793,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1923,Z3437,(R Z5111 u84 84)⟩⟩,⟨⟨⟨Z286,(R (R (R Z5350 u90 90) u96 96) u124 124),Z286,Z286⟩,⟨(R u7 Z1145 7),(R Z7249 u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2212,Z3775⟩,⟨⟨Z446,(R Z5582 u124 124),Z446,Z446⟩,⟨(R u12 Z1410 12),Z7802,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u57 Z2512 57),(R Z4428 u96 96)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5788 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u100 Z1740 100),(R u57 Z3033 57),(R (R Z4985 u96 96) u114 114)⟩,⟨⟨Z885,(R Z6844 u92 92),Z885,Z885⟩,(R u7 Z1981 7),Z3519,(R (R Z5155 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5170 u84 84) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6885,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u7 Z1992 7),Z3534⟩,⟨⟨Z293,(R (R Z5376 u90 90) u114 114),Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z7310 u92 92),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2248,Z3783⟩,⟨⟨Z459,(R (R Z5603 u96 96) u115 115),Z459,Z459⟩,Z1447,(R u121 Z2551 121),(R Z4441 u96 96)⟩,⟨⟨Z689,(R Z5801 u107 107),Z689,Z689⟩,(R Z1763 u114 114),(R u64 Z3219 64),Z5008⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5213 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z6922 u92 92),Z976,Z976⟩,(R (R Z2053 u36 36) u56 56),Z3610⟩,⟨⟨(R u71 Z321 71),(R (R Z5413 u90 90) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z7450 u92 92),Z1235,Z1235⟩,Z2332,Z3835⟩,⟨⟨(R u12 Z548 12),(R (R Z5621 u96 96) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R u94 (R Z1547 u90 90) 94) u96 96),Z2761,(R Z4545 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5852 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1857 100),(R u64 (R u62 Z3277 62) 64),(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5275 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z7078,Z1070,Z1070⟩,(R u57 Z2086 57),Z3670⟩,⟨⟨(R u7 Z340 7),(R Z5471 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1349,(R Z7530 u92 92),Z1349,Z1349⟩,Z2430,Z3881⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z1601 u96 96),Z2866,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z788,(R Z6754 u92 92),Z788,Z788⟩,Z1899,Z3375,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5325 u90 90) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z7158,Z1114,Z1114⟩,Z2166,Z3722⟩,⟨⟨(R u1 Z398 1),(R Z5517 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1397 12),Z7605,(R u12 Z1397 12),(R u12 Z1397 12)⟩,Z2485,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z646,(R Z5752 u124 124),Z646,Z646⟩,(R u65 Z1694 65),(R u121 Z2961 121),(R Z4953 u96 96)⟩,⟨⟨(R u65 Z849 65),Z6802,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1937,Z3454,(R (R Z5119 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z6889,Z940,Z940⟩,(R u7 Z1997 7),Z3566⟩,⟨⟨Z297,(R Z5381 u90 90),Z297,Z297⟩,⟨(R u71 Z1169 71),Z7400,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u12 Z2255 12),Z3803⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5608 u96 96) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2584 u52 52) u58 58),(R (R Z4447 u96 96) u114 114)⟩,⟨⟨(R Z700 u110 110),(R (R Z5812 u107 107) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1790 u36 36),Z3255,Z5017⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5237 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R Z6961 u92 92),Z984,Z984⟩,(R u120 (R u100 Z2062 100) 120),Z3633⟩,⟨⟨(R u71 Z327 71),(R Z5429 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z7494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2344 u110 110) u125 125),Z3841⟩,⟨⟨(R u12 Z552 12),(R (R Z5626 u96 96) u114 114),(R u12 Z552 12),(R u12 Z552 12)⟩,Z1560,(R (R Z2770 u118 118) u125 125),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5862 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 (R u100 Z1861 100) 116),Z3319,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5290 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z7091,Z1076,Z1076⟩,(R u121 Z2117 121),Z3689⟩,⟨⟨(R u7 Z344 7),(R Z5486 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1364,(R Z7578 u92 92),Z1364,Z1364⟩,Z2443,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z599,(R (R Z5646 u96 96) u115 115),Z599,Z599⟩,Z1605,(R u120 (R u116 Z2923 116) 120),(R Z4931 u114 114)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6779,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1905,Z3385,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5342 u90 90) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z7199,Z1129,Z1129⟩,(R (R Z2185 u110 110) u122 122),Z3738⟩,⟨⟨(R u65 Z422 65),(R Z5540 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1402 12),(R Z7743 u92 92),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R (R Z2501 u110 110) u128 128),(R Z4320 u96 96)⟩,⟨⟨Z651,(R Z5766 u124 124),Z651,Z651⟩,(R u65 Z1701 65),Z3018,Z4968⟩,⟨⟨(R u65 Z856 65),Z6814,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1957,Z3489,(R (R Z5123 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5192 u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z6893,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u71 Z2013 71),Z3572⟩,⟨⟨(R u7 Z309 7),(R (R Z5395 u90 90) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z7413 u92 92),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3809⟩,⟨⟨(R u12 Z503 12),(R (R Z5612 u96 96) u115 115),(R u12 Z503 12),(R u12 Z503 12)⟩,(R u94 Z1481 94),(R Z2635 u52 52),(R Z4455 u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5823 u114 114) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1846 100),(R (R Z3259 u125 125) u128 128),(R (R Z5023 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5242 u96 96) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z6996 u92 92),Z1032,Z1032⟩,(R u120 Z2070 120),Z3644⟩,⟨⟨(R u71 Z332 71),(R Z5436 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z7512 u92 92),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3860⟩,⟨⟨(R u12 Z556 12),(R Z5631 u96 96),(R u12 Z556 12),(R u12 Z556 12)⟩,Z1590,(R Z2849 u56 56),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z758,Z6713,Z758,Z758⟩,(R u100 Z1866 100),Z3333,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5301 u114 114) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7130 u92 92),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2131 u107 107),Z3696⟩,⟨⟨(R u71 Z364 71),(R Z5502 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u92 92),(R Z7588 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2452 u107 107),(R Z4203 u96 96)⟩,⟨⟨Z621,(R Z5715 u124 124),Z621,Z621⟩,(R u64 Z1616 64),(R u57 Z2941 57),Z4936⟩,⟨⟨Z811,Z6785,Z811,Z811⟩,Z1920,Z3422,(R Z5101 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5346 u90 90) u96 96) u114 114),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z7217 u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2196,Z3756⟩,⟨⟨(R u65 Z430 65),(R Z5570 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1407,(R Z7754 u92 92),Z1407,Z1407⟩,(R (R Z2506 u110 110) u128 128),(R Z4372 u96 96)⟩,⟨⟨Z657,(R (R Z5777 u114 114) u124 124),Z657,Z657⟩,Z1729,(R u57 Z3022 57),(R Z4981 u96 96)⟩,⟨⟨Z877,Z6835,Z877,Z877⟩,(R (R Z1975 u110 110) u118 118),Z3505,(R (R Z5148 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5204 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z6897,Z971,Z971⟩,(R u71 Z2021 71),Z3593⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R Z7445 u92 92),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2316 u46 46) u61 61),Z3824⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5617 u96 96) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R Z1499 u125 125),(R (R Z2741 u54 54) u61 61),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5838 u114 114) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 (R u100 Z1850 100) 116),(R u64 (R u62 Z3265 62) 64),(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5266 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z7043 u92 92),Z1053,Z1053⟩,(R u100 Z2074 100),Z3661⟩,⟨⟨(R u7 Z336 7),(R (R Z5441 u96 96) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7522 u92 92),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2413,Z3864⟩,⟨⟨(R u12 Z560 12),(R (R Z5636 u96 96) u124 124),(R u12 Z560 12),(R u12 Z560 12)⟩,Z1595,(R u120 Z2855 120),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u12 Z771 12),Z6737,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1894,Z3353,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5309,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u94 Z1104 94),(R Z7136 u92 92),(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R (R Z2159 u46 46) u58 58),Z3713⟩,⟨⟨(R u71 Z368 71),(R (R Z5512 u96 96) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1392 u92 92),(R Z7592 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u64 Z2462 64),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z635,(R (R Z5741 u114 114) u124 124),Z635,Z635⟩,(R u1 Z1666 1),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4947 u90 90) u115 115)⟩,⟨⟨(R u65 Z840 65),Z6795,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1924,Z3443,(R (R Z5113 u84 84) u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z5351 u90 90) u96 96),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z7253 u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2242,Z3776⟩,⟨⟨(R u12 Z452 12),(R Z5586 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,(R u12 Z1411 12),(R u57 Z2518 57),(R Z4430 u96 96)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5794 u107 107) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1743,(R u57 Z3034 57),(R (R Z4986 u96 96) u115 115)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6845 u92 92),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1984 7),Z3521,(R (R Z5158 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5172 u84 84) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z6886,Z924,Z924⟩,(R u7 Z1993 7),Z3548⟩,⟨⟨Z294,(R (R Z5377 u90 90) u115 115),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z7322 u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u12 Z2249 12),Z3784⟩,⟨⟨Z484,(R Z5604 u96 96),Z484,Z484⟩,Z1461,(R (R Z2556 u114 114) u115 115),(R Z4442 u96 96)⟩,⟨⟨(R u94 Z690 94),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1765,(R u64 Z3221 64),(R Z5010 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5220 u124 124),Z35,Z35⟩,⟨Z978,Z6932,Z978,Z978⟩,(R (R Z2055 u36 36) u56 56),Z3613⟩,⟨⟨(R u71 Z322 71),(R Z5414 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z7490,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2334,Z3837⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,Z1553,(R (R Z2766 u118 118) u125 125),(R Z4582 u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u116 (R u100 Z1858 100) 116),(R u64 (R u62 Z3280 62) 64),(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5278 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z7084,Z1072,Z1072⟩,(R u57 Z2089 57),Z3674⟩,⟨⟨(R u7 Z341 7),(R (R Z5476 u107 107) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,Z7539,Z1352,Z1352⟩,Z2435,(R Z4071 u96 96)⟩,⟨⟨(R u12 Z565 12),(R (R Z5642 u96 96) u114 114),(R u12 Z565 12),(R u12 Z565 12)⟩,(R Z1602 u96 96),(R Z2877 u115 115),(R Z4921 u90 90)⟩,⟨⟨Z799,Z6756,Z799,Z799⟩,Z1900,Z3380,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5327 u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1116 94),(R Z7192 u92 92),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2171,Z3733⟩,⟨⟨(R u65 Z415 65),(R (R Z5519 u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R Z7693 u92 92),Z1398,Z1398⟩,Z2487,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z647,(R Z5754 u107 107),Z647,Z647⟩,(R u65 Z1695 65),(R u121 Z2962 121),Z4962⟩,⟨⟨(R u65 Z851 65),Z6807,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1949 u46 46) u54 54),Z3455,(R (R Z5120 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5182 u84 84) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z6890,Z942,Z942⟩,(R u71 Z2007 71),Z3568⟩,⟨⟨Z298,(R (R Z5383 u90 90) u107 107),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z7401 u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u12 Z2258 12),Z3805⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5609 u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u94 Z1475 94),(R (R Z2585 u54 54) u58 58),(R (R Z4448 u96 96) u114 114)⟩,⟨⟨Z705,(R Z5813 u107 107),Z705,Z705⟩,Z1791,Z3256,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5238 u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,(R Z6993 u92 92),Z987,Z987⟩,(R u100 Z2067 100),Z3635⟩,⟨⟨(R u71 Z329 71),(R Z5432 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z7495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2345 u110 110) u125 125),Z3854⟩,⟨⟨(R u12 Z553 12),(R (R Z5627 u96 96) u115 115),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1566,(R Z2771 u125 125),(R Z4643 u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z5864 u115 115) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1862 100),Z3321,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5292 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z7092,Z1077,Z1077⟩,(R u121 Z2119 121),Z3690⟩,⟨⟨(R u71 Z361 71),(R Z5492 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z7579,Z1384,Z1384⟩,(R Z2448 u107 107),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z609,(R (R Z5648 u96 96) u124 124),Z609,Z609⟩,Z1611,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4932 u115 115)⟩,⟨⟨(R Z808 u96 96),Z6780,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1911,Z3386,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z7202,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2187 u110 110) u122 122),Z3739⟩,⟨⟨(R u65 Z424 65),(R Z5552 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1404 12),(R Z7749 u92 92),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R Z2503 u110 110) u128 128),(R Z4364 u124 124)⟩,⟨⟨Z652,Z5770,Z652,Z652⟩,(R u65 Z1703 65),(R u57 Z3019 57),(R Z4970 u107 107)⟩,⟨⟨Z859,(R Z6829 u92 92),Z859,Z859⟩,(R (R Z1971 u110 110) u118 118),Z3498,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5195 u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z6894,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u71 Z2016 71),Z3574⟩,⟨⟨(R u7 Z312 7),(R (R Z5397 u90 90) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1177,(R Z7424 u92 92),Z1177,Z1177⟩,Z2295,Z3818⟩,⟨⟨Z519,(R Z5613 u96 96),Z519,Z519⟩,Z1484,Z2719,(R Z4456 u96 96)⟩,⟨⟨(R u7 Z716 7),(R (R Z5826 u114 114) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 (R u100 Z1847 100) 116),(R (R Z3260 u125 125) u128 128),(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5243 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,Z7009,Z1044,Z1044⟩,Z2071,Z3645⟩,⟨⟨(R u71 Z333 71),(R (R Z5437 u96 96) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7515,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2402,Z3861⟩,⟨⟨(R u12 Z557 12),(R (R Z5632 u96 96) u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1591,Z2851,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z761,Z6731,Z761,Z761⟩,Z1871,Z3337,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5302 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7132 u92 92),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2136,Z3708⟩,⟨⟨(R u71 Z365 71),(R Z5504 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1389 u92 92),(R Z7589 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2453 u107 107),(R Z4204 u96 96)⟩,⟨⟨Z623,(R (R Z5723 u107 107) u124 124),Z623,Z623⟩,(R u64 Z1626 64),(R u57 Z2945 57),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6789,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1921,Z3425,(R (R Z5102 u84 84) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5347 u90 90) u96 96) u115 115),Z270,Z270⟩,⟨(R u7 Z1141 7),Z7223,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2198,Z3757⟩,⟨⟨(R u65 Z431 65),(R (R Z5575 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u12 Z1408 12),(R Z7767 u92 92),(R u12 Z1408 12),(R u12 Z1408 12)⟩,Z2507,(R Z4415 u124 124)⟩,⟨⟨Z663,(R Z5779 u115 115),Z663,Z663⟩,(R Z1734 u36 36),(R u57 Z3030 57),(R (R Z4982 u96 96) u107 107)⟩,⟨⟨Z879,(R Z6840 u92 92),Z879,Z879⟩,(R (R Z1976 u110 110) u118 118),Z3506,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5206 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z6898,Z972,Z972⟩,(R u71 Z2022 71),Z3595⟩,⟨⟨(R u71 Z318 71),(R (R Z5407 u90 90) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z7446 u92 92),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2318 u46 46) u61 61),Z3825⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5618 u96 96) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u126 (R u94 Z1535 94) 126),(R (R Z2744 u54 54) u61 61),(R Z4466 u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5841 u114 114) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u116 (R u100 Z1852 100) 116),(R u64 (R u62 Z3267 62) 64),(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5267,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,Z7049,Z1056,Z1056⟩,(R u120 (R u100 Z2075 100) 120),Z3663⟩,⟨⟨(R u7 Z337 7),(R Z5442 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z7524 u92 92),Z1341,Z1341⟩,Z2418,Z3866⟩,⟨⟨(R u12 Z561 12),(R Z5637 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1597,(R u120 Z2859 120),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z773,(R Z6738 u92 92),Z773,Z773⟩,Z1895,Z3359,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5312 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,Z7137,Z1105,Z1105⟩,(R (R Z2161 u46 46) u58 58),Z3715⟩,⟨⟨(R u71 Z369 71),(R Z5513 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,(R Z7593 u92 92),Z1393,Z1393⟩,Z2463,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z638,(R (R Z5745 u115 115) u124 124),Z638,Z638⟩,(R u1 Z1672 1),(R u121 Z2955 121),(R Z4948 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z6796 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1925,Z3445,(R (R Z5116 u84 84) u96 96)⟩⟩,⟨⟨⟨Z289,(R Z5369 u90 90),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z7254 u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2243,Z3778⟩,⟨⟨(R u12 Z453 12),(R (R Z5599 u96 96) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1412,(R u57 Z2521 57),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5796 u107 107) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u100 Z1749 100),(R u121 Z3057 121),(R Z4987 u96 96)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6847 u92 92),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u7 Z1986 7),Z3524,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19780 ok19780)
