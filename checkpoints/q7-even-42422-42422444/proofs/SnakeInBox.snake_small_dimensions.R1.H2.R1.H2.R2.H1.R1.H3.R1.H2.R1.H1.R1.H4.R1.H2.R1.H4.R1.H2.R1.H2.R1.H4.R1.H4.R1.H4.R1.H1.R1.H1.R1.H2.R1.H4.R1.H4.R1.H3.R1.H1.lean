import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s36185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 7305766430581369323562) (lf 90117)) (node (lf 88521290481808) (lf 12214255644) (lf 88521290481808) (lf 88521290481808)) (node (lf 8043708269824413548682) (lf 8486529217773582450784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 8781559983183671934988) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1138699) (lf 3441023) (lf 1071978764487688286) (lf 1138699)) (node (lf 128654337392778) (lf 9150539923744552026166) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353741) (lf 999903578733396030) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175186128) (lf 8191048005539336503318) (lf 16175186128) (lf 16175186128))) (node (node (lf 7674638256168252833928) (lf 16107233392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 117661435084876) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950489) (lf 7453223270889304653832) (lf 16711950489) (lf 16711950489)) (node (lf 14093884496544902529086) (lf 7305658335394219212826) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349911) (lf 1116976278524887064) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235342531) (lf 8634085144969901506636) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 7674512144379207122956) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 8191102056431446442020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3506533) (lf 1071957878195994672) (lf 1597573)) (node (lf 12013854883) (lf 15435874332) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 9371999957110039068772) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893005) (lf 7453178241490100633620) (lf 893005) (lf 893005))) (node (node (lf 79174300680324) (lf 1138716) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719399) (lf 9150666024534118629430) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 6494001593950499291158) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 136353669906516) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 7010528434717234380808) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 6125057710773940551712) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 14295867589) (lf 8412679184486756958292) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076771388835266596) (lf 6051225687487578062860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 7453340379872779288612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 882809992917844030) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1117015860944044060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 720652914045222924) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 7453223277486374420500) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 1105978) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1080976068271767610) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7453160220494521352200) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7453340372176197894166) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 1008926172627337306) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 125359358771296) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862875) (lf 1071957875511640072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 8191102054232423186464) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 8043744270026546003992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106338197510) (lf 8634058128869695373398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 7305631306099873546252) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 855785095410728998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3449251) (lf 7453376422963449479230) (lf 73735)) (node (lf 7046832165) (lf 116560447045686) (lf 7046832165) (lf 7046832165)) (node (lf 53331750412365) (lf 101166210834470) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 7231979442191768993812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214731785) (lf 14362001419) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 1144034160575987770) (lf 1499315) (lf 1499315)) (node (lf 122609976533143) (lf 6051252706886319079432) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 1071939182069088278) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 1080990363735162982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139650796011694) (lf 139653681234026) (lf 139650796011694) (lf 139650796011694)) (node (lf 9371954918370892693662) (lf 936823496263729160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522841) (lf 999900283084193824) (lf 3522841) (lf 3522841))) (node (node (lf 14966595743) (lf 9371954879332323426328) (lf 14966595743) (lf 14966595743)) (node (lf 1712265) (lf 9372026971011221946454) (lf 1712265) (lf 1712265)) (node (lf 66528037642343) (lf 7453250294686092181516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178833) (lf 7674755353052736733222) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3162463) (lf 882798992432857130) (lf 155655)) (node (lf 1008894837821472912) (lf 123151745237020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478159274122) (lf 9150621011627589025888) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 6493929535256949604372) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 614411) (lf 83564762955787) (lf 614411) (lf 614411)) (node (lf 7315267627) (lf 9150548930943806783542) (lf 7315267627) (lf 7315267627)) (node (lf 16174948497) (lf 5682227753418909384712) (lf 16174948497) (lf 16174948497)) (node (lf 16174940336) (lf 828750302432985110) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 126457528238156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 8781388844198808289288) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204243271902) (lf 828755800259641370) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12416393367) (lf 9150404799263056248856) (lf 12416393367) (lf 12416393367)) (node (lf 46734412128323) (lf 8634103159368411021388) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 7453250307880231714852) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7674701315354766327856) (lf 1204363)) (node (lf 8338730055520019054755) (lf 17046683676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 8855491124144743727206) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 6272613642368306118676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139275) (lf 125353654517788) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 14362001466) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 7453151213295266594824) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 8191102048734865047574) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 1035944471588290644) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 125358687682646) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 765686710423339016) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 131951596797976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295801989) (lf 9150593983432754987092) (lf 14295801989) (lf 14295801989)) (node (lf 15369781412) (lf 828747003226963980) (lf 15369781412) (lf 15369781412)) (node (lf 3473723) (lf 999889284209819684) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 999903583229689918) (lf 9463472261)) (node (lf 819750800901554310) (lf 1144039658134208540) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 909804098797781004) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7010510426915794632724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302663) (lf 125353654517818) (lf 1302663) (lf 1302663)) (node (lf 401455) (lf 1026937269984591930) (lf 401455) (lf 401455)) (node (lf 12618104422856248672326) (lf 8781325793804024987656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 7453367393773962166294) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 1117012563684425818) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 136354475212896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 855758702970912776) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 7453250305681208459296) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 8634040080386325397528) (lf 2214846487) (lf 2214846487)) (node (lf 15503909063) (lf 8634085150467459645526) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941351) (lf 7453223273088327909388) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 936849888703545382) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3187075) (lf 909831585313407038) (lf 1122439)) (node (lf 1333122667527831560) (lf 125356540198966) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12396716465226540220432) (lf 101166881923120) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762097385646) (lf 855765300040679444) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1080989262411497530) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 828750301493461000) (lf 16711868629) (lf 16711868629)) (node (lf 206716307144808) (lf 6493974574551758274586) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1253401) (lf 1117021359777448042) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 8412670172889455689804) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556818512) (lf 5534689831825006821388) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277083) (lf 7453376406470775062560) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 9150611964845915668504) (lf 12819095703) (lf 12819095703)) (node (lf 58829040083011) (lf 8855446081551400173658) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584161893) (lf 792710507210866700) (lf 7584161893) (lf 7584161893)) (node (lf 3342673) (lf 936839988938145830) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 909820590197129258) (lf 286739)) (node (lf 2885984291) (lf 136347495383068) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 9150666047623862812768) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 8191029990041315360788) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 10200743947) (lf 1663115) (lf 1663115)) (node (lf 7315267597) (lf 8486529194683838267446) (lf 7315267597) (lf 7315267597)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 720658410730946582) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 17046683659) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 139651667968076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696388194831515674) (lf 7010510420318724866056) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148553160883421374) (lf 792718203792261146) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094446217) (lf 1053925882802421784) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940561512599404548) (lf 8855473095452583051340) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 6272568601973985820684) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 7453277329477995986980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3391851) (lf 891809490222497840) (lf 1597587)) (node (lf 15369281699) (lf 1080980466318344220) (lf 15369281699) (lf 15369281699)) (node (lf 112713499443340) (lf 9150666053121420951658) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076833871) (lf 7305631310497920057364) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 15435874362) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 6051207670890045292552) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958565) (lf 7010555464011580047382) (lf 958565) (lf 958565))) (node (node (lf 10268876947) (lf 1008923973335646294) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 8191147077034557440008) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7674584212968361459744) (lf 3260681) (lf 3260681))) (node (node (lf 119857371897994) (lf 8412634115505134338072) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311429) (lf 9371972926716181774420) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 8191120071929467584550) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 1071965575314260038) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1117021358502264860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 792721503199559712) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 7453250299084138692628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695903) (lf 139647305891898) (lf 1695903) (lf 1695903)) (node (lf 16107577518) (lf 1117009263874179130) (lf 16107577518) (lf 16107577518)) (node (lf 14430134423) (lf 6493947543058389352456) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 7453376400973216923670) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 1117015862219309152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 131956697071716) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 7674737322161552801800) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 7305703374689027883040) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 8265123213309972791320) (lf 4228112411) (lf 4228112411)) (node (lf 1630405) (lf 8855464093750886432854) (lf 1630405) (lf 1630405)) (node (lf 1108016365720846502) (lf 828753600296828940) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 7231979452087373643814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1071964470836527172) (lf 1122313)) (node (lf 7181131819) (lf 136351656640566) (lf 7181131819) (lf 7181131819)) (node (lf 123709085573325) (lf 104465953677374) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 7674755343157132083220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456909) (lf 15301640203) (lf 11879456909) (lf 11879456909)) (node (lf 1466517) (lf 1080990361923141690) (lf 1466517) (lf 1466517)) (node (lf 16711868569) (lf 7453205256490795139080) (lf 16711868569) (lf 16711868569)) (node (lf 1007723) (lf 7453205266386399789082) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 918817891967795224) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 8412679180088710447180) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 6124985642184786214924) (lf 15101321377) (lf 15101321377)) (node (lf 3440925) (lf 8781559994178788212768) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 9150620972045170425880) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 9150612001129799385178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930564976683) (lf 7231979437793722482700) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473749) (lf 7010555475006696325162) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 909828291610361904) (lf 1106053)) (node (lf 11476967587) (lf 14362001436) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162573) (lf 9150621013826612281444) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194637) (lf 6272586620770541846548) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143932933) (lf 1116976279800709144) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351139264657915916) (lf 8855473083357955145782) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14430150867) (lf 8781280757807751200776) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 7010501420816051503126) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 1053954472319729740) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 8191102041038283653128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 8191210137324945391642) (lf 3227907) (lf 3227907))) (node (node (lf 10805780617) (lf 112160387203096) (lf 10805780617) (lf 10805780617)) (node (lf 15369543875) (lf 9371999943915899535436) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 909828290805055524) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 8781560002974881234992) (lf 1409359877)) (node (lf 6912532515) (lf 1080983764853276700) (lf 6912532515) (lf 6912532515)) (node (lf 5436465223) (lf 675614719150833672) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 720657311219318804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 1026920779927552054) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 17046683706) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 828744803935240200) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 909828289865531414) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 1035945571368353878) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424395685918) (lf 891813890416492552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 9150503878454858579992) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834057990211) (lf 9150639019429028773972) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 6272613637970259607564) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7453277330577507614758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 114361558171728) (lf 13221666949)) (node (lf 3288653833) (lf 1026920777309962294) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 855774097408770084) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485263) (lf 8781442893991406600212) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (node (lf 16107577488) (lf 1026940568519524410) (lf 16107577488) (lf 16107577488)) (node (lf 14430036119) (lf 7453178234893030866952) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 909809595080851478) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1053967666459263076) (lf 118209782161559) (lf 118209782161559)) (node (lf 96114251522628260181950494) (lf 136354877866086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161194702) (lf 7674755336560062316552) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277079) (lf 792721502327144480) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 9150566928849641881624) (lf 6375858207) (lf 6375858207)) (node (lf 1630345) (lf 9371981935014948159574) (lf 1630345) (lf 1630345)) (node (lf 9076870067985174806694) (lf 747674510937079820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 8191210143922015158310) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9731907717) (lf 3539325) (lf 999907975907491910) (lf 9731907717)) (node (lf 129204361715875) (lf 9150503894947532996662) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353743) (lf 12349038696) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 5903651740395191353366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940553) (lf 15436177510) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 1144042956669141050) (lf 12416491669) (lf 12416491669)) (node (lf 2040021) (lf 6493992579054663139336) (lf 2040021) (lf 2040021)) (node (lf 208915397509228) (lf 738675008263716890) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 84122774184073) (lf 1026904284635299864) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 8634058123372137234508) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321))) (node (node (lf 87046200935750735069642768) (lf 9371999915328597213208) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206375243971) (lf 9371999951612480929882) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261412394) (lf 7453376395475658784780) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408215) (lf 909828291207708714) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7453340383171314171946) (lf 155653)) (node (lf 1008894837821472912) (lf 1026920777309929500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 8855464099248444571744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 936825695286984716) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 106507) (lf 3506559) (lf 106507) (lf 106507)) (node (lf 1053937981793255562) (lf 8412679167994082541622) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085556881) (lf 104461859881022) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175186096) (lf 6051252714582900473878) (lf 16175186096) (lf 16175186096))) (node (node (lf 1204243) (lf 16107044875) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 119860458373196) (lf 34638307680279) (lf 34638307680279)) (node (lf 2039961) (lf 7674584199774221926408) (lf 2039961) (lf 2039961)) (node (lf 14093884496544902398014) (lf 7453232287984164061210) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805780631) (lf 1143997876691763224) (lf 10805780631) (lf 10805780631)) (node (lf 14161633475) (lf 8855446073854818779212) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 8191020978444014092300) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 747687705076613156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3539301) (lf 7231979457584931782704) (lf 1138823)) (node (lf 15235080355) (lf 15704342556) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 9150666049822886068324) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7674539170375017906196) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 116557561364508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 9372062982216054931510) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 6493920521460625080328) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 963886877818667092) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 139652204838996) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 7305676339897124077576) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 6272631663363885400096) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369609413) (lf 8486466160781729382484) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304034852) (lf 6125012663782550487052) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 7674701308757696561188) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 891817192172601406) (lf 2483200005)) (node (lf 100617059360931) (lf 1035953265466703900) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 720652914447876108) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 738671709728833556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302667) (lf 475147) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1117004865827602490) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 7674521149379438624776) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 1026940571136852058) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 126458870415456) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 7305766411889671651336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 747685506053357600) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 8265105198911463276568) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736550504854511622) (lf 8855419057754612645974) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526567) (lf 7453205258689818394636) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342661) (lf 882806693175001126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3473785) (lf 891817186803892286) (lf 188423)) (node (lf 7046733833) (lf 117659958689846) (lf 7046733833) (lf 7046733833)) (node (lf 62128917192783) (lf 909818392046288934) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017710) (lf 7453340371076686266388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1117015860944044090) (lf 1466531) (lf 1466531)) (node (lf 135804653068439) (lf 6125039683181291503624) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583272) (lf 6051252716781923729434) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7896026202252887867526) (lf 1117019160754192486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139650796011678) (lf 136355548954736) (lf 139650796011678) (lf 139650796011678)) (node (lf 9371950412022486253726) (lf 999873891047030792) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162395) (lf 101165808025632) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 8486529178191163850776) (lf 10671579287) (lf 10671579287)) (node (lf 114362498449544) (lf 9372062999808240975958) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584161895) (lf 765688909446594572) (lf 7584161895) (lf 7584161895)) (node (lf 3211601) (lf 8191264187117543702566) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 7453376411968333201450) (lf 155659)) (node (lf 123156108083344) (lf 125351036928028) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 9371981940512506298464) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 828744804740546580) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155211) (lf 83572212072472) (lf 1155211) (lf 1155211)) (node (lf 2885984269) (lf 9371909859828724056118) (lf 2885984269) (lf 2885984269)) (node (lf 8855446076609906966672) (lf 5903588682303826657288) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 7010483406417541988374) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 16643981323) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 128656551526476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 6272640657369000624136) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271870) (lf 7453250302382673575962) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88520954912905) (lf 10201022488) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 5903633720499123699724) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 765702103586127908) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3457383) (lf 855780693203468336) (lf 1335435)) (node (lf 1351717) (lf 1008918473160097820) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 9150639029324633423974) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856897071) (lf 6493974571253223391252) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253969) (lf 126453166161948) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 14630469690) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 8191020976244990836744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509573) (lf 1080980468130512980) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 126458199326806) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 828759097586614280) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 7231862355198526914592) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 136349643374616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369543813) (lf 8486529211176512684116) (lf 15369543813) (lf 15369543813)) (node (lf 125909249589412) (lf 7010456379322219577356) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506491) (lf 1071946878650482724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 104465953521726) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1080990361923141660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 76974069186572) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058063) (lf 7453232284685629177876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433735) (lf 128652189450298) (lf 1433735) (lf 1433735)) (node (lf 401425) (lf 1035944469373550650) (lf 401425) (lf 401425)) (node (lf 12618104422856248672278) (lf 5903651732698609958920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114800375) (lf 7674728322658879438870) (lf 17114800375) (lf 17114800375))) (node (node (lf 84022336846697872777953286) (lf 1144034161448697946) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 139653010145376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245099727) (lf 7453367386077380771848) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178773) (lf 828759099197227040) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 8855401009271242670104) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8855446079352376918102) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7674584201973245181964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3219847) (lf 936853183077679166) (lf 1237127)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 909823889604427824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9372022478413690945710) (lf 7453367392674450538516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 1117018059967332410) (lf 1515699) (lf 1515699)) (node (lf 1843415) (lf 7010483398720960593928) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 828750302701420570) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619768341) (lf 1117024658312331376) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293467) (lf 7674755349754201849888) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 9371972893730832941080) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 855785093665898508) (lf 8121032805) (lf 8121032805)) (node (lf 3375445) (lf 999890383721447462) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 8781559999676346351658) (lf 548883)) (node (lf 2886000675) (lf 139646432919580) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 9372026976508780085344) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 675621314945531924) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 1155085) (lf 1155085)) (node (lf 1351139265060618276) (lf 8634103147273783115830) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 5704933443) (lf 7453115184498247565320) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 6125057705276382412822) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 954875280517398604) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 117661971955796) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 7305658325498614562824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 909828290133966874) (lf 3162371) (lf 3162371))) (node (node (lf 10268876937) (lf 1080947480969297944) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565911115702276) (lf 9150621000632472748108) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772442819) (lf 6493929530858903093260) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 792723701350400036) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7674755358550294872112) (lf 1597603)) (node (lf 15369281669) (lf 1117009263874179100) (lf 15369281669) (lf 15369281669)) (node (lf 114362968211596) (lf 9372063010803357253738) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030076833839) (lf 7453205263087864905748) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 12214255627) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 15704342586) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 6124994647185017716744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 7453277321781414592534) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 1008923973604081750) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 139652339056726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 792708308187611144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8191093047033168429088) (lf 3326217) (lf 3326217))) (node (node (lf 119857170497674) (lf 8486421091800106762264) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182341) (lf 8634112170965712289876) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 693631315408535564) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277119) (lf 765703203097755686) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 936859785516154954) (lf 11074117765)) (node (lf 3288653861) (lf 1117024657037197340) (lf 3288653861) (lf 3288653861)) (node (lf 13893198023) (lf 101165808132128) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485287) (lf 7010555462912068419604) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695919) (lf 13691314252) (lf 1695919) (lf 1695919)) (node (lf 131953275027600) (lf 1144030862041055290) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038151) (lf 828747002958528520) (lf 14967038151) (lf 14967038151)) (node (lf 17114783975) (lf 891795196571336726) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279781031942) (lf 1144037459983581280) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 136354743648356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612319) (lf 8191246156226359771144) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 7453277327278972731424) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 8412697165899917639704) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 9371972927815693402198) (lf 13356277897) (lf 13356277897)) (node (lf 1071983720075411622) (lf 7010510422517748121612) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677795333) (lf 3441021) (lf 7674755370644922777670) (lf 1677795333)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595533) (lf 108864000188486) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 8191264177221939052564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 15301959780) (lf 14026940557) (lf 14026940557)) (node (lf 12013838485) (lf 1117019159478976570) (lf 12013838485) (lf 12013838485)) (node (lf 1843413) (lf 8191075019440519381000) (lf 1843413) (lf 1843413)) (node (lf 1007707) (lf 7674566195271317061658) (lf 1007707) (lf 1007707))) (node (node (lf 1261025489527685140) (lf 954846689523630104) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5570617411) (lf 8855401037858544992332) (lf 5570617411) (lf 5570617411)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490077) (lf 8781587015776552484896) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777241) (lf 9371981900930087698456) (lf 53328528777241) (lf 53328528777241)) (node (lf 113813212455107) (lf 9371972930014716657754) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7453340366678639755276) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 7453277332776530870314) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 936849889374634032) (lf 1138821)) (node (lf 12013838499) (lf 14630469660) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 9371981942711529554020) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 925805) (lf 828747003763834900) (lf 925805) (lf 925805))) (node (node (lf 5167620109) (lf 100064886702108) (lf 5167620109) (lf 5167620109)) (node (lf 1351139265060569100) (lf 9150620988537844842550) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7453223278585886048278) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1080976068271767559) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 747672311913824264) (lf 122060489244874) (lf 122060489244874)) (node (lf 3252619) (lf 855768598575562778) (lf 3252619) (lf 3252619))) (node (node (lf 12416458905) (lf 116558433779736) (lf 12416458905) (lf 12416458905)) (node (lf 117111747289283) (lf 9150666036628746534988) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 7453160222693544607756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 101166076461092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3260783) (lf 936845486496284720) (lf 2483101701)) (node (lf 3691372583) (lf 1117012562409111580) (lf 3691372583) (lf 3691372583)) (node (lf 6376005711) (lf 909801899371872264) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 6272631656766815633428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 981896874993221690) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 7010438362724686807048) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479))) (node (node (lf 954846693886673028) (lf 1080981567642140758) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622839) (lf 131956025983066) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 909828288926007304) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 7010510433512864399392) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 9371864807339775852568) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012419) (lf 9150666041026793046100) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427854647335) (lf 6493974566855176880140) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457347) (lf 7674638259462424887334) (lf 3457347) (lf 3457347)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 122058139566174) (lf 13221798021)) (node (lf 7046832167) (lf 1116992771199549494) (lf 7046832167) (lf 7046832167)) (node (lf 16040714439) (lf 90168208719908) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 855785094202769428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1053962166686400570) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 7674539163777948139528) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 8781559988681230073878) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1080989263955099748) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551833775) (lf 139653412798566) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 8191264170624869285896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 8781442900588476366880) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 9371927857734559154200) (lf 10805829787) (lf 10805829787)) (node (lf 1712325) (lf 8855491115348650704982) (lf 1712325) (lf 1712325)) (node (lf 62129454243941) (lf 6494019602851450667020) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391821) (lf 855775195645329446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10268778629) (lf 3359103) (lf 8781650087062056714310) (lf 10268778629)) (node (lf 95668988559498) (lf 8412670160794827784246) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206733) (lf 130854232744046) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510795824) (lf 6125012669280108625942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 15704580202) (lf 11879587985) (lf 11879587985)) (node (lf 1351829) (lf 1117024657037197370) (lf 1351829) (lf 1351829)) (node (lf 1745049) (lf 828752500516749320) (lf 1745049) (lf 1745049)) (node (lf 2089087) (lf 6272640667264605274138) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 1035911484024258584) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235326147) (lf 8855419052257054507084) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 7010510435711887654948) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 9150666008041444212760) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314784459) (lf 9150666044325327929434) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288167125515646877738) (lf 7674755338759085572108) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424599) (lf 999900283755282474) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 7674701312056231444522) (lf 286725)) (node (lf 123156108132504) (lf 1116992771199516700) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634058124478226456714) (lf 9150612004428334268512) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139978) (lf 5682272796012252938260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 3288686629) (lf 8486466144289054965814) (lf 3288686629) (lf 3288686629)) (node (lf 16175079633) (lf 5460866824533992112136) (lf 16175079633) (lf 16175079633)) (node (lf 132507124760752) (lf 6125039690877872898070) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1543675923) (lf 16107266160) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867253227672) (lf 8191093033839028895752) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204310388959) (lf 8191102050933888303130) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462601) (lf 100065759117336) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 666609717644263436) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 6494019616045590200356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3359079) (lf 7305766433879904206896) (lf 1204359)) (node (lf 12013887651) (lf 16107044892) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 9372026978707803340900) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 6051252713483388846100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112159850864778) (lf 117657073008668) (lf 112159850864778) (lf 112159850864778)) (node (lf 7449485359) (lf 13690830906) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 828743704423596040) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7010510428015306260502) (lf 2023603) (lf 2023603))) (node (node (lf 46730922074131) (lf 1008922874092453972) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642742935) (lf 119861129461846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 6493992592248802672672) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 126454038577176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931077) (lf 9150548947436481200212) (lf 13758931077) (lf 13758931077)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 855774096133701668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 909831590682116158) (lf 4630683653)) (node (lf 127005875298467) (lf 1080989262411497500) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 792710508083281932) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 6494001592850987663380) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 1138746) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1144026463994478650) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 8191029983444245594120) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1035947770391609434) (lf 47832447000599) (lf 47832447000599)) (node (lf 32439015923739) (lf 128657893703776) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862871) (lf 7453340364479616499720) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 6494019613846566944800) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 8412679151501408124952) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7674566187574735667212) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3506553) (lf 7674755366246876266558) (lf 319495)) (node (lf 7046832137) (lf 119858981978166) (lf 7046832137) (lf 7046832137)) (node (lf 62128917192781) (lf 909818392448942118) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 7674701299961603538964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 1035953265466703930) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 6272613635771236352008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583272) (lf 6125039693076896153626) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7896026205551489900678) (lf 1080992562489983082) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 139650795946142) (lf 139654083887216) (lf 139650795946142) (lf 139650795946142)) (node (lf 1843297) (lf 8781650052977196253192) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7453340377673756033056) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 8634103130781108699160) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 7010555458514021908492) (lf 8121032807) (lf 8121032807)) (node (lf 3244369) (lf 909818391173873702) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 7674755355251759988778) (lf 286731)) (node (lf 1335331) (lf 128649974464540) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 9150639026026098540640) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 7453160227091591118868) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269899) (lf 819738704125280280) (lf 1269899) (lf 1269899)) (node (lf 7315218445) (lf 8412697182392592056374) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7453205264187376533526) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 16644137080) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 131955086458956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844703002698) (lf 6494001586253917896712) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204243140798) (lf 8191120065332397817882) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715631349909) (lf 918817891968040984) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412128261) (lf 9150611993433217990732) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772475619) (lf 6051207673089068548108) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3539303) (lf 7453367408067613327408) (lf 1597579)) (node (lf 303139) (lf 1053954470104891420) (lf 303139) (lf 303139)) (node (lf 936861435992506508) (lf 9150666050922397696102) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574767) (lf 828750302298767380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385041) (lf 131950724382748) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 15033172026) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 666607518621007880) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 6494019608349008805910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10182728842672787832836) (lf 1117009265149542484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 128657222615126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 7010555456314998652936) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 7305649331493499338784) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 8855464092651374805076) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 7305604284502109274124) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 828755801064947750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 909835988728627270) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1117019159478976540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 909811794976522266) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 747678908983590932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695879) (lf 131950724382778) (lf 1695879) (lf 1695879)) (node (lf 925745) (lf 1053958868151468090) (lf 925745) (lf 925745)) (node (lf 14967038163) (lf 6125012661583527231496) (lf 14967038163) (lf 14967038163)) (node (lf 16712130791) (lf 882787997316579350) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1026943869671735392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7674728314962298044424) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 7010555469509138186272) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 9150548914451132366872) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 738667311682322444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 101166210678822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3375485) (lf 999903577860980798) (lf 1368199)) (node (lf 3959808043) (lf 128655075131446) (lf 3959808043) (lf 3959808043)) (node (lf 12396716473473078755344) (lf 909823890007081008) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1974385) (lf 7674728321559367811092) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 15301640199) (lf 9731940489) (lf 9731940489)) (node (lf 12416606373) (lf 1144039658134208570) (lf 12416606373) (lf 12416606373)) (node (lf 2040023) (lf 7231844327605877866504) (lf 2040023) (lf 2040023)) (node (lf 16712122552) (lf 7010483408616565243930) (lf 16712122552) (lf 16712122552))) (node (node (lf 13745439023113) (lf 1144050654123114616) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 8855392030659290234956) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 5903624713299868942348) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326235) (lf 8191264183819008819232) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 8634112137980363456536) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098345) (lf 909828289194442764) (lf 8121098345) (lf 8121098345)) (node (lf 3391829) (lf 8781650069469870669862) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 936842187961401386) (lf 548899)) (node (lf 6644129827) (lf 13690830876) (lf 6644129827) (lf 6644129827)) (node (lf 59928551710733) (lf 9372063005305799114848) (lf 59928551710733) (lf 59928551710733)) (node (lf 893035) (lf 6051225691885624573972) (lf 893035) (lf 893035))) (node (node (lf 1946296333) (lf 1035911486507892760) (lf 1946296333) (lf 1946296333)) (node (lf 11068532859376584917004) (lf 8855464076158700388406) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 6107619411) (lf 7674476113383164837896) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 6272631657866327261206) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 7453232278088559411208) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 101165405372442) (lf 3187075) (lf 3187075))) (node (node (lf 12416393365) (lf 1116976278525132824) (lf 12416393365) (lf 12416393365)) (node (lf 13758931139) (lf 8855491109851092566092) (lf 13758931139) (lf 13758931139)) (node (lf 15772442787) (lf 828744804203675660) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 8781442902787499622436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 8191264192615101841456) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1080981565829988380) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 9372063014101892137072) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7674566191972782178324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 954863185621057590) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 16107044922) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685190164) (lf 6272568599774962565128) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2023543) (lf 792716004769005590) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 1026938372113596502) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 8781442887394336833544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 738678306798600224) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 8633995044390051610648) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 8855473099850629562452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 6051252709085342334988) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 999910180299456586) (lf 13221601413)) (node (lf 2617548809) (lf 1144046255204073500) (lf 2617548809) (lf 2617548809)) (node (lf 14966972619) (lf 87968782811168) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 7453277320681902964756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 1080981565829988410) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038103) (lf 7010456377123196321800) (lf 14967038103) (lf 14967038103)) (node (lf 17114783959) (lf 7674755344256643710998) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834835) (lf 1035953267949748324) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732696719070832476190) (lf 139653278580836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202699579599) (lf 891787499989942280) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 8634058094784834912280) (lf 4228112407) (lf 4228112407)) (node (lf 1712327) (lf 8855473100950141190230) (lf 1712327) (lf 1712327)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244363) (lf 7453340380972290916390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1677860873) (lf 3473789) (lf 8191264204709729747014) (lf 1677860873)) (node (lf 58827831861283) (lf 8486421108292781178934) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101206735) (lf 111063023394890) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 8781559987581718446100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (node (lf 1515685) (lf 1080992560946430010) (lf 1515685) (lf 1515685)) (node (lf 16711950549) (lf 720650714149552136) (lf 16711950549) (lf 16711950549)) (node (lf 1007675) (lf 8191075029336124031002) (lf 1007675) (lf 1007675))) (node (node (lf 1261025489527668744) (lf 963853888912588824) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 97322144410151951708749891) (lf 9150548943038434689100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101206689) (lf 6493920523659648335884) (lf 15101206689) (lf 15101206689)) (node (lf 3178785) (lf 999887085186564128) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 8855491081263790243864) (lf 53328528777233) (lf 53328528777233)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 8191210129628363997196) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539285) (lf 792726999885283370) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 999900284157935664) (lf 1204357)) (node (lf 15235063971) (lf 15033171996) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386380) (lf 8855491123045232099428) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 7010456383720266088468) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 1105948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9371981917422762115126) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 738672809240461334) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1117004867103031372) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 128657088397396) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 8781397851398063046664) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 8191264180520473935898) (lf 3260675) (lf 3260675))) (node (node (lf 12416393353) (lf 117657945423896) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311491) (lf 9372026965513663807564) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 7674521151578461880332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 7231979450987862016036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 999895881279586352) (lf 4630585349)) (node (lf 6912663591) (lf 1026943867054456860) (lf 6912663591) (lf 6912663591)) (node (lf 7449747535) (lf 909801899774525448) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 6493992585651732906004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302673) (lf 1035927979182309430) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1026932871938015290) (lf 12819226795) (lf 12819226795)) (node (lf 14295802005) (lf 7231799291609604079624) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 101165136936982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1117010364661170262) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 136354072559706) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195735) (lf 999900281473581064) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 7453232291282698944544) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 8634031073187070640152) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 9372026969911710318676) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 828750301761896460) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 8191147093527231856678) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 130854232637544) (lf 7231862348606289805445)) (node (lf 7046750217) (lf 1144014369366425654) (lf 7046750217) (lf 7046750217)) (node (lf 16040845519) (lf 792724801734443046) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 909828289731313684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1080983764853276730) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 8191047997842755108872) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 936831192845123606) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 1117018061242564708) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200551833759) (lf 131957099724906) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 909801898499457032) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326231) (lf 855785095008075808) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 8486511163792654336024) (lf 10805829783) (lf 10805829783)) (node (lf 14027366537) (lf 9150639020528540401750) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 828755799320117260) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 7453376409769309945894) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10268844169) (lf 3383707) (lf 8191291228506517274698) (lf 10268844169)) (node (lf 1053937981793255562) (lf 8486457137089800208438) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948557) (lf 909831586185822270) (lf 16174948557) (lf 16174948557)) (node (lf 13577312604388730732592) (lf 7010456384819777716246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027071633) (lf 15704342539) (lf 14027071633) (lf 14027071633)) (node (lf 101167016476820) (lf 1144050653250650170) (lf 101167016476820) (lf 101167016476820)) (node (lf 2040033) (lf 7010501413119470108680) (lf 2040033) (lf 2040033)) (node (lf 69826438225983) (lf 828753601236353050) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893333) (lf 1053925882802176024) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939)) (node (lf 3326241) (lf 7453232293481722200100) (lf 3326241) (lf 3326241))) (node (node (lf 10625756950164884619280) (lf 9372026936926361485336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206509461699) (lf 9372026973210245202010) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 8191264172823892541452) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490135) (lf 101166479114282) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 7453367404769078444074) (lf 548869)) (node (lf 123156108132496) (lf 475164) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058123378647646346) (lf 9371972933313251541088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857656139946) (lf 6124994653782087483412) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 352267) (lf 1105931) (lf 352267) (lf 352267)) (node (lf 3288686605) (lf 8855401025763917086774) (lf 3288686605) (lf 3288686605)) (node (lf 15101206673) (lf 5534653800828964536328) (lf 15101206673) (lf 15101206673)) (node (lf 132507124760752) (lf 6493974572352735019030) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 16643981319) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161687) (lf 125358016593996) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 738665112659066888) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 6494019610548032061466) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893321) (lf 8412535036313332006936) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 8486529206778466173004) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 8781316788803793485836) (lf 15772459235) (lf 15772459235)) (node (lf 3424553) (lf 7010528450110397169700) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335431) (lf 3408231) (lf 7453340386469849055280) (lf 1335431)) (node (lf 15235113123) (lf 16643981340) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 6125039689778361270292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112159649513604) (lf 119856096296988) (lf 112159649513604) (lf 112159649513604)) (node (lf 3154468903) (lf 14227767354) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7010429355525432049672) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7453232285785140805654) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509587) (lf 1026937272601968724) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 123159664394326) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 8191120055436793167880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 828752502127362080) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 128653061865496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 9150566961834990714964) (lf 15369674949) (lf 15369674949)) (node (lf 15369781444) (lf 6493947545257412608012) (lf 15369781444) (lf 15369781444)) (node (lf 3391803) (lf 936838889426518052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 936853188446388286) (lf 4630814725)) (node (lf 127005875364007) (lf 1117018059967332380) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 855760903269236748) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 828753600833699860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 117657073008698) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 981901273039798330) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 675614717875765256) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 855766399552307222) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 1080983766665396314) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104751532957909034) (lf 131956428636256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 8191210127429340741640) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 828755800662294560) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 8486466127796380549144) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941383) (lf 7010501415318493364236) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3539321) (lf 8191264200311683235902) (lf 581639)) (node (lf 1333122667527847972) (lf 123157516910646) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12396644407632502292496) (lf 91267720347686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372026984762365821102) (lf 8191210134026410508308) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1053967664244621370) (lf 12282388643) (lf 12282388643)) (node (lf 1761493) (lf 6493974564656153624584) (lf 1761493) (lf 1761493)) (node (lf 206716307161204) (lf 6272613645666841002010) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026205551422750854) (lf 1080992562758418538) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019320927797406) (lf 139654620758136) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 1071931485487693832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 855771897110446112) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 8855464059666025971736) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 8634085152666482901082) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642341) (lf 7453277316283856453644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260753) (lf 8781559997477323096102) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8191264189316566958122) (lf 548875)) (node (lf 2617548835) (lf 131948912001052) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162635) (lf 9371999954911015813216) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194667) (lf 7674521155976508391444) (lf 7584194667) (lf 7584194667))) (node (node (lf 1400971) (lf 10201653272) (lf 1400971) (lf 1400971)) (node (lf 3288637453) (lf 9150566945342316298294) (lf 3288637453) (lf 3288637453)) (node (lf 5839167571) (lf 7010393326728413020168) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 8191075027137100775446) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 136353133035596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002650) (lf 828753600028393480) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140203706269886) (lf 7453277323980437848090) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805780629) (lf 1026904284635545624) (lf 10805780629) (lf 10805780629)) (node (lf 11953868503918561476612) (lf 9371972922318135263308) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007363) (lf 6124994649384040972300) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7453376415266868084784) (lf 1335443)) (node (lf 827429) (lf 1117004865827602460) (lf 827429) (lf 827429)) (node (lf 114362968260748) (lf 9372063008604333998182) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438324327) (lf 7010483405318030360596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 136348770959388) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 15301640250) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 5682272789415183171592) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 991349) (lf 7453250300183650320406) (lf 991349) (lf 991349))) (node (node (lf 83418980732527781374738436) (lf 981902375839809622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 7453277314084833198088) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7453223284083444187168) (lf 3227913) (lf 3227913))) (node (node (lf 86871821664394) (lf 7896125281440327368728) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369535652) (lf 7453178237092054122508) (lf 15369535652) (lf 15369535652)) (node (lf 3211583) (lf 7453250308979743342630) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 108864000032838) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1144040757645852700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 909811795379175450) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735759) (lf 6494019607249497178132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433759) (lf 136348770959418) (lf 1433759) (lf 1433759)) (node (lf 11879694480) (lf 1080980466318344250) (lf 11879694480) (lf 11879694480)) (node (lf 14430134471) (lf 6272586614173472079880) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 8781532967083465801750) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546404981246148614) (lf 1080987065200279648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576148527) (lf 128658162139236) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099679) (lf 7453376393276635529224) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 7231916398394055458848) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 9371909843336049639448) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 8486529212276024311894) (lf 14027382981) (lf 14027382981)) (node (lf 1108016365720846534) (lf 6272640659568023879692) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3391869) (lf 909834883848290372) (lf 1630343)) (node (lf 3959775267) (lf 131953610063926) (lf 3959775267) (lf 3959775267)) (node (lf 14027448525) (lf 96765278486576) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913489) (lf 7453376399873705295892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 1466533) (lf 1053968763756265530) (lf 1466533) (lf 1466533)) (node (lf 1761433) (lf 7305631303900850290696) (lf 1761433) (lf 1761433)) (node (lf 1040507) (lf 7305631313796454940698) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 819738698689249304) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 6051198665889813790732) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 909815092638990368) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 8855473066865280729112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291179273090748661770) (lf 8855464095949909688410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 101164465848332) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 828759099868315690) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 855785096081817648) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 14227767324) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 8855473108646722584676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 6125012668180596998164) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143965709) (lf 1080947482781679640) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351139265060618252) (lf 9371972910223507357750) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 5839151123) (lf 8190984947447971807240) (lf 5839151123) (lf 5839151123)) (node (lf 1007715) (lf 6493992586751244533782) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 1035940073810214988) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7674593206973476683784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7453340374375221149722) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 1143997876692008984) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295802051) (lf 9150639015030982262860) (lf 14295802051) (lf 14295802051)) (node (lf 8634112179769926238370) (lf 7010438364923710062604) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375405) (lf 855785095276511268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3539307) (lf 909823888732012592) (lf 872488965)) (node (lf 1368103) (lf 1117010363385823260) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 675614718748180488) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 8191075026037589147668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 16643981370) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 6493929528659879837704) (lf 14295916741) (lf 14295916741)) (node (lf 8523817079) (lf 855785094336987158) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295441557) (lf 1035945571099918422) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 855785093397463048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8855355973274968883224) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 9150621005030519259220) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6125039685380314759180) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 7010555472807673069606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 111063023288394) (lf 11074183301)) (node (lf 7046750245) (lf 1144050653250650140) (lf 7046750245) (lf 7046750245)) (node (lf 16040714443) (lf 87969185464352) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 792714905257377812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 13691347020) (lf 1187857) (lf 1187857)) (node (lf 131953275027600) (lf 1117010363385823290) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577650887) (lf 7305604282303086018568) (lf 16577650887) (lf 16577650887)) (node (lf 17114783927) (lf 8191264178321450680342) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 1053967666190827620) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732696719070564040734) (lf 131956831289446) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699579551) (lf 8781541966586139164680) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 8191147090228696973344) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 8855419023669752184856) (lf 6375596055) (lf 6375596055)) (node (lf 14027382921) (lf 9150621006130030886998) (lf 14027382921) (lf 14027382921)) (node (lf 1108016365720617126) (lf 7674593209172499939340) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260747) (lf 7674701309857208188966) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 8781560015069509140550) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 8855355989767643299894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948559) (lf 111063023444042) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510992464) (lf 999880488116797460) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 1515669) (lf 1117021358502264890) (lf 1515669) (lf 1515669)) (node (lf 15101239449) (lf 6125057697579801018376) (lf 15101239449) (lf 15101239449)) (node (lf 1007725) (lf 7453223280784909303834) (lf 1007725) (lf 1007725))) (node (node (lf 88520954929301) (lf 1008889885857382424) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 8412697194487219961932) (lf 13624713411) (lf 13624713411)) (node (lf 123709957996704) (lf 828743704692031500) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211553) (lf 6494001601647080685604) (lf 3211553) (lf 3211553))) (node (node (lf 10625473221738958618640) (lf 9150638986443679940632) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 120410282221763) (lf 9150639022727563657306) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 855760901994168332) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359063) (lf 855785095679164458) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 101166881767472) (lf 1335429)) (node (lf 11476983971) (lf 15301640220) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 9150639028225121796196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893029) (lf 7305604288900155785236) (lf 893029) (lf 893029))) (node (node (lf 112709673787525) (lf 229387) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 8855491097756464660534) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 6272640665065582018582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1144026464867303500) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 131955623329876) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 828755799051681800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 909811794104107034) (lf 3318163) (lf 3318163))) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182403) (lf 9372062994310682837068) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 675616916899020812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 7305766427282834440228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1071953475720249392) (lf 1409392645)) (node (lf 56628540137507) (lf 1080987063388209180) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 693631316683603980) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 7010501419716539875348) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1053954470104891450) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800679) (lf 7231979443291280621590) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238247673875) (lf 1144031961552699403) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622809) (lf 139652607492186) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 101164197412872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 7674593220167616217120) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 9150539907251877609496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027664488512300269574) (lf 8412697199984778100822) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 7010483400919983849484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 792724800862027814) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3424633) (lf 882809987549134910) (lf 1105927)) (node (lf 3288637449) (lf 112162400469046) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 101166210785318) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 101165002719252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 14362402902) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 1117012562409111610) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 8781343808202534502408) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957162926262) (lf 999881587628425238) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6715326495144419672198) (lf 1053968765970890854) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015575691422) (lf 136355146301546) (lf 105015575691422) (lf 105015575691422)) (node (lf 9371954918371161129118) (lf 8781559980984648679432) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 909828290536620064) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 9150593950447406153752) (lf 12819112095) (lf 12819112095)) (node (lf 1613961) (lf 9371999949413457674326) (lf 1613961) (lf 1613961)) (node (lf 7047274597) (lf 7010528436916257636364) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 8191246172719034187814) (lf 3490125) (lf 3490125)))) (node (node (node (lf 684626317392527492) (lf 3408255) (lf 8781650089261079969866) (lf 684626317392527492)) (node (lf 128654538793098) (lf 8855392018564662329398) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027432081) (lf 909831586588475454) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 7453178242589612261398) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 15704612970) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 7305649318299359805448) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902529118) (lf 7010510430214329516058) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88520954929289) (lf 1080947480969052184) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559))) (node (node (lf 123705863905425) (lf 9372062965723380514840) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314768067) (lf 9372063002007264231514) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 909804097522712588) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359067) (lf 7231979454286396899370) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e04681e7240148460ee80d4a41f085c11a517fa2fe09da84dc08f2135483655a8b6506a229ba905c0eb087602da904c04910111d163a280b6a40f06148be5205809a20228e2c0652389480e07f844d01a9480607f91ff889e03528fec15f003a46228edc17900fd1d46096883d0ea11d0e03080b700c21d0c42c875723b6052a8fdc67308d147e60439172a3ef1c6c39551e780c2022439091e6a3eb1f143e351dd86e247725f3cbf917ce14b45e051f38f8e1f4e43587d2a3e3023c15980d4880b0244202515181e203523e4c0b722a2053239fc0b70e7e1d0c43488590e561f2403b8007077d47be19283688813024420451ed80da0ad406a51eb83a20214084830522e547a613b80110349479e21b806106e20f028f2c0610781478e3f084688e931d2405b51e185f20cc28efc06102de05328eec5f307e1476e17f8248a3b3159c85451d7a2ea1f928eac7210785474e144909ca3a31cfc05b51c7a38e02da427c871109e1a7a8e7c34306a5473619c8330a397018401e8076a24b033c0649124a393159c23551c78e8a1ece41e87b2a38b04240e7808706860c140d291b122a61d9a89fc017016e44fc38b51c3901e1e52141c08f0505470615c866aa37f01ac0f584d502c11f0642c87c0a37b043c8c147cf8f6e1f3a8ddc741016d45061a180b722820692854c0b708d642a439f51b985721a028dbc03900c203840db8077236b462c096514b842e452a8d9d1750e7146c6084814aa35f1254293850ea35b149c603519980da46628d5c1e5056e0d928cac6af232946a643f87a790e21e9a8d3d1530ef1469641e8792a3471fa43db873ca34303c4167519f811603c48b3519d856a0922372c6e523371be442e887110dd1e264258788a2af02f406491568dcf1abc24886e68e4f1c9c3f95199856a44928cbc8130ad5465635b86e4900321c44005193a2a61e4242fc86110bd1d1e3a380b6a3231ff440b88828fdb21c43f647038d8214b4381518f8bba425a8c6c0ef229921ee43e887b2225462e3a6886b0e59462607a817f00fd461e22880d4a30b11742af516181da4582895c0bd018644aa8c1c06b03d20c640af5181832e03d4100511d832e44728bfc0b7227e1e3a3c6c8690f1945f6076807ea2f7084c2dc8240a2f321643c051778ef245d642c872ea2e7018c05b915102a51e9643e87a4a2e303f48b7c57504111cde4358736a13b1a7c37c909d109945b68b48702a2d71abc88991698df2427443d512f8d3e44bc40c516780a602828b2c86b0f1d458e0e381b9016e027439f88690e694586045804901411c863e780b70e421d228afc743016d457605b83c10e86456e42c87c8a2b30dc426283c4a2af012c03f5155889603528a7d14f016d454e42c8756a2a31d5c42c8742a29f1d14865814aa29b022c895475390d21d4a896c0b7225a1caa8a5c2c1229301b418b8248a28f20f43b45145839e052a8a1c06900fd1f16435876485070864141471b90d21f1238ac43900ce074c05b873f0e861c5438d87e10f92119c29383bea2831d9489fc86b0e8106c604681b0a27b02f41674783821e057a3acc759107a1e0a89dc75310d21caa89cc1f7025a1ddc89bc86b0e9944be43e884ca187023c89747858122430a38fc71f0f0944d6024807ea26721fc418c871106144c63c280b70e3e1d1a897c2bd04fd06d60468117036944b6434873ea25701440505129817a02fc1b4512780da0b04892c2170491448e19d86ec909301b4160821704951c963928848a2431adc380911fa11e1b8a88ec0f500fd446e22f842a86c702340da436186c6033c1b047a38c921c2a394c7290f45446611082230d591b9e25887f30dce1c9e3938864a22f07cc2b5511582b20cca0dfc1a3037d444e35b9104a22307b41b2910f81a61582886d0c50069442e3618702a21315a4883c7ed10e22042882c6ef0e05440e22f8680a2031abc37350ff828a0c32428c8510d3d43f63b887ef90c21fba87dc6cb0e151d7e393875ea1f3201c40b87aaa1ef1fac87ac87d0ffd43ce07d82ce8e471c8c3d0830ca1e3143c34f880310c22142877c7eb0fef21f43fb50ed8d5a43ae01780310b2d43a636481450995439e15e827aa1cb0aec13e50e3871e005c3de88690e2543861fd842aa1bf1b8c86ec5691027217c4308812a1b7086413d50d989c2137409050d780d203dc03f50a586fa429286ac09108a60df420450d38bca2bc2868c45903d613842ad50cf8182034410150cd8f96432e41e8758a193031c0668034a18f1be440e886110e5431610d821d0d59430e22a8408a18303d40ee817f040142fe3408689057242f622e80d4a177045425550b9889e42de0f0855aa16b0bcc35650b381ea07740bf8202901303d4034819700fd082e4348808840b082c05e8204a163033c10350af81f60b5a856c46721571f14854c8690fc1429e15c8668a14b024422984008abb02441bb90a48ab315740688558a14b108c2258400a14708cc1188034a143143484fc6f90ffe427643e886ca1370afc13f5099843e09ea84bc6af0dca167c42e881b90e2206a84ac29321271be43cd884b10e9424637983eb0a21121e23a848701a9423e42d908d90fa21ea845c6af0d761b9a844c6a70d4617542e782c30491421e35786bd0dcd421624e849f0069420e3798527092a1432371c6af0dc5) (ReplayFast.packedGroup 6 0xdd63dd8374802f1c7400b47198e32005a38bc717002d1c4e3898016a35f0d0c0e882a906a545160848063228946760e3924aa31303b40249142a30301b48ce517d8de646ba381c6ef0e05459e0ef9180a1cb023c87250e7811e439a86dc08f21b510060488400814f022c053424980da0922201c0910805101e048840684a301b4128424d80da0932125c06d0495093e036824e84f7023c13d427d811e09f213fc08f04fd426604790988503023c140415f80d6057a0b2c06b02c9059e03581668147022c05140a5811602920b1c06b02c505860358160835f02340d741b3811a06ca3cac17b23790856162918680ff085403f8fd5204e400c9059027247a1e540c290448f2b0124035917c816f01ac024918880ff085403f80b722ce3c3c7dc8ff31bce02140e882ad0686084c13b8795101e1dac8f49019244e3d4c9258e550516493e17c8f90a44f01ac0ee818102bd459e913924304b20a1c64947ff995206ec649478383ba01ac0bb8782816f085405b8f0f1f723fcc04281d106860ab410982770f2a203c3b590190ffe3d4c9258e5502f6492c72a810f00d6459a925c085020e06dc0d247ff80d607740c087fe816f01fc05b921fa4863eba3cdc59300691e3e17c8f888e9b21ac3a6812c8e83212c3cd40b780fe085490f80b72496493c3c7874102f64882925c2a31a2a3c0c79e80e303a20d0c9208e4b02f63f1a05bc0b72496493e12c8cd8a49b0be477b524b80d61e3c3a0810f22cf44ac0af478f8546084c0839207036e0964678474184b232a205bc087054601ac68a8f031e7a038c0e883432482392c087815f02c602f40f58fe3016e21ac3c79166816f01843a080b7088a13647ee524182e206dc3b281f6a43f01fc10a924b2482060490f524b842a4904922c1811f8d49060ee806b0fff1ffc0af515783ba08023ffc0ef003a028604580a080ff0854035807f1e1e3ee47f9808503a20d0c156821304ee1e54407876b0ffe379c8f492411ea606e490381071caa05e48ab524180d607740bf815ea3d30214081810f034a06ec72a47ff8ffe406203fc21523d201fc91a5157a2ae057a91ac25b202147f621d8445236101fe8fe9235223a01fc1438dec80ff0a8c109923f00d60614129815f017a455c03f9237009a481c0838e40a47f040c0879207246f48dc0dc81b71afd48de6e181bb1c6548d691a87ff1e2548d6109808700ca0a8c0e8834304ee1e3c3ca886b101e1d043bb876b246a481c0d48103020e1ffc151806b1cba3d7c0bc80e703f6057c05b81eb0a52415291ac0ed00d61ffc8ed92239ebe06dc72e51fd80d607740bf91fca40f021c0e88343246a06928f4cfaf244a1ffc7e34765810e1dec3bb883d10d61e4c3b291e88fff01240359206842b08543ff902720064584905c2871be5469e7d0804d2173202482247ff8ffe3c3c7dc8ff31d66402e04281d106860ab4109830524891ffe1519161244e019485c8f0b1d5e378406e82531f1201343ff8f490372469c0b4808500d201fc07c83df07b24034803900b082e010421c9162a34f07443ab91a703ed1ffe02687fea363402c1eb900ca17342e41438d9aa17342e488ec2871b5d1da63b4804d1ded42e618281d50426021c151834324891ffe4048ff88f0301243b4c069223a3c4a3abc1d100ca0c148d8472f8ae642e210ac215247d0c1e17c8fa08607021491b42158f02488c7dc8faf1a2a3c0c75382a3010e0d0c03080e303a204243d8921d060e0c0c3b481ab034a141c3978f3d02de06dc72582151fc61ffc3c8878f10b221ac3ab87770f5e477c0fe8355098215948e9c6fb0ab11ffe04382a304ee08443b7c2f91ef90856084808718c63194284924104ee08548e9472f81c6018404382a318ca024c0f880ef22ce1e4442c872f0eae482c7f1924b029a125428687ff10fa1dbc03b80390385482e3c7886b0e82038c03082a3248205a49055167810e022c13b821122ce3df2920c7910f1e216443587570e8249040a6476983a2038c1a1808705461d943b4886b107a1ddc3c9827704223df48e78f3d02de07dc0db923b85f2392a8e7c053011603bc05047b18212074407180610686021c151923b0356491c7f187b102de3cf4077924a8f63074403082a323621d5c42c87b1239d492e0b4922aa48f471c8b981530a661d6c3da8358a38f14c429791c706b148ee030876710b21d5c8d8816f02da3cf491cd18d1c95488e9119239055a02140e892472475492617c8e54a477490c7f9522b83c215c41014781a47e48ac3c0520b80c20a8c9058fe1245315d41024781a47648fc91481d1010a019415692491a5e3fcc7598de70686084c08480d9006e09dc3c8878f10b221ac38c87570f021d0400b8153048202dc1b583bb098216c421a902f079b01bc1e65249855a07440429243248f0d0c109924584ee1e3c43587af239d490e12c8d24a48314bc05b523f9faa409c91ec2591a8948ee781923999b209647875237835648d68d28276a46715c410252318abe1584917c4a10a4148b6321870ea457488c914cfb9244f3ebc912c2871ba946968d28768a4470c14759825919811ed640787b4a443406490fc2591a75299690e851f14c948767e383051d711f663db87d8a1af013486b51db8096476a90dc47d0855486639a876390d21d8a90bc10502d6052a90ac0310769)) (q (ReplayFast.packedGroup 6 0x3ec06782b91fce10f42248fe1247a3f8a816c78d0e5601da7f2c0051a2a01fc8cf8f7d04c63f9280cc1ed06bd1e361a182a90ec61e347f9801104ed3fce1a181d103490016781807f000a3f1c6ea80f71f5e3fcc6368fd49fe73fcc1458e4b1efa064486b4ff3837600fc083834303a206949038766800b01fc7818faf0a663cf47e380051e1e3f527dcc2b703da48026f3c1ed1bcd3e4633486670b1a182a7a9c36d077d191632280d49e1f03dc636c2b7059d00161a182a9038e01a443481911c96041c0db919d234a1d9c002920680ff01fc6369018842b07a403582149d6700541e04de7858a42f2697c5870c1525f62c685d48e9745dc0fc43b9907e3ae203fc07f206e31b47dc8f0f1fe6379c90f8f5305163e441dc8d2f0e9649224b7c07701b61cc43bd81f68e97498c43843b99bce0a2c7c882f91bce3ee41538f0f1ea606e406d828b1f22013404280651caa00fc1dc8169228603e41ef83d9206640b481784170872458a1dccfb9054e071c10981071f22013404280650e961d4c3b187130fa2069c91a83b9029a3acc0f4818502ca25f48a1896f017e08f41b4897b0a5f1b541e486530bad0ee6283843509820ee4297902f206a0f5c0f6856320661c1c21e9038a46b0bfc18c814b1d65487e8b38d2f04aa0bd47c84c6da06e31b490f9234a4cf105c04e521f84b60a1c6ff4c6d9e0631b47d75037a2c2487c7dc90371a5d498e0b8816f1caa1e54759503784ba40da90fd16124c6487a0c0c1810401498e931916104b2096c6ae5265a18a08d2931cc6d1e0549862628152a3c71f448f1525f8322450a92ec31906bd496e21d8d5f0e0e356a923d24706bd49663838360a4af13042d883cca34b06948d28276a4ab3dac21e843b1ee21c1c7b6525385f23402928c04d2285493e3838364a4970d841af86d5248f0b143845245a0ae16dc82652438b6e49061b683c0a47b15cc103523b8daa1c22913c10f02bd48962428688a44311f4344520b8c2e205a8f5c7e108cd479e86385a098db01fc6368f3d23d634547e3920b02e2479a905d1eb1a2a097c905521783ee1de48ba8076a4173f1c7be887124751d2e3a5812ca3d73f1c8f59224a40f1d3c0965203a1ea14a428651eb833a46228f3ce4b02de1e5475351bd8e521a7a88ec0f30852028a636cc6d24490dee30c909c86f30dec1bc86aca04f074c3e84c6d8a66345412f91cf1ef931ae0ef82008f631b542a287088a6748247e3407f80fe0bfc3d88065237a44748138f0f1fe631ac6368de705520d0c0e88085042609dc3c8879322ca45e48a387b304820d6435f91e71ea606e406d81a9237614cc146863523d345a437f51e7a04e084c8ef8e55031648846978255249d062e07a818b23cb012c8a151df83760cd288ec7b1223a48d28eec86f239320542b4511d8f62096c78f87b100fe0bfc10982a1237a44743c987b3050e46bc6f9511da39244728bdd17b02c1476e17c87fea39309dc1a1920aa37b1ec48b091bd204e3c3c7f98d2f05520d0c10982770f26451c12a90191f2247247a9919d249147460b79144a39334bc12a91cf1f2146f68b087b1237a490a8e3c0f3014146f63d8916100fe48f410982a105fe096466c87af868646bc13b91650f5d45ee36e832e866b041c890432d865a1a9419a47b19f5e3ee49128f031faa07447d782a906863ee403f82ff22c2345407187b11e7a0d4c8bd87af1c96459413b82111efa0be47e347b19e061ec475392451e061ec475381dd01de08023a1c06d0e8546de0ec9246a2f7071c920516d83b2471a38ac0850e2945ae377916ca2c7036c8b1515981d647ea89ac43f23cd44861549206a2170394233487d8876472243cc08923b921de15691ea90eb019c8bd487388824562438c107236d21b6377916a90d7072490b486981ee44d2430c06f240521660e491de90a310e48f2484b8dde4482420c6ef221501de03080768bf31bc42fc45fb8de217ea2fbc6f10bed17d637885f48a1b1bcc28645a18d6216820d2c0850349069e04281a6835702140d543c180ce0f021f7c08907dd0efe03383be878b019c1e243c380ce0f0a0d4c08503510906032824082a7018c0a9414d80c605320a7c063029d054603181508297018c0a543ed81120fb204ec083013912d635984b489671acc25944b18d6612c213bc08704ed0fc604483f08dff1bbc37f43478dea0d1a288c6f30a21143e379850e86971bd41a543498dea0d22374c6af0dd112be35984ae8e031bbc38045a38d62168a2cec6b10b39167e358859e907f01ac8ed483d90c22142414c86110511fee43087fa8f4321843d0478790c21e1a40ec8611039205e438886c8fb721c43ed479990e21e6238cc8590e311d3e42c874e8fa321a48e8471390d21c4a3dcc8690fa11eb63dc87ac8f3b1ee43ce478b8f721e2a3b0c7b90ec1205640b8814900f205c40347fd902e1ff23f9c8170fe51f7e40b87de8ee7205c3b9437590960dd241ac84b106920ae425882a8fbb212c3ee481f9096207a38ec87d0e3920be43e882e904b21f441247b78f6e21023f4c7b70fd11f0e3db87c2901f203c41f480d907a20323bdc83d0ef51c5e43587168f7f21ac3df46f990f21be2437c8770df121b643786f890af21b437c485590ea1be2429c8730df11a7e42b869e909b215434f47bb90a61a7a38ec84d0d3d) (q (ReplayFast.packedGroup 6 0x48246f9900f1b35404e1098d451982403e1a18757232609da7f9cca9036e33c27f3ce8d036e38326fece63036e3d923a6c5291951005e00280170e9a37f47fc4f0f8c9e1c226fec25505ea3e224b7c0cf22791d3600b807f1a4a3c3c3a6475581ee0b3a3a6c07f002e349400290031ff23c2c07b876902ee39446f08107007e06ec4b7874d03a20ab4034808500ca1d548dd8757086a3abc0c29143003647f406a81eb201d25be78581771bc21da472881bb020e074415680850572404c6f087691ca201944b791bb087a111c8d8496f807e1d320bbc069033a21a200bc00500fe005c0bb8dfd056e25bc0e38fe721e63d7a7f3c96f20660a340864eb988b20f324b7ceb904ba31b46ff896f01f63dba7f2c43b0fa13e66078914c9e2f467c7cc4eb9856e4682720c03700ed05de00b8177000a37f612e8f1e9b9309548cf8ef698771b542a2870c82ef005c002807f02ee03c407d8573187637cc4b78f64989b00dc20b8077187b46cc04e496f837200dc4b74c3b854e084c1a182770f221e4c8ba914704aa30ea16ac2d5246d05de00b800504ba41a403f8005002e095461e82a704260d0c13b87910f2645d48a38177187730ec6fe82d5989a0be416a8dec989b37240dc8f2e987748dc6fe4177800a0a9c109834304ee1e448a9875700fe005c12a8c3d187605dc12a8e9b05f23ae261dcc4d030230ec6f6418183ba0602627cdc923be3902626cd9b23be383261ec765054e084c1a182770f221e4c8ba9153228e1d5c61e8c4d189e37f67f9800300ed313e8cf8f2f036e45347204c4d83ba467c0c08f98987b467c74d4c3ba3be39723b2d19f1f41005e002807f002e1d947878cd88f031964384476981ee04ba3b2cc6d017a03dc07d80ff19e2356423081c7056e0a9c043806506be0d9417f914521961d1421e925a88c333041468d3a877706148c18389803a450a1bac5870b4d0b560dc8f5e851b07a415b925c8323190c304412f8096497a086c1c7039e3a32024d1611bd9005e00282a70426021c032807f002e03dc07880fb01fe33646a28cf1192615cc6ac834303721d948d282770f1a07e400191650e6a46ec230809c802f001403f80491e2e33648b08daf002e39fc1458ef721ae06147894017a2c236bc0868ef10396313c62682a70426021c03283050322388401f81bd10d604143aa875b2196005c39b91370e3e1d1404e812f04820a341c484930b020eec1ba8854832345846d7828b1dee435c0c88f12821b1e046d7828b0ed1012600282a70426021c032807f00920b542b987831bfa30ec61e8d4519e20d0c890876504ee043414681f90f2645948a391bb10ae480c0d44dfd851637f47d090d7033a41126fec28b0426477c8e28dfd107e39747208e01830a435a6fece0d1d36435c0c88eb88f07024c1538213037248dc6788f65068609dc3c891530eae20fc74642d5854e084c04380650ffe0b546a2834303a2477c8e28277195233043c8879322ca1e0c8bc87b323760bfc12083590c6a357c532c2b9059d0b5614591a70426477c8e282d502fe435c0c58e408fff024c1538213037614a46a287ff068609dc3c891530eae05dc66045298a52398c02590b88a530a9c109834304ee1e448a9875721820b560c58e0c809300141538213010e019403f804905aa15cc5328d45192633c41a191c501161d9413b8cc103f21e4c8b2806b0aca451c8dd81a9086a141c2948d5b03d6434406a8d4f0572111c6af4a65800a084c8b08a649bf301a40c2886885ab0124002821305aa351489091c5020e3304654817783ba05dc1004a659be644848e281071b3620fc6bf426da08a084c89081071cb90126002804914ca0a9c109916104da37ca632c069032221a2024c049000a0a9c109808700ca0b546a28c930686074404582770f2245948a991bb0eae10d46608c6380d6484216ac005054e084c8b08df3068609dc3c891530eae43046cd4049800a01fc02482d514cb063464942d58ae60ae41538213010e019416a91611be638041a1827722ca46ec22383d71bf10b5615c82a7042601948b082d51bf515ce0e881c71ec909b691b8343107e09dc6cd879122a61d5a0c6d161014233c402881b71951012603f82b9019e0a9c109808700ca081c0c68573009235146af8d5b06860744224917e809301fc15c80cf040e15cc10082a7010e01948608197065a01246f98e011bfa366c1a1921d14ca11248b688768093012423d80a2831b01fc15c8087031a0b548b08d4504da357a16ac0871be63804136c34303a210f48bf418d9ab245846fd400580fe318c7818c651f5e001468a8fe51baa00dc06c902d056e063481a8f3d038e40dc16a80ff1fc201dc3958731051a09b43b1877b034a06a40fc810d0ace428216ac2ab1fce071c06c803718ca318c03b872b0e621d8c3bd81f9051a09b416a81a50352215c33f810d21ea3f842b3850ca06f01fc78180051a2a3f946ea902d206a3cf40e3818d01b200dc0308085206e03fc7f080770e561cb439887d10e6e1dec04e846103f140de03f8c6d205940d603f902d20670adc879418d837206ec79e8e4b01f6077c100818d1f8d40be155915ea05b001468a8fe51baa036401b8faf1e063f548168f031f5e001468a8fe51baa036401b807f00ee06e479e80fb1faa074415480d900c2021439587d1059e) (ReplayFast.packedGroup 6 0xadc1538065010e04346e1816f1daa1d5c76b87d10fc221f433682d08a131d940b485090c77043c8df4509862a0adc1538065010e04342848747101e31940b783650df61c1c168863b1db53196153808700ca1d1c40782b706ca1bec38382d11ee218ee336863a8a130adc284816f249e3192284c2b724aa0d9218ac765054e01940438573062a033c05e8509021e07ac6e490651eca419c21d85670fa21f84169866d08d53726109806502d205dc3d782ff02c613646afcd5f087611148394d5fa0fa10e483a4509995214246aec16f18ff097476c4c7d8062044c08a83cd189f17042e386ac8a13084c153834304ee1e4c3d983bb1d190c562b982a7042601940438169058e313c087815f02c20bfc26086dd1aba1ebc8328f6518fa31fc833843b0ace41143a387d10e8a0c5426884d90e3e470c3f0880d0d5a418412082770a6a15e443a85bb0b6e0d14284883d08d6119c42386190cf11ebe15382130f5d35760b491be989f15cc153821300ca021c654834302ee313c3ab810902de0c1418191b71ed9313e6548573189d32a67b2816f1d81313e153821300ca05a41a1817704ee10d43c991470f6646bc1aa83050df63a3476a84391da2134c2b18507035606a429081030372126c09d80511b351d966548d5f0eca0a3465482a7042601946ae81eb189e05c46e1c25d1edd313e1098065189d35762b98d5d02ee10d41a180ff195201ac0b48dd502e2477c6e18dc901163db406a844905723dc26eac5731aba05dc21a8343195205a46e48c4f87aa313a6e4c56f237e13542ad81030a0e0c0a3b2c06504260a9c6af8ca9051a32a42b98d5d02ee37240f5876502e23dac21d8f6c9b9310d4654806b1b9205c48ef8f6b1b8610f404580f11ee20ae406a4dc9886a32a403581691ce21d9421e8e75237e0ae40149151247d357e72e81711ebd1d963b28e709abb398c0b88f64995332a474681711c1932a60b6816f1c6531ae2cb86ac98cb3b5421e8eda989f398c7398e6f03a211140bb47ff82d21dbe07d82008ecb10ec73947579daa10ec76b4461819e0802024c0170426001403f85290092336467883351a7633643b28461054e071c109806502d20d0c0bb900b04ee33043c8879322f21ecc3ab8213054e043c3b7806b086a03fc04580d503d6356c2248d5f0f0719fc16b476f819e0ae40af8d5f05fe090431a835888c334ec6ac84610ecb351463680f10eaf324c145925288c3071c109806502d205dc21d84391ab6353c8058cc1021e07ac270816087770c148d7433599e232a47f9816b08c20cd2024c07f000a012400b438182d24792024c38102d201221c0c38102d2435c7788e211dee05ac73f8f131bf20a2c6d74381842605a486b80f700d221a491b838118da0eea3a6c109060a46dc18145338dae1c2205bc0fb0402081406780b68a5301fc002816905a90eee6f9828b1f410e068908c4f020e0a2c6bf42d581f6080406782ce802f00140b4807f1e06005c68a806107763cf4070817102de3f1c7258ea7021e1e548df8fd51fc60b5421d84451fc20f547ee437f87020dfc35642d59e7a071c0bb801104220ee47be919f05a90eee00b8d15000a01fc1dd80e501b23f846ea923901f605a40b68ea703ba45ba1ddc3bb1f8d005604382a902ee1d2400a87cf077d0eee00283bb1fc205a491443bb802e345403f800502d23c0c03083bb1c9603ec63580fb1faa1dbc0e8821102ee10ec10081e11fc50eee07d816d1f8e060475343b9810e0aa48a0401780fe005c3b48fc682ef021c154834322fd012607b91e4802f01fc002816921ae3df410880f71e06392c08380171e7a05ac0db8fc71d4e44841dd8fd4802f01fc002816921ae3df47258f03042214cc6ea91df1faa459c7e3400580fe001400b804902ee349406c8de104aa467c7c441778092005c03f83b91e92036c6f081771ff10ee60248005031b3fe49028f8904ae4042024c017000a01fc02480d9031a37246d7418d802e012406c8005031a09746ff418d802e01fc0c6801700920384002807f0772467c12a8f2e877301240028017015a035c03f82551e2e1d94109834304ee1e448a98757233e060474d4049802e00140248cd922c236bc06d8ef11e26481477b82571e3d012600b807f031a0122136c26d01b603a46fd426d9b86037c7b5418d856e035c1674049802e001403f8049031a09b42948fe70772324c06d8cf087731da41dc4529831a01240028017015e02b403f85291a76084c6a2834304ee1e448bc915b2242004c809810f02f61d341208d5d0b6a357c15c91a08e9b0bfc11e816309820f1426c8d4e8a53319482283b981ae47141dc426d809201fc002801704da062c69d426d815a035c3b48181202506360248123000a005c05680d700fe09b43c1818d19261da46f6418d800a005c06b80ad0092048c0c6826d8ffe14a48078d3a809300141098017015a035c03f8049066a1d346fe817704d937f66fe810722423f9e6f980db1ec937f671980db1afd1d36002807f002e035c056804904da0014109807f002e035c05680490e9a0cd66a2833519511d3606b8197042602b43a6900f040208148ef80df019e419405bc48505ad01261098049246e37f41a182770f22454c3ab8fe71fe637e491140498ffe403c0248ded016e34ea024c0492025403e10981812026)))) (q (q (ReplayFast.packedGroup 6 0x3866045808f011a369477381bd1c3145a63ab85f6923345a43804915923234bc48a519381220234250854d0a45462e048808f032145fe30a861b12cd45de37a87a49b7f022c0468dab9b7e36aa890c8c5018600a40af91210312060c0be91771141448601480c302ce45444734dbfa24238bc0dd8dbe8e471c8c4404dab9b563bb2186d16f061945de0d1808b011a3bac6d481bd1c3545be3948866a2db14ac28751518122023491751458e4e12c26d8c1bd036e36c28a0c72510a931966328852a27b3974257513b8d5e1b8c42e8e1d9036205c34b859e9b5738740de8daaa24306dc0dc8d78a1a30aec10f824aa183472c89d814aa17b0ad483947a58c2a09c442b87a5068d42e611282270d5941fe8418527100241de408856aa0eb021c14f8746a0e7085c1255069887e0dc41e291f307e1419e2b88560a0cb01941078712a0c316e41e1505582121f22829c08908821f42826c2651f9941162f7827ca0731afc380503781f640d60ef80d4a06703ec816c1e101a9404e15990daa02300c478f90850275403e07a9250a01b185c76c487b90f6216a805c57d0b41401e208840d1af5400e8cd90869fe719e472cc72510c5395672a8e590be6393a0c6c18d077d3f9e096918b00ed3f8e22d8708862303f40778d8086130c2434a83109fc300dc208809c9fbb142c1f64fa1a28e1cec04e4f89839e04240d24f7d85820d7a7b8c81510dd3dbe04782bd01a93db630390d48abb15746bf4f6b858209227b4c105021235aa7b2c2b706bd3d7e0ef835e9e9302fc1af47c980c61f2279ec05b00693cbe2a283609e3f163c78bc6db0d593c4e22385b307813c2e0f1811702cd3bde0f282bd06bd3bc615a82d285b303c405142d185b202fc1684edb8c52178c33c4ed98af6167a76bc48f09613b462df8ec5904a2062760c52d0e0615ac757c81511053a6e36886ec9d1b128428e4e81857e436a73fc0f3091539d640e88329ce72154392867c9cdf03cc0514e638d4216a272ec7f310dd3946295856a9c971fb440d859d0d3612ba719c49b097d388631088169be71adc2c383fb0a3637cc3024e0d874e12fa2fcc61510ae20bc2fc4dff8dba13926fec6dd066137ee296856a9bf317b43714df38c46149437f4ded90aa20d42fd4dd585c20bf26e4c3ad0b59370e08881ae9b5f1b740ac83309abf161c3024d5d87f6146a678c77310dd32a6408856898ff162c01a4c778fe621948804c75900631963f784b090d31adc88047bb8b16162401a47b38936146a3d7c61b0106021c16682968f3707940d747958ca203523c8c5bb10651e3e8cd91008ecb079400b4757906a21523a6c6f90d1e440231dc5870b5116ee42f91008ae7115c332454b89221442294c6d50e21142604580ef01a90e062df882b0f750dee02a80a286b30d0c1ac4373880a10241bb8432866b0dcc0e7833486e70dcc73e81d71e310dce0ea81d103b23a021a9c0fd24790cd60e981d11d890ca60f080fd23fd0c5603184c510e643340a943078b1a1812181c2a30e8e1ed41a9426d807a0f040c6d1f700ed060615c867f08a21992086c54b0942146a05bc1e3022e06ba03fc66f0b6618e203ac11d035d0126088804383b606ba00bc1af0362047c28d400580fe001400b8faf008634940248f4902e23fe403a8e5080933fe40218d25009201d612a878e8093010c6928e5102da3abc07d818080873c2c0c68f491ff205a486b8f8901ee01a404280650ed221a472891431bc205ac021801d009e3abc8c191bf200e0f841ec90031abe4034156841722c5005e002804900ea0124002816900fe02dc00b8cd91de201a406d88691b5d005e05b8049002e001403f810d04da34ec02480d707020012136c0d70ed233c406d914d19250436109833502d201a406b8869246e31b46fe40b7821a001403f8169016d0436024800502d201fc18181f101d209b40868d5886070124002816900fe14a4678826d021b01a44344049802e00140248529021a3bc478981711c420954926410d8a52012400b82a704260194043800502d201fc3b2831506060434183810f0f2a07a40af816120aa3d7c17f84d9039a413422287470e3e491412043079aba370a086c1690c7604346ae81ed056e03fc632830709a63da42238328860f15bc22781ed0ac21c1c7b8844707aa3da2181c07f000a005c024852906060c1c12e9068860f05a418a8765060e07bc0878573042601940bb87af05fe058c26c84db06e60dec224844520ed0dee83a844720fd0dce33f870d01a2033c7c843298f063dc2183c573042601940b48329021e057c0b082ff06e605dc8228255060d0dce3d7906709b2111483043298ae6084c0328ca902ee0ca40b78ed7088a0dca194c343054e084c03280871d1a1d347b643038a5215cc03f8005002e012418a8765065207ac654830302de07ac63f437387aa3b421aac5950f350c0e10982a7068609dc3c987b30f22454c7468109060a054c18183590982141c2b791d2865305a431d8573054e084c654834304ee1e4c3d983290df60d52194c56f089e48c218ac315065202f46364329862a1d94153821300ca021c0b485090eae043c3ca815f02c241547af905318ee31d41908329098213440e6843b0ace1364356874722be1f4482685792386456c3f083c30b760efc13b887d08ce0dcc1a2837a8eaf) (ReplayFast.packedGroup 6 0x145c1b14937810a458a498c7d30efd175e2bd859c8ba7175c35085d29253066c7dd492183923b9245dc8bb1dde06ec6e048bb837a06dc6d648b78d6e1bfa45ac3fb0c092236369888c91270dc41f6484d839e4152180c301193a32140dc8c9a86030c0464581bb19950c060de81b71911006627684f9109a44244498145060205b40b7801908be01bc03483e3070e22dc45d8ea9116922ee24784b30fda41da45bcea9116d224e1809109109a05b40b7801908be01bc034893109f20f8c49083870ad6441c25a484d8602032405d910902d2082400c845f00de01a445d884d02e213e41f188d9070e237c364848f247e12ca426c06d00d63a4412e8e848603442400c845f00de01ac0348929198a38b446f84f907c623641c3848f117601ac0348cc700de32fc0368cb30b6e03240668cc50ac230dc61c82ff0d92224c26585d50bae1ff42bc8707109a0c0465d4929a21222ec0a288de91773aa44584141807a01dc1c887bf0e5904fe0a0813f227d224e45d8929126e123c0a288929d77123c2574ea98da20cec949426d86da09b2716c0cd01921b3c7164e898f7e0e3a716c6cb0ac132e60b58cb89c1738b40b781711c1538b6716816d1d113a86120875902a533ce0358069198a3aec6794019a21200642768ea106763aa275dc16b19553aa606480cd0ac23aa4065836711623aec0358069198a0c146a34ebb9d5201ac7a0825d1dbd3a8688480c90032033427685611d523a844a58ebb047a22c27ddc0c90176082275dc0c9019a158403588bb1d7624da7a0c169019202ec0b782091f753aa60b480c9017601b403580691a323aa40b782091e813f7e83c8feb1fbe16cc7f65079a10241e42da907aa10316dc2dc9080a213140c447503da392220a750c0cb019201b40358365065934ce1298d329c1f05bc0b88e0e911b01bc03686490bad006694d8503003213b419d8ea1251e2232750c0cb01924a52446c33b221201b40358069111a3a846638d631a361c1c6a4830511613a860368ea10e0e40f412c8fea9d4301ac75082591d6a40ac0b792989d4301b4035929f1d55223619d910900da01ac446825d04ca3a8494fc16f111d22360368069111a1c1c68c825b1a612236036806b00d2223465988b111be0514447488d80d601a412b825b19f232dc69682f9060a328c0b5888ca213032405d8209019601b4034835f21f64a3c88490ef253b338c12d8ce6a21301b40349108a51f032c05d8782a2134a1c67a50ef84ba099479b4fbb80da01a47a08cf304ba3dd27bfc25f19e9358672b8ca304ba391200cc4ed067600626a8d109095d224e26590ef095d006606580bb00320b3c3444019819602ec03680690032224c6b08fe904b20b5c81d48938d964a3c037806d00d601a47bf8d511986345c2db89371126051445d4f7f819602ec036826504ba0b5c7dd4019803201b4034929d253e340e7bf825d1a054a7e036806904ae098c68b529d80da01a46b08fe904aa3e9a94dc6cb0dd94a66182888ca52f096412a8f8ca52b0d7c87d529380da01ac1708332a52309546b0528f80de01b4013c5850ba9006600c802704694a3639887cb077e001c03b528b8c02180c2e7528983c613640c381608c1b163430652879eb209647a152858caa16342e751ef858247ba941c37708014a0636b870aa4ff4464124527d8a1606aa8d3c1cf0212054a5edc3850d592b561538240946b07540a947a589d61e923d5c4570bfa0e1420147a58d721aec35a8bd50f562f0c2a0870d0e120d343298ad517b61a5434786af0f491eae35c86bb17aa1a5435a86930d2249f456a87ab0e12188c32991a68f570d342928a3506921eac403850ea4fb1aec34886b50d2a1ae45ea870b0c46194c8d38ad4a4f720d440251a797b6469c51ac1a3146949e603581610052035293bc06d049600ac06a50f18de60b740d190f0a4eb1924939c6d30e1149c635c86e2a4df1264936c6dd0d5949ae2be859ca4d3077c7b74e818b0e34bc7408604a4c70fec218525f8b0a169a210c621013621543ee8420a4bb14ac286525b8c4a15fc2fa525587320eac01a5215803a4852929c055014d493e7d68fc70be63f3a926c81d108d49262f1896291a31bbc37888d12316232a922cffd1bde0a1c80f523f8fd61fdc26551b38122023c350860a9d9704a476b47a38da61e8a6cec613236536662bd86b12139254e4a98d9d081a36624a9c41108263b2a4a5c6cd0dd925064a989410a5a252a4a9c5270a62254a75dc1451d7548f606292398056092291bc46523b948d67b8856aa45f02440458e04a447213490fc7f3095d48763f9884c922b188448a52118c461c02904c6410d05386e7168e1b037235da702c47b085d36fe6dc8dbf06863812903c63d101e1d1a901ce25037235ba8fec5e50bd62552702c08b011a38146df51df8116023c6ed81bb1c9d474e14582851bc947166e382871f1d470e048808b090210ba714c6af23853866048808d0a82147a6dcc08f1c3236e40dc81bb1c5136e670c808b011e35cc0db8db8a387466c6fc49158122023c30a861f122946de24884b0a363024404691b0a1ff1b2487f4e5d8dea39728d9c57d04e20fac2fd51b189361482702d1af060a381473c81bd1b1146be045808d1dca385c0de8da2a34f1854138834b0bee1ea641a87a8a34b21548cec81f0b39)) (q (ReplayFast.packedGroup 6 0x30ca9dcc45508054ede3788816a76b117c2928568a76716149d553b18c9e11dc34053af858609229d6c7130f7a0e429d5c3c926594ea6208867aa1bb43748804b6b8c4218545b553a7892242429d2c69322793c5e2c28f16a7171bc49c5516d892245b25c0c6150c422e0253ec6bd0d7229f29d1c2cd271d4e8616682928d3b1b0c34e539f889e0fd4215539d88aa158254ec6b70d7a1ae454e539b8afe18942fb53998d5e1e3a9cbc0c10ab5219e58083eb16591d36433874ca63b4c742185395856609f29c9c37708052e6630a862117312e5630a8b94a0ab41548ca53838c2a4e0a9c8c6150c422e5a9c7cff32329447e296911ea71b0b0c333538b8dde1bcc5fc538988ca026c20e5387a2c20f8a9c2c3850b4d4e0e30d8c30a70314b488b4b958c3618845ca537f8c36187c60e537d892a14325dfc52b177d362e0a28d8aa6f719342e982b50d054de62bf8c18a6ef1b6c9bac5910d594dce298852b17991b9635786e4a6e314c45e35197a32e4402605c6b918154dbe36c86aca6c3126c02d8057097d4d2686e9194a2674d248999360a6db187c40b536ba4d6487e90f8820a6d312449b3c48f17894d9640787cca6c718741c5913ca6c318bc35f86fea6bf08bc84b535d890a1a129adc48f0e394cde99b8820a6b314b437f5357904a216a8c7c57b0d72463a63fc5af0b520ec463f51b9a3721a228e0d1c10d114d5636d8332a27b1acc89e5353890215da9a8c1450fea1d840b9534f88fa1a029a6c6cb0e114cbe35c932ea67f4cfc201534b80a6029a5edc38317b54cfe06980c1267d4d262bf862f0be94d1e3408683056a4d1607f82cea6871214340534181360a6295ec81d25792e2630f862117114cfe16793328fbf424c14c441f813621bc3ef841ea67b014c051533b8042028a99cc6130c222e3299bc7f309694cd635d8b32a667112c22b8686a663112c201532f8bba1b8a996c6d90b9d4cae2969234a6530df42298402a64f1bc42be8611264b431c2cf53238daa1ab2990d08313a54c7e360853122d54c76204844b08654bae9758a1e979314c45e44bbf8a5a2efa2ddc6b70b7543e687c834aa6271aec3c7525b8c2e4c4a6f6c47f01a912ce259869b8fe62082346c457057e496a2fdc69b0d161a342fd927b0a211a6e42b8ded21ea1a6a84fd09f0a954c6e36985d8a6330e141bb85a6a4b709f401984088f231ae43c8925aa62f0e8c92f41b583c606d287bd08321ee3b5a98ac8150ad94c4e2f39311902e2174374501d8b0a4072678ccf103854c3e3f984b2a34b15ec2ed861723494c3635f86290dfd407636685cea037406c7a5856720394c2e248925ca61342ec3565307894a1ab2982c4a502b637fa981c52b1ddd1b9e09486e6a603033c104481390261ba297fc8130ad921ee43d9100906720f441985faa5fb0e8c2d652fb88fe0e9421952f988fa0e8c1f152f78c5240e297ac1db01a937b63788deca5e71bbc40b92f190ba4652977c60f18454bb642e86e2a5d707cc4d152e987be067a4b2c6b112c94b9e15f8682a5cb0f542e952cd8d961c32946c1db040d259637886110afa37b24adcc310c2e307a4abc9570c1e18444ad495792ae185c4b25287857e199a1dcc1d1077105de0e881769da3176c76851d381ca4a32877d0ef250d47168e991c4862b075c18a435985520d6203fc44700fd31f622d8c7ca2b310f48ac513581ca44d295ec611257949f60e9927ca0c3111c830526781be499a81bc2b7206d419e0f09066989b037c626487d81d221f243cc43f10f121d6155887490e7019c439487182e221c2110c22125994aae21b92aaa54f079c95352e383ce30da840c03f2101402e308900aa3df07a48f75289822e4a2292dc60f24b53bc607b8ef0a01b176c806435383c20d4a435c06310d54b8615e90da91a31bd446850998576426296fc4050806126c1bb84bea5bb060c867469b8d36144296dc45d057e035296cc4650ad11c9e393908aa5af085c12452d5a1260a5a969c5df045e187c76c52d1856a093a39fc73f0002003c0c652cf856a4682966c31304994b2e10b824c9cb31aa42ea467d8cfa396437452c98d560cca963c0f301494b1622e81ed0e0e157a56ac21315a94b0e2a68e8ca583179c2f08ae4a57f415c82e85f31ff94af61c5900aa5771b1435d86c1185d4ae636d85850b9d4ade07b82d6a56b2edc1c58b92a49b493433c52b3843208d2958c49b0a394abe0f38dc2a55b164401a511f8d6e447c37f52ab86de10341f650e5843e4392954c0470b360e42299c3650a660d7a953c4550a2e157a3d0c59307f21812331c5d30b9e0cac36c81668cc3198406986628d3b18a438088810f4220a4185869d0b7d3b462bd900d0c523b42952c2b5049542a615180eb0cea42a2951c055014144fe0428109039e44fa950d15b077d4a7e30e859ca533124425752958dfe423c8804f719ee215b2949c56f0a0e156a91fc6410ba5472625586aca2c71a8c3558336a213075c262814ca10306f406d809ca0f7169c83cc6a7097d41de1d6925ea0ab396433b4fed8db213927ddc8630dd13d06037806b0d4e1a842724eef90f646526accd590826325276fc60104f93aa625e813a9c5b1b8c38e885a9b831f2c8ad90cb22be002c0a64dad8afa18442cf4d338b0a16a264dc0cb01760b3a645cd331a3530e62c285ac986f) (q (ReplayFast.packedGroup 6 0x5b40b88e8ea9e31b043918702892f041424b84caa9df0f9430254ed8c02100aa75c1a322f9042e0858105096153a616e830aa9cf123c264521781c2485aa72c3a70b4d538e36a806f00d612842a684e49f77187c7dd54e182da05ac67a4e0780da01ac0348cb31d563a1413181711d260be470354dfa28a1b8aa6ec4c50319536e0a28eaaa9b321a442e94d78fda3aeaa17c58500de01b4a1754d5904e534e40d92d2a9a317b4166861b271d533e1d3925ea99b0afca65d0b904f953262e5943e9da31afc76851d38872474a1acc1d106b121660b58858a82b1844a0a53e98c224fa2346c6010d1949ae308926aa98f1bbc5704af98dde2be2808c033202104fe031813e802b074400a514f80c6453a181c1cb060517e637885f89b83018c6e04859839251ba0c6c16f23a6432c42c801300060632426c08510994db6026910ca20b1ac49b64eaf8ad23abc8824e1d8d623872a62c6cb0e120b1496654c38dea4e62a60c6d30cbe1c2aa5fc5490aed52f63838576a1fb03f48c34f5f8e121c341628f5e8f2b193c3ca41bf892204a425890fd037d52ee15c9032a97315042bb51c1a3821a02a5bd4b7186218645cb54b78c1e184c5cd54b5819e034433354b38116024421854b1811a024429054af82b60cca607c4410a16224a5fcd44328952f7e5ef8c0f0a4e2fe2a56c155066552ae35186a5024152a62c4839f0b4d529e0b8816b196d529635486a10661528e3e2872ca9431724356549f83da0d92a1dc6db0ba94c0605f9300a6e74dcca1d8beaa787162c2d452bb8dba4f0a5ecd2bb17b13a3629691dc9c170b8478f4cb98c8e5234343429384e20a4a29ec53d1d1932967058ce91972329257cc6f50de22be2570c6f30dea2b82a4ec39f093a12faa4dc6410c0d2c2e310861516154c1e36c93069953205c2928ca8a93350e43424ff1a38a3fc46ef828f1f0d51ce0489472a92f510c9365495889e1582a49c0b9018a0b3aa48c2b304fd49b6250926ca91f48c428f547d81a651f2a46c2b30572181aa45c5871a6619048098606a9130acc13d548783c60582a42d0171bd60a3c7cb548380b6169aa40d44d18d951fea1c8a64a8fb0304167547b8e6e499e0209266a8f30864140547783c6045c0af5413978a504c5ee5475870612aaa39c377006951c600587d0a8df04140a6546d87061002a35c333065e07a40b05469a8b64f36a2593cca26f04b489b87e2a8cf1a9c2905409817a5022a32c32f03120cdaa31c2c104954e769ce8520a8c31314426545f81a60d92988c6af262151762c38d5f0c160864a24545b85c249b29b3c3f7085545ee8bd832ca64f4c9c9b38ba6a6674ccc202430d8d6e0c3443454598db6510c3565457a88e1ab2a2ac6210535514e15691e2a52f20bc2fb4d2b9a5633ec94b8f78a8a30ccca27c11b0d59513605f80bd06c9512e36e9306a893182c323827aa88f0b8c1728034a88b1abc54e878ea8870b9ca21511d80aa447226dc4db09a21ab2a1cc0bf018219aa695d4391a55510e1748034a88319ac3425031a056352412c8fda9aab331c2628d549f7b3ad426290309a6334c47de82651a3134c612d825d1a6150fe161824aa11f1adc84752958d6e4a52a1ecab706a229c2a1dc52d178950e612f82531a1d50de69f901f04b23f32a1ac6dd094a0ba435651158dba44524e8c6ab065d27064e089d10a62270a4edc9db0a4e273a695cfb5252e34aa39fc0670e7d50ce553835114c105760ae8dfea863044c08a86aca8171adca05542f8d9a1752a16c2e9065d50ae0ef8364a853508c7da825d1a55509e48494258bca23d25ecc6b917b1508e12d82651a1d50862538402a83f0acc16943f385720b4a1b9c42f06e60fcc3c2541d89224f02a0dc6d90ba1506653689a7028a2cb2a0bc6b70d762f82a0ac57d0be9504e1f58b74978712442478bc2a8230adc1b3540f8db61742a06c491091e2c9292dc6b124b54f069e088568dff1b048c886fea8171b043618a88a81303042b1512fa25e4032993c491092a2e92241c5db0c4a4c9a238c48308e2035293dd27b2121501e2bf85f6a80b1b6435692ad8b1e4ab290dc3a124354dde9bb8034a8070e6c25f5191a322132a9afc57d0c224d7aa00c0e923c521ee35b887a9f773eec2cf45bb8e0616ec44053ff80b649929afc5eb26bd4ff60b48340a7f70d9c16282c10ba54d6e9ad8818a7f3468c23353f78c9249d43418fb90d013eee40f8fbaa74f4e9c40c53278c3e1ac440b8857264e21144178679050a4fa295ec6b10de24af29fac3c90ba54fce40e900c867b0cf437653f18da2448a9f7c4651ee14fb61c38430a6ff18549bf53eb8a5614b45e149c18a5614b44e053e98afa17da9f3c6f1218e49aa9f2c57f0d8e18949f1c23d0b7d4f862a883f50a3d4f7e22a855aa7bb115c5ed84089bdb11bc6f653dba4f617d29ecc03309554af695e8852971318545c453d78d12435c1f153d586fe0f329e9c6b1264d168e1c592990d36168a9e8c38b26d549fe161927ea79f03042b0508fa202423c38053cd8946428a9e5c45d0ab54f262519322a747186c9d1511b87ca446a9d1c5e10c524e8a9e3c16b0ad54f161668678a787128c356467d88ca17b4166867ca78343d428753a7a1ea4e9a986c52d261943a624a852721d119ee232867aa77f49542d353bd875616aa9ddc6ef0de2) (ReplayFast.packedGroup 6 0x25666985b10dd6019c048808b0102023c046890d1a824484139813f066a09d46578c87196a3314660850b055211141b8897d198602541f6841307b632f204ac2a90a160d0c3eb87d9228e1d2404a81a892fb019c06f915c90e7456c1e042759a82252c89082730b62022c047808d04ea325c66e8d27068621cc3e387c505163e2468281bb05f232aa439c0912a7e356a13ac6cd0b620244047808d088a131413a8cd91a4a0d0c1e1808d012233640478d250116324c3e387c505163e248ed8d0084eb16c4045808d10e61f1c3e2897d04ea32241a1810924f925f643987cb101a432c262844503aa023c0468ccf0212142c8d391f506a214ea13ac5b110e6456c22281d500ce031c0628081011a0aa404b915f01ba037c6688cdb247a174c33f897c84e716c4048808b0102023c0468c8f1a8a3354690813f1976025c6a3413f89fa026604880c7018602349184097839e04241b8843f098a142c18a887320d21f1c3e587c50fa6432c93e81a707da05341398275012e026409f4d418d9a448a669ccd30f4623cc68fc5e91209344e6a9895c99a732fc689929b12d202440478d1f1a76334c2f98d4099a7344c0488d3b011a334c94d87071a9e551c4a44d13ab66344a8fac08f011a333c65a8d2710e647d493e55b582120c5469355b3867655d2466c96704e22332abac0c501860d7a689c95d1a2645263248d538bd225aa6a7c091011a147a689c0c5005645242e94cbf8da61634aba46eb8dd632fc0468cd7011e348c6a995b30da6344c3838d4eab67023466b808f1a46233c6ab8d438686350a6a7cd4f1a8556c606280c3062e0da26abc0c501860d926a9c08d19ae02446a94d4f8686233a689c08f1a4602446a78d570b9e17cc2c68968997f1b34376833b018a00ac1248d130036095c11a8cfe8dd71bacad785df197e0314015824b1a2608f419d88b8ab5f177c4ae55ad805a006c24291c32ada0f8aad5c4a10a45354e28f8d53129132fe94d86ed018e031401591b30da219ac1288d570b6a344a375c963018600a4276850302c224e444a8d39197e05143759123117956a623e83a3086616bc8cf9220a0f30eb483c8dc8a6eb1b4c9ba55a78062129ca53c521294e146aad2c08f012234baad1c6f10c1e4e62ad0c54d2475567e1c5926aab3b04140eb814c905b145c85b414f820a053a184c3090e5220b28fbd1f729ed566e38d87bcab3310e485694f6ab2f0754a37559581ca472a9f3c61127cd564e2aa8f0eab2317844f349e1a9761a024edc4890d1127064e089db13c1563e36d8336ab1b163430353e38d8e4f8aac5c6432b131a04ab28682ab0f546c9688682ab0b4c6420155838b1a56063298606aaff07b42ad557d8a4602dc272557b845e36b2abcc35d02c155de1c1851308114bb6a188034a55f1484957851a9c97392c97655758ca6173aab9c051014d2fe65fc8034a9771174a5d55718daa155c386516f86a21af42f28f8322de4652ab7c45d08aa0c1aa74c6d30ca617427c1c23d29d1322e7c18c8b1a0d3e0e7c1825904aa3e4a7c1cf8304be3efaab6c4f3076955ae030806300ce32fa0fdc56703f555a607280e11ea9559e03080e3053e1d12ab2d34d1f7243eaaaec52b116d437e35d852721bd464624786c10e0614b48c84e6f80a639baaabc35105ba0d1aa4dc58d293536a6aae95571b51558e08881150a395586240842aaabf1904183555d837a36a2aadc1bd036e368aaacd0430b6e3f024e8c6a313a129ae5ad8ab106a229aa7c6c6610cca11743864e31857e09f2713ce271f36407c1298fcc9c4f389c13082571f69389e7c6825b1ef1387e35988169c2f385c6be4dbd9b7a35c24bec66712fa19a270bce310372387a6dece170372389a6d4cdbd036e36a2aabc1bb1dd55556aaa85e50bd617b460b5555aaaa308c2f18c18aaab177c2f48c2ca47348e406a5553858a199aaa8c24f04960c7488c554f82120532aa6c109034d552e85c827aaa93115428b9282aa8f142c69e4d539aa6142c6a7554588aa4a0aaa1c1c902de485aaa0d0b921cd39f60e58e7caa7f0dc421f83c0aa7b046c0b3539388964e4aa9dc2dd0691529e0f381ae9c1307ac0b24ca39c12529c6515539810e02146d2553793722dd40a28a78aa6b105c84092a90f871f0c39e5533843e0aec1245531a9f6093c08d80cf02bd54be36686cf049e033c0b25487822e521aa96c0f5041154ae229837d079954a64ce81f31431549e5a589ad03e628a2a92d50d0a4214742d583772771548e224863eaa430fec290551f8a8214720bdc17b2a3b043c0b1551b8586093aa8cc1e902c9545e293856aaa2b10dc23444b5825212d289dc6b122761a443479324aa27133c1f155118d6e543e3779398aa1b1a9c28e8521070a4ee2a85c6d50e121534a84c4550801541e170832eaa0b16342e8550387fe146a979c6af25e5540602d94729cff109473f54ff8a163bf2420c5b90b6a413a391c6c30e462102a7ecc1f0c3a2e5a8aac1db011a03f48aa427f857e180413f54fba2320932a51c039020e06dc07081a7294601daa7cc40d255147fe07c806903da47faa7bc43f06e20efaa7ac107038e069a113c27f04f6089c302526183ae4982943c601250d38260b8816f1c1153ce2c386069d1f190c3414e378c86181a708c73100ed33ce0358cf31d1e38dc0b78e109d1f))))) (q (q (q (ReplayFast.packedGroup 6 0x24e692f83cf0d0124d61dc85f1126625a4378892d0046257430889350bd225ac1e4893d091e44f41c5934f123924d62f883b9229124ce1dc95a5231625744b585db12c6194c30645f1804617c4063802d03521634497c4ef079917c61dc87210be2031c0618091011a523a2f8c96912a225b406380c31292157c496852b0dde1acc048808d115e24bc46781a31e3a17c4a0e492f915e023c0468f0d118f068c46748bd8122022c21794b308be0e1c6a843b98046031c01683b909da0f32452c25d04ca39121dcc0230e420f241e883d90d9a1bb4a4980c500560cec12480c30a0600a40b084f9018e024404683b90ac2147c4528d308773006c06180b904120cec062835f005204ec3d180c500560cec12480c306be497c68f83b8914b25044e0892f118e22944999529037e248a44ac28b050e38f2390c4fd12191b3e32493428c1b0244047860c89eb1a9435485ce89d30a4c13892970f2d0cd630b860f12ba56944b442739f22182204acf5d02de3ada011c095117a4fc4011413f9c5636ec0dd8ee881bb480c70a40979b6a3b8c0dd8e248047025c01180c3018e02e4062923904ba03741af92cd067e09cc014801b027604fa139c0c7018646c427a84e90ab504fe06180b90402022c04688951141037609f8091011a147c01180c3018e02e4062923904ba09cc048808f011a037477d8faf0a16239a06ec0230186031c05c80c5247209741399121011a0d9c19a80610122022c04080dd1e063c046d18e7b1dfe110406c84c505521c84a7b40dda2420314061836704ba008c06380b92472024406e8fd51d4a3f4c28584c509da24ba139c0c501860d9c047808d1f623f6406e8f04812f008c06180c70172031491c809101160204014808f011a4a6c4a586ed0d9e46cc13981670ac619ac12e8fad1f963a8c7e38dd11dfa3f147e785b3012d232612e826504c63dda45ec8cf115e22f44b4809504c6099406280b9011e023416782711f0a3fbc78382f923bd22f604795a512ba177c2f48963293625aa45cc3a3296522568d78dbd036e1db60dd8db6812b02549f8890c84eb49244b5414d9176385a04ad575121a025413a80c500561db412888f9118a22542db814d1a211db6062876c912b023c0468d231a86335a3b6c5850d9a175496b8d328dd70f6c2d34095812a09d613a890c898f1a9472c43b9917222a46df88c884eb02e400d8503228509ce048808d0d4614820a6c08f011a342c1a18ccc81330cec94d4095813202540a693f112c505362ef88f2813302543758099029a16dc47c414d818a00ac12880c3011e02346858ccd06d2344406ec34311890266062802b04a2024404786fb01ba05346858d150132347421f83710b660aac31f88731071053637d80c3012200a404785b712c622f40a684c102ce140c44a8145196a330466482a7087e0dc42f9863f26ca3c4a0a6c5b704e5037606e85b712aa258c0a6827389da24e20a6c5b7117a030c048808b005213040b38503112a05146438cc1087e0dc41e0915b0fca17a412d8961196e462c0c08cc301be104423440dd818a00ac12880dd224232ca06ec0c5005609440488d1506e210fc0458c8d011a33340478d0b0df6019c06380c3010204240e782731a321c1c68882a90686053426082750ab6141c0d5876d228e1f643a283f101ba037c2f78d0d0302345a13ac56f0ae2345c67180df03720ee20a6c08f1a1602346668d110552073c08480911a2a10fc0458c8d00ce030c05c808129ee1f2c8ad90cb22be053406d81690402338a139c08d199a073c0488d1506e210fc262850b0a764a8440541a98122023c30540999a1617cc68e4095818a030c669809501321b6c1b440998132323c0d4813d012a334c2d886eb018a030c048827504e6173c353858d09ca0da417f84c712b2356c262893b0bd224d24acc08b010202344ac85f31932359404b8cde92b3023c04695b5199d131e4ac85e912cd09ce669827304eb026464781a9027a02541a68cd30dd6031406182750d4e13941b491230b1a16c4048808b0102023c046896d129225a449e84c7098a356c64b8cdd1a4e10fc1b885f307d6073c6b2891d0b86470c68c8951054e25f475742758baa025466995b10dda334c04c8c8f12da2524ad689510a5634f204cc091011a147c66980990122023429086a30d4e173cad68273818e0314048808f1f2106a666985b10dd6031c0618091011600b400d81a904ea321c6608c8f0a0e46c48a8856104e632f491783b484e70dc421f841304e5323e66980c70186157c275856284eb025466984d504e932260dc81f884eb031c0618091005202340b38563064a519ca1d41a9812a334c048808f011a06a46678d25196a349c2858c8e835306a46698095018609d49fd8091063234ea13accd3012a323c37580c3005209d41f58c8902ce1b6c18c832528761634376896899133224647c0c327f6024404686db06320c94a1d86a70a461bb44a44c8986e210fc2d880c5018602342608c89078909d63758371087e025466985b1018a030c0468275078232263e6871f06d20bfc1928ad5199a142c68c427586e210fc13941a98b621bac048808d195e3314660850b088a0dc40d4827387da21cc3ea41a9998a0244660808d195e142c0d48d4f129106a60488cc10116321c016801b0816104c65e84f90769) (ReplayFast.packedGroup 6 0x141c28b8d6b1ed20d0c0d5401183aa018c182800d22be45cc8bc801104810036005800d1d41349e26085b1079235f403391d49a4b0a7415a82b71ae235e410983051a4709043ac91a69a4307240e58d69064a35e268fcd85018202f405f80b91a3a321466c8c989a3b098c6c24d158232513a689c43b23b134366c080f91a03321467dc2651b0933e60f687070c0214842b14cdf81ee35d46c2825b04c235c466ecd77229635ba66dc5b71b09336603480f701a9335e0e582a30fa133560d78d6a99a7021c154915e831306246bb4cd188a21c1c667c56f0ac1333612c8d70998b09746c24cc384b235d2660cd77063635c265ec3791e7932d66bb831b1ad132ce07587e511f219d46c24caf83d60582655c0f504be3212650cd6f193309846ba496b888a25ac6c14c979aee48141298d6e991f0664915427f84c609846428d7507be35ec0cc90d71ade011c6478069004652ec6c1836d0872019c3b781db03ba35ac6b48085021213141df87c70f7e1c5ca7c82111afe09fc6b94c8f833203d422f8d8700fe35d486b8d6f04ae35c415a868105ad065e0cb8d76991703ac33a846a990f18048724c75863635da60cc6ab0d4616c42d993d51af92f3e22a957695b7055c198497d862e35da4b6c19d1aed108e211939292d710fc21c8d7f1b0202448ff49678a2e43523cdc1170f35258e12d8d8492c343446b9495d84be35ba03fc2a50ce603ac21c806704ca096c1308c851aee35c46b79205229635b46bc81cb12ba3c4c1b5800f06e21d2485491e31afe1edc2b3840b00fe360c2f793b892bb09846b78265190a35dc9028d6d04b635c48a58d79039603ac152843900ce1f348ad880f22be01fc04385ef21ca35ca4accd8504ae35bc7008d7692ab06146bb495181aa1e54787844f0d0d25063788940929f27ac5248bb115da06fc5f9494d9b52386a26bca6906a22aba267c4d7099e1ab24a3d43d16cd25165338351155907be10281b303dd250e4a1828b050a364a4a1cd8d050e3a5a4a0c6f30dea2b6a49cd0071cd924d649a8e710826360249ac417081a35fa0a8c16f02a124ce01982230b520ed2497c36d1e2524ae22d94c90b9600cc1e64927a56a306248bc105229d24162a38f0e91ff016c1da48f9881a5452473c4c5179d23768d1846891af1904a8248cd8f923704465c013077d23264638f9b1f9a095469f48c7918e097412b8cfa918f3de41318d0e918b50a4a1b48bda1de4a7467a48ad87c2226a455c8a711533c8412e8ce0914f098c12b8ce2914b124463a850c91470ad416748a19ac2228465682591c992286452825b1941226e64588a11192226c64588a1119233e2450cc8b04c2098c12b8d0c9137096c67b4741a91a18c63238682867b1b4419e4275a316190cac5934d0d0214942b78018804718c401195a504ea1bcc47f88f90c2a497c1c38741092244f2426c41d122d1d0647c94cf11b9008e2f280228e4312649b74631804617ac47945f1874616ba13ac2752362008c2f585e51286533c4a2427581720314167827488371adc9cc43358672375213ac335122a106c46880230d5e214c42f82751146421c2f8889a84eb0cd420d86310116023c46b8275013609846ed4631866a106c468891500461abc42a87410e420cd420d891511a2008c357885310be229c843863111351c8646b82752681106e01185ed12090cd6048808b011a106c19a8521091a147c29288b90e4222f4702884d0045226637a86f1119521364a785e712992016248812909611f7645688cd1b711c86011892b0bce249a318d1b1114617c617088d1004617ac2f288a911563c5c92f9317091a0e1c48a913c84eb231413a95a50be109d6462808f04ea526c2f8452384e2148a2afc8e71142157c46285f184e223fa2afc8d70a470244045808f011a026c6f08da507d6068c465441d88fa24e220dc091011611f421743b9875a52ca19ac0230bda251a13ad1fd0047008c39083b904ea0cd44a491b10122023428284cf09a6148a19ac3b9115e141c1dc827511321c844a880c7018602e404681f304060cd44b4893312da157c29588c71de90cd61dc827511321c844a881f3018602e4101808f011a231c7738271119d09d627d83b90e42008c048808d0be224cc13a841b083a0ee449683350c620ee40118939079225742ef89628c630cd41dc8023018e00b41e6893924ea344a19ac3b9126625a4378872112a21acc22f847d0c6225ac49e83350a4e4772318c6d51266008c06380c5079211f43328708883725a4063802d125e24744a880c701720244046927512d6122c232841b083b147c4a4441b81220fac83e83c90a4e24f213ac3b90be224cc4b4892d02d2008c063802d0a4a24d41e68963232613842bf89490922250413a891d07d6184c49d850d0b6a18943188633100a25ac3ee80c7005a0f342608091011a1a04341845f07ae0f3c20d841d071625742d790bd1e06345475380d9109909d61dc892d0be224d401180c7005a0f348c98949092225049a7827492830ee401180c7005a0f348c98949126625a44b1857f0a4a031431186651276247423e89392b5d24ee1f5861327b6143249cc09101160e8c21649358a4a0ee42f8893312d224b43908951004624d449c864912d60cd437886b3127524e629286f112a21acc49c896b066a24ee98b92371239)) (q (ReplayFast.packedGroup 6 0xda46be800b1a4602d4081819705fe0ba472c85b10b86194c32a8e1b2896046c2548d690ac6360c3db92609cb3348c14e8e45805e092a71ecd23053a00bc12482b11c7a35e21b4cd2306d220e4174800b1a4600c415882a91b0e35cc2e585ff2896354271ec97d1a450da6691829d065700bc124400b9a460a7401782491a46002c6c382b11071002e691829d020600bc71e845b08ba115c6be8d831afe0da412882ff001635a42629261219a53da005c02f1a460a741b4825102360cac1928d79299a002a1b4ce3d0cba16c422b8d7f08ba360c22d8d7d1a460a74081802f032e09f46b982a91af20da48f782ff062a35a271ecd23053a0094014802f032e035413e8d73055235e468fcd1f19b938961258e1b8b865282691cd71055a35e41538d73005e439a67dc7090d4218124b0c1cd1a250abe15784c50b72348a430c43d088e110c6c08d7d1afe0244430415199f635d2005c2a91ae5000e0ea806312da05bc00180070e5645d438d875302a2052c260800b0026386c6c3892b1afa10e44288cd30b622582003c96d00ed000e0ea806312da000400380030076052c6b7875d22a642f43e785b110a235f42e58d871c3710f4158915e9c2f35f470b85b31b09385e6be836d08720f048ad87e510fa19bc6c242099af635f41b6843900ce02444b6819708aa385c6c382091ada386c03480f719b247b48f882b71ae235cc6bc85b9039621cc6694e1b88be0f8a104cd7d087235ec4b6819704fe03ec64291ed0ae235c42dc826d02d2082270bc45508be065c15c8e1599b20f8a702c45b032e0ae466c8e01804636126f0c2b9230d376e4b18d749b8337041df4da38e3e2b52662c3d91af925b607280e912d9065e0cb8d7d1b460f646424221998a35c20cbc2211ae2065c6daccc5190936a603b80070781065e6d48d810872065c6b481e31ad602140e282211ae201940ee8d6d01d207a46bc82ad22be456c6db41979b52360421c82211ae201940e281971ada03a46da84c51b0607b40f38d791ad63da41568305010a457c8a7915b02de36e66428db787be36149218d7a9b6b36a46c081971ada03a421c82211ae201940e28db51af207946b580851b6e47546db8da91b02065c6b68db51af207b46c18567087203a40c68c85044235c40e280d1055e0a9c6c38d7307be0f0c6bd87cb22b620343f2853908ce11ac37d89350cda4a1a6dbc22119b635c26dacda91b02065c6b6843901d208846b882ad19b600420cbcda91b0210e41108d71032e076c0f081df190a35ac6c18d7901ca131443b4da99b460f846424da584b635c26d1cd850442356e12e8d709a8b163430085d09a3b3b7c6bf4c1981ce038c4b6cd6d04fe321241cc97d1af115762228c18844302f406782211ad220e42ae896d0492007c4aac955228525b61108cb4907308846b480bd019e05a441c8c852286007c63a8248907308846b480cf1aee20e418d92d68443033c4b682ff1a3a32142ae822102de361c6b6883903b6078410b90731ed2360ca6485b11afa498426284450eba1f3c1e1496d817a033c124801f042e25b40b49143107232124b6c0cf0492007c05e896d0ab9347605e8d851a7a35d41308d771ade013419c91428abb361464280cf04c609946b78d771aea4b5c18d83171ad215748798d6c907334746b747b78eba1f3c60c42219b0a35dc0b48623019e09746b882211ad20c6c124824f1a76088c26c932c8c7b0f546c0422182de35b40f08d83089235dc03187b701ca36046c282210c7a20e48ad8c1907aa35f260cc4c507851ede0ef8d79056207846c1844903b635ac04281c50e921edc6c2863d83be35e415881e11b061bf422480bd019e088431e866d0ce2133e16b8d748443034406785b10b66092c11095511afa088c2678c188f07003c6b983c50b6243422aecc8501c235e40e280cf0192030c6a28d871b26098c6b78d77042e4b5c85e8d5b063a0c4c17f85b10b8635f435687831b06079c6b58f6923a243043ae90cb1af61f3c3988cbd00ee12a400388510782360421f855c9b2735946424d45990a35146b2c2651ae9351664280e11a8a35ac0f38d83089235946bc81c5019e0324061806104c635bc6bb821725ae1e0c85e82ff063a0c4c6be85c50d5a047c65e8d7b23964304a38872a9ab7033c2e590728f0703840e280bd019e1314222873f031a0ac41518d811b0e1e0c6ba4d459aca32146a28d7d088e356c6c94d45990a356c0848d65190a364c21e8d811a8a07140678c8525ae0bfc86083cf1af5364e0848085038a033c3a14d65990a0aac1528d731aea404c6a24d6185fe09226adc2171a89354e6c080ff04be35d24b6c96d2285354622d83cc9a9f07a40b34d4584c635ba6a1c2a3056235d46c380ff08a247b26a0c169029607240cd8d6c9a7b03dc4514d3b849200bc0b1480981f6318a1ebc43706de0fba13fcd7707ae35f46c292051ade09fc1f08d8087af065c6c28d77240a20246b7801f07ae0984a648d750d023bc264bc67511f1065e6b88d85192e35d40cb90d704ae35ba698c3d71b01333e2d886391b020aec6b982b51aea0b0c6c38063053a41d44078ccf0c7a19c46c24ccf81a6033c37d86fd199e360a31cc2bb1ae6021c15a8d750586361c031829d01a6033c075843d0ce61d248dd87b70f8a18e431e85f30df61bf46bf8d830ac6) (q (ReplayFast.packedGroup 6 0xa40178197055e46ec3a3887706061f4c3da84c1098a35cc6c181f504fa03542f786011afe0dc41f8850728121bec1ab42af8c7235f40128029032e10d421c80d51b0203e42e6428d9832084c6c3832b1ae202bc6b481cf0c7235f40818031032e034c16282bf1af235cc1828343051a0c0c0d58445087e10e42838d831afe3604204865b0ade4612109c32b1ae2376c3c980d30c7235f41958d710b7202bc6b481cf0206065c15982b71ae635e41098d2506860c1415784c110ea25546c1877f12da1f146c0929303551e4e31c8d7d065635c42dc80af1ad2065c3c9897d062a330e1828c8786be35e24bec0af1ad20cac6b88955060a35e43c9883a92ab18e46be8447015e35a40e7800b010a018c3a487cf0e8e1c7c1958d710b7209023c9c6391afa111c1958d710b7202bc6b481cf010a018c00582ff062a0d663a387490e3e1f3c120ceb304810c5631c8d7d015e35a408180250052065c06b896d01aa3604227844b1b060c546bf432b805e0d641958c19254a35d2195c3590f2600bc4aa82bb05820ad46b98d791aea0cac181495586b23912407c56f0ab51e4e31c8d7d004a00a40cb8435088e111421c8d871b063604161920101aa03e43b5c15119090d660178359058218f64be824886d31c1ca04435986b23612181c6391afa02bc6b48085039e040c0059173098a360c8a7816900c60d0c18192331ad90d666bc81a10c7235f405780250052065c31e82c306b210d421c836901a90d660578639034218f4161820f0b8616c46b481cf010a35f4031800b020600c400e8025005200bc0cb87470e921d143da87cf21961e4c93091a71b06130422e83c106e235fc1ac86fb0ac612a4a2c824886b30d646438d728c7b52ac27a85cf0d4e048231cc0af1ad218f43b58d71060a35e431c8c8505fe065c407835e9077065c1af480f856e330a3b5c639190a18f417f802f2302054231cc76b0b6218f417f80af1ad200bc13f8d6d0392203c6bc83051ae209241e48638901f1dac0128029032e0f1c66f8d8501aa0adc1608da51ae918e631c8d30901b0c1492c8d788faf02bc6b480250052065c7dc80ff1af247b41828d708ed718f417f876b005e09323b5c76b1ae118f60578d6900c6002c31e843508b2114c226845b1b0635fc6c08d8703ae02244b687490fd20f446bd8d850cde23e231ec3d9190a1dac6b88151005e065c31e82b50fad1dae1ec8db48c7b02bc6b480630016040c018880d056a0adc1598d711af235cc0ea80870ed6457c4b6863c8eb31d6456a480d815e35a40058103004a00a40cb80d519b2035c07d8c851ada05bc0e4814b229e432c0008e108faf21846c385cb04951ede15a8793805e35823b5d15322f2054c92b8ad4877745cc195c2ff04990a363b587b5077502be057828d1aea0ad46b889591b690a3668080af017e00744aa42778f2635c2057c0af1af20cac6b889631aee0a346ba41f5886a00bc22d845d08ae35f46c18d7f0a160dc43db40af865635c403281171ad602140058103005e0744057820f04ee451c3eb843508b6117422b87491afa360c6bf87d90a1649f41b8834303ea0fc23ebc32b1ae200a43c9cd850c7f065c12d825d1aea336464244e18a3a102213bc0af041e045c6b581d1065635c403280850236046400580250052065c3a2843501aa09dc6c1863f087210dc6be8d7f09c2313ca95463f815e045c6b581d1010a002c1958d7100ca083c3a28029004a065c21a80d504ee360c6c0920101f235d42e6c259190909de21d8d8101fe34346ba420f804a00a40cb80d712da03542288d80815f045c6b581d1065635c40058103004a00a401781971b0e083c06b896d01aa3604226844f089635f46c18d7f0b721bf428580af10761f5ca91887903eb17bc13e8d72815f25b46c0844f1b06112c6bf850b015e451c40681a70a6e15940fa92dd1ad9083e6c381171ad607441958d7100ca021400585cd0c7e457c8ad820f098213648308d7c841f045c6b58085001607441958d7100ca18fc3a3880f0e3e083c6c182770b6a361213bc6fd065635c4005802f032e548c2f7827d1ae62b5417f827702c9083e31f80311d7235f46bb832b1ae216e403281171ad6021400581d122be45d48ad820f1c1205a40c28da91909083e1958d710b72019408b8d6b010a002c0e887470e3e0bfc56a82411ae6083c4b18d6f202635d231fc119022e112422384431b0635f46bf90d92a5517366c3832b1ae2019408b80250052065c69186d90da61b6c0b282770b9a10d4224843d1b06360424385608b9b17bc2d88d871ad60744042800b0e8e1d14407877b0c7e1bf46c1956f02d207440128029032e03542b0856503fe07f46b64277822e35ac0e8832b1ae20194042800b020600c4017827d1ae6084c1a185cd04ee35dc2f981851afe32143c98745228e09640d58d750a0e51f42044d239b0e045c6b581d1069a0cac6b88065010a046c08c800b020600c400e802f0d5a16342c2827d1ae6084c1a185cd04ee17cc6bf87930e8a451c0d582350a0e35bc3c2822f1b061c4437e8aec8f2700c40128029032e10d421e84031bda36022e6c0850016040c3c99165228e46ec0d584470886141c6be90d51afd0cae63a832a8b8b17142e686ac8f6f41141f8400b853a00bc691800b04910da66c080ff01f2364a005ce3d1b0e) (ReplayFast.packedGroup 6 0x35f40578d690016054c1078d870b7200441098d7882a7034c0a481431ae200346c186391afa02bc6b48103015625b460c8d811aea1f5c15c82b302a6361c6b9875b0b72368a107c149028635c40578d690016040c16282bf1af235cc0ea830523f105260a18d71001a360c31c8d7d032e13040a4896d183202a46c08d7501a615bc3eb82b90566156c6c38d730b722b54498828c829318e46be80af1ad213040a18d71001a360c0808d6b02060094014820f039207540a48d6d1af209fc2b8832b190a0c9c6c38d7f0b720dc411c83291b0209644288d750f9640cc86590cf1a8235da11cc571017e4a32107c1431ae208e46bc820f04270adc6ed420f841e0bfc11c883b1af1083e31c8d7d0982050c6b8820f0576361c1098cdb048108e631c8d7d015e35a426081431ae2018c0058103060a083c15d8d870426457c8dd914f22b609041de81431ae218e46be80af1ad2018c08182390e2e01cc6dc4241815e35a4005806322be45e48ad81431ae218e41208d7c8577083c0a18d710c7235f40578d6900c6002c2dc83590c7235f40a18d710b72188c0068d83020235ac01880250052065c043808911ee35cc6bf84550a2e102406a94090c064c6a107c1431ae200346c181011ad618e46be8031032e034c1078087011235cc6bf82bf0a2e10246c385630c0616e498d88f6841f083c6ba80bf028635c40578d690016040c00e914f02d209648a18c84841f050c6b886391afa02bc6b4806300160ae41598d871ae616e4043913115a9050e0a1820f057635cc043800b056a35d460c80af1ad20b046bc81d51a4e333a107c00d1b06050c15d8d730586361c043800b056a35d460c80af1ad2018c1608d7903aa1d243ec828d0fa21dd43a387b501a6040c0178197041e35b41dd81d50982156c2b185650df607f40a28356851b04046b586391afa141c28b88791afd083e0a182bb1ae6021c00582b51aea30640578d6900c60b046bc81d50e921f641618d8701a600346c181011ad618e46be820f098215c419390b71afe141c43c420f82860ad46ba8c19015e35a41608d7903aa0aec6b980870016040c01783ba8287050c31c8d7d015e35a4081802f1c8a16c41e187cb2196092417f8a351071050e107800d1b0604046b586391afa02bc6b4800b005e130418a8143078a361c1b38c8502de35b42b883271afe0a3489a43c5820235ac08f811d005e389218ac20f001a360c05481011ad6047c08e80af1ad2002c081802f062a321413f8d6d03920d9c6c38e1b0426094417f914e86cf18e46be8d851a7a01fc6ba4315815e35a4260820f001a360c054800b020600bc18a874303aa35e4017863c865711743839066864f11544164315801a360c0808d6b0062065c04480011afe01dc22a851708021ccc2ad840b0fd20c0e2b28466841f00346c180a9020235ac0578d690016040c0128029005e065c6c08329089e35b406a81c901f232140b7820f098215bc2ad85171afe02243a1420f8c7235f4005873e81530094014819701ae25b406a844f1b010036017800d1ae202a41608d61001a35c405482c1015e35a40eb86391afa13140808d6b023e04740058103005e49843ae87cf041e45cc0438089001e35cc6bf83c50b6243941288603064e1ab2107c02f060502a60068d71005e35e4054820f183235d415a8303862a0a362d8824a841f35e410786391afa040c0578d69015249843ae87cf22a600346b881d7098a04046b5811d00c6002c017917319a6003c6b983c5057616c410982511b0e0cc46fe86d70dfa24fa107c6391afa040c0578d69015249843ae87cf22a600346b881d7098a018c005820f22e6334c3c1420f820235ac08f8c191aea0ad4aa885b1062902a60068d710f6e35d460c82ff015e35a40eb86390a4a04046b5811f005e09341248fed199d00360578d69001a0c140548d78801b258c6ba86391afa083c6c385b9060602bc6b481d7098a002c0818315001a45ca054c0a91ada258c6ba86391afa083c6c385b9060614940808d6b015e35a40058103004a00a40cb82ff1aee3bdc1b38d73269a021c14680d712da038406a8d81190a0abe23b92b6851b075c26293fd0f9102a64b18d750c7235f41078d870b720c0c0578d6903ae13140058197051a02a4006801105fe321a146c9631aea18e46be820f1b0e16e418180af1ad2065c157828d06290c0e31c8d7d015e35a408182b3056e35cc6bc83050eb24982157c6391afa258c6ba80af1ad2075c262800b0206065c3ff87c8841f258c6ba80af1ad2075c31c8d7d098a002c08181970572083c1099173051b0bfc6614213805e021c0448d1d1ae507d615f8ede820304041098d87065635c40578d69039e021431c8d7d0016040c0128029032e0ae410781f501aa336407d80ff190a35b46c0816f087251848a78d8305fe20320fac2131b0e02bc6b481cf010a18e46be8063001610d422b845d0e9235fc6c187cf06e213141df41019aea02bc6b4832b1ae204041828d7905fe0a3441d41019aea0a341958d710c7235f40fa8d79020225ac2e641019aea07d46bc8c190426361c1958d71015e35a40e780850c7235f4031800b0206009401481970e9245cc3e784c1098a360c22e8de70e0e33448338db7020107d61468c190426361c1958d71015e35a40e780850c7235f4031800b004a)))) (q (q (ReplayFast.packedGroup 6 0x17361bb84088b931aec2758b248a7304a4632428581221154816405580aa37a46e682851bc513a623d8432899f149c5f0445b97d24fac5fe443583b654b220fc1e727bd0f168678560877b1a8c3558330877750fc3034367819e092a1accc41188633c2155c06d05550d5e310841e8657188404d87de8653183c9cd43278c4653ca18ec63b2a490c361a882dd028a0c3218ac2712aad0c4e247838b095d0c461ee90d70d110aee2f58c06851b07b42b0427787f6182a079c0a1017e03cc870827c844310ac8e38430841f1aa4350832e832f186c312857f09d1054621d81d90fa1050e1629034816b04441b140af81ce0c5203fc985135a0d444c5405580aa3fd41458f9280ab0a3c1438f8a807703a47f2401180aa51ca006c6610cd2115c305400b81c25372003c42706f5000e05780c1017e02e413b80111ada002c05a80af017201fc6428197001a35e41518d431aea36040018006802302bc07d8d7500160a8c6bc82a11ae232ac66e400b8076002c05780c1017e02e407f8d81002209da01dc00b0076376c6b8403b815e01fc642803b1ade354c008c0111afa01fc642843b087a360c6c385cb041d004603f8439088e11146c08d870022360a01dc217015e02fc03f8c850496054405780bf032e03fc4308d811b0e10e42e58d7c80170a346b8800b001b347c057400b80fe3214110800d1aea002c6bc800780fe32148cc8d6f007602bc0a18d6901f635b40b780ff1b02075406b80612a6635cc6699175000d003603f8c85199a0034005cd79051a002c6b841498ae20c9a005c149010a35ac0058197035d052617f81431ad2075405780d700fe3214030915f22a60aec0a481508577050c6b480af00fe32140058197062235b48e88cd48557085c65e4149815e01fc64280fb0291062639891ca82b3159c29c4143815e05640c4807f190a0a346b881430db2134488c918119820a3603f8db482b301fc6428d75199a002c0cb815918ea057a0acc18902b235d4006c0af017e01fc0068c848313002c0cb818902c109fe0c181608427456c11c415388160fba057c0af00fe3402057cd75015e36120a4c0031ad902be05785b102a502be03f8c85015e01b46ad40af804601fc642800b032e097413181531ae235bc6bb91ed2332085c18e8435062602bc65e8d7b078e35f4136816902921dbc6b64209a232092a0a9c07f190a09741318d71217a35ba03fc19700d23614011807f1b0e09fc15581531aea0ae415d864b01a9054e155807f1b0e36140118069032e054c6c084510411054e155827f0b620a346be807f1b0e36140118069032e10e40a982c301aa115c1098d7f0fca0dc443942ab84fe16c41468d7d00fe361c6c2802300d2002c05f80f701f235d46c08439055635c42e482611ade35dc02692d7042e0c4c01a8e1b197a0dac1c18d7b078235fc8ad8cb28557361406080bf004618fa13fcd8500460aac6b8827f017e030431f427f851a35f46c282ab1ae216dc03f8d87004609fc6b68069032e0ca40a98d75004a0ae41208d8101aa35fc21c845d06e2360c1e090ab10f90ca66c282ab1ae219b415d825b1ae90aee03f83f31b0d0abe0279142855701fc6c38d85004609fc6b68069032e0b0ca8d90d120e634846b98d6f055603542288d81055e19b433a84ce855f09fc6b6807f1b0e11446c0845d1b0625b4043828d1afa019c689829f28fa35d2155cd8501ee3262146cd8500fe361c7028d7506520aac6c2807f1b0e38146ba828d017e41cc6d242ab9b0a01fc6c38e051aea172c6d2428d80fe361c7028d7508b636140118069032e082606a82c31b4901fe6c2807f0b66331203fc07f1b020f646be84471b0a0f746bd836d07821f3438f828d1ae2082407c802300d2065c4b18d7512b235a41828d79056e0abc06a420981f23614034819715aa096c6b98d7523e20acc104428d857623dc1ec8d7d088e361403f8d8107ba35ec1b683c10f9e03e4033802304fe35b40cb90d11ae60aac1958d210e9230641468d748657361496892cb19410ca61308d6e85770f646be84471b0a01fc6c083dd1af60db41e0915b00ce188c011827f1ada01a400581970ba60aec0268217006a163c2e786630db635a48cc9533224e07246ba8d731af2306466942bb8c460f6415d85d2862b0a948af42bb9b0a01fc6c080f90046065c650828da3da0ad4104c47705a501fe1ec8d7d1b0a01fc6ba866f12da09fc6b683df1af608e470b915b1b061f9410488f91afd090622b82b919b108e621c9240842709fc6b6843908ba360c2b38c8b1b09083e22c84d3079a00b46c28d65032e050c8f6414982de32d20a1d2d101f635b407f8d81000735dc17f831b062e35a40018d788203161c2d640af81c235b4057819b1aed02be4b68d81032e03848b88d6c81530734829402581fe3782008cc85004a00449478d74804b38040cb876b05724802008c06d1999003696b895c801700c431c8d7d020235ac08e811f001610d42238445087e10e46c38d831afe360428b8409080217f4356870508f64a9a005c00d1b0600440548149020235ac31c8d7d015e35a40058103003a00940148197028635d49098d81041e35b40e4818d190a336407b8455228635fc0b480890f91083e008800d1b0600940a18d75005251f481941438286054e4b18d70802305240a18d710c72) (ReplayFast.packedGroup 6 0x14cc3874afd8dde1bd457e4e7b98062f442968c24924324840e381cf1d0924864908e7a9cf339e40e781c903aa3bb273cce79038e07447454e799cfa39e276fc45729d93b262548120992f03ac64b4eb3811e4b6a757c085204d3ab621b80e9015247aa753d371180d3a9687093b51ab917ce83890090be641ba750c06900964bb274ac49b095204ea44ac8950005380e80a8e03050e40ea617c087053e457a616cc2d185d3a4644991f329ed39fe2408689085e03c472c4e7187164cdc39f4e6d8d4a1aa42e84e59885e4a8c2154e4b8c3e18845c64e458c3e185460f4c85892a068c6424e418d8a293271ec457250538e636b85410e1938c61fd83069b33185c6cc4e2583e606fa439c6b10c2e21ca70bc6b127cd38460f381b098cb124437a8c6494bf29a430e8a5e9c0b0e8c1ba4e018d7217943714de988ae1002693c6a90d4e056c09043bd84d6526a160c3bd0582349a6f0cde1140d378e797924a9bc328a41a88a008887110c8b94db98a9a4b0c36a870d0b8236e26edd08d2071375e71c94e11d2119c66eb8f550ce23dca6ebc6750cde3d6a6e7c07521da06ba6e5c3e1086536a624086888b831b74250854d2b424b0c3868da906b60d7428d8457016e0e143d585fd035e37fc01785c10b2e56a433245c58b8a0cca6dbcdb713ce18444fa4db983ca21826dbc6170c1e2792156c9b10c2e26da154c2ad05523eb2435c86b168936d63d5851a9b5f51341034da98942153496186d50e1a4c8c64ac1e500e9135e26b8b54882b190cad0440f8d4a1aaca6540058c26001420a840f192a375c12a8dca8aab15547f14d4f8232353a6d2c6a90d4a1aac85c90e51c62174266ec3510e052a2e35e86b715152ffe9b98bfe9913071c64440fd81fa33724aec1c712b933460f68cd09b471b049ac43f787ee569a6c9c6d12a5d0a4e30a82929b23021cab34d4d9a9a1e8a6c3c2592099224e21f88929b0b10341eb4d8388723d4a428c32510a10906048824084ff077413f4d818b1a53a26bfc0e32ad135f606c8e409af7112c73f4d79836e53d25ecc6e117b135de36a95929aeb020ca9c4d73805a40426b8c2e1279935be034936c9adb1acc9894d6b8d66488a2fdc6f30bf5005603380149ad30ba4a284d658c224f426b1c61d25791d36357874c8cfb188433e4d618c224daa6adc6cd0ba1354e031913e89071bc424145a38c3a168a6a6c88d27ed2f6635b8bd8813f027c97d4d4b81de0dea20fc517083d350e02b910c9913036c6444d41839e553a69ec5170f0934c615f86010505349e35192c89a4b076437e92069a470b041274cdb8af6177466d486b934e07cc51148138716392a38cc813222d1a6e2bd83130bb61a6c39f45838af6160c9d6423f83920db402287790eea456c8a987190fa208e4435823f0b0618ac2df4421870e1082690c6c71f05347e12590bd2785347630f86e48ea305143a84d198aa23c3a68bc6cd203a009c69982c325ad336e66d8eba878b07841e2475186a20b74a7847458ea21d123acc6190eb134062c280270b9e0b0c6804d1385ba43fa686c6b318c934160d193c09a073fcc3714d0188ba199a29cc6b30a7133c609494de99c715ec9f14cdf8c36214a66ec4510285336e34d859c99ab04a43938ed6986b126c9b092649867186c9d04c2d986630b43178c309867189c3148c2a985f30bc61a86251865025604a8d36999f45ec0af4ccd839a072c7774cc5802e147a14dc09b21260a6a3bfc2cd0efd330e329830699831b5c1979579066532d6242850499670e8c2d34cab87f64abc254813b00b2014493149e18c16181415f86689287278434448a7914e250c6c84ca18bc64f92104c33106660b041044c999e723a8c0b78d0e990f0b041284c8587d649ec2fa4c7585c251a2621c6f505ba213a620c54d183312846ae4c15887211a23e1c041071e1f0c04e4bfd8af21a44908860697d309dc353952095ab18bca034a35841e17424bed3450d0125b60f5856092d71354a43418d887206324b1c1c903f125760b894a292b3135470442e78d520ba417393be92ab126c1fd92af097d03ce2c382770202498c10c805301e524fe36985470cba1c222e6c4550b9924de0d781b303ce146a498cd4d0822352a454c9531d91229e04989431d2a0a3c7564879803e00bc09d487785824062230c0bf08c121d621c893690e71bd440b4861a48e1c32428c1e91ef920ee2258400907311047ee482d83be3d2410347a98172030c103432984e20ca21a3c5f70f520d1a406c2e11c164dda051c05101451ffe04d8271047a373a3ecc4a9094e428a3ebc6430f9b1b5438547c9a6e630523d0c03304f60a0415f87a08f8b0fec0c847b78b2a09da3dac7b50f6e339c12a8f368f6f097c1298ce28f6b3c9467082591e411e4e02080db03723e840d34783805e007411a477f8bd2186c314924d25a51dae86a8d4529351d6e3dd85aa8eb3119433b47478e8e1d64454875b0ace340a3adcf8104ba34123acc8a704c6095c68c85671a2d1d1e3a38f351f52159c7d347478e8e1d6412a8f430ace3faa3acccf50ace358a3a3d2911fd11d0e321870a8c8f557ca4d90a52515191632386448e7f0e2c94f43af875e12fa38fc58527791c5e1708339026a0bf2331c2e1067236ba31fc6e902e61d7c432463d85c20ce488a46398792009a301c433085e)) (q (ReplayFast.packedGroup 6 0xc64a8c49318876119a494d13d0d264e62487c38b00da1a44349921f253d24260918dd49203524c34148fb843238da47ac6a50d520b8c3a190e71c6d208e4118dac9057217499748239eb6208a3c0c82b057a089c3c09540905706444158e3691df3a3c471868091d3006432186811d1e462c67d86051f721a843a148e380321b5c9408fb90e11237e2478d6091b300bc9ec47818d4651b4797878091a7196c13d48c187163e2245ec051097d22c61fd87650a3d227600c8d9b2a0600d2447c5410d4e1a8428d85fd110d0d5600c8354911b07fca5c48878a821c22415c5932a11204e13583268e4f1bcc850469d848a503a33bc10f02c1184e68a81608b7b24c4648458386da0e3a287c68f0d32537a264c48f1a19125e2938d0488c708f42f1869c84770b7411d834f06150c2637986e485af124429c423f91563cd467a82551e85033608480cc821710e41df40cd8a0e069a065c6ab097d03262bd8c8480df02ac03b406d8c3a204a035c7271d7501a62bd919c80bf07340fc401980da00640348c9b11890066460890f00be240444688f50192237c06586c5003223a427e84ff09e6242444788d90dc621743f685bc8033032c06488df1182243c02f8901111a23d42b2806b1212006413a852511f64b349a6857f019901ae06488df211621743f680cb00be24040378069021623bc97c806b11a60dd447d86f10c264c42085c0c911be422ca69885c8197042c06588e88217017c48088c1121e223427e94268197017c48088c1121e223447a80c911be159449480cb1212140c447833b1162051411e8e068197017c48088c1121e2234a1240c980be2404460890f09da13bc2738909111e236406487f310ca440435c888d11e90326460890f29c6160c47140bb8c1e189433b406b870e0e9c7cd405f8192042c48485ed00d60b5c47480cb1212237c47486bb0dc6216c3fb88631056217440087ed110e017c0b484fb11b202ec24791971dae238c86f850f1d76132c26481c901d2125c23181b7047e07da16bc10b121217b403588df0d761b8c42e87ed1dc1032e4478719113902ee474890911be1aec3718865102a4b64469885d0fda236475d90dd070e117c87095a311f501ae460890f29c6238c064810b121217b4184854511d21b54065866d01760b5c036806b00d213bc27386e9111e0d0446c885d10ca0b843f68815066e46dc2b58569258a048c651817102d619cc66443099182243ca7188e309de13ac49484e7111e1ba467988d910ba048c3f691b68217032427e8018819b0d3431183088193042c47a85e3019619b405d80c912122304487852509da0b5c9a680cd0216199446f806f00da01ac034895711de140c70284fd1252223c469848b0c76355445e88e908ca0be47074957821623d42bd85250192242427688df1182243c9a68623259a0d34184c33b067e22c4447814527c608f4184410b8192242427688df0cda032c05d806f00d601a4a1784fd11de24a4281888f06760b5c45885e91f7a05146aa82591c0d032606488f51182243c369810b0a4a19b4037806d00d601a46c085d3004e175431188ef12ae15e47a088df0d76355484b825f1a05042e037806d0bce009c47740c98a4a042c31188c1121e032c0648e7c9f4322d43538d5c82171ae42f086e310ba1fb4460890f0216237ca7184e709de238c46c888f0b07201444e410b8b62042c35c85e10dc6218c392885d0fda160c4748ee189fe223c2de84f311b116f6765889c8b0719b406580cd0cca14943ac852711a6238c6ae849b11b23aec1c390e108be186c33b410b8d72178437188630e4a20ac42e87ed110e01ac02f8fa109de237c27f88e90eb213ec46c8ed71d7601147708ebb098a042c2de85818b02160a7d0c6e10a4a230448787090dae0d027cdcebb11b13e2e24d83a1097d230644e88c111be13b448484eb11d21adc037806b09de139c880888f11b221740f981290fda465c2588525091a37fc1a048c1918213f47c58f9189fe0d02460cf8b116223a42968019121216ec1a888c09f173e2c432881510ba1fb444e8339111e3b2c46c84f3270223a27c5c33b10d224227c4c6b123493e167c18b8889eb1aa435286ab0baa49fc27a4f838c0a182c15f954a881f0af42074f81875a41ea7bec24d1eef162c10b85a89ee70d74ab8400ba0b6413c222800a9c6b49ac06ece752829002e8278f6320b23af40058d3e812f025c06e4dc59b8a06ec0dc8e349b8b000c0db8dc49b43023497a4097812e06f40db8da09ed337bc0de8f629eb71e741494f4996762d1c2938b2e9e7b169c11a4dc1882e01041b682392b360e42466c8cd001e370261bc111186d3cbe289845528d93ab62b38eac9e3b111c1e14f0f8d621acc5d74a8b8d762a2a452c9a9163e2d7459d8b0d144a04a41f588a49e1b421425f4efb86a22ad25fcd2bb17f13bd61ef804d1df63c3477a8217009a01a4965824b02aa08d406287bb0b4d3c3677d8f0d2596085ca3183df009a08d419c94a50b4d3c361ef804d1de93c1636d8ed49e07518c780d43f25013bfe0d881209dab0b848e64b15892a2c52705c6ad1b3712a4253803487070e0c70548a992a622a46cd84171da93bee0269143017e41cc1ef8ef5a4be483a778c2f506613bbe38585629ddb0ddc1d194f308053b9e21e867308d53a1606884009cfb) (q (ReplayFast.packedGroup 6 0xc5c65289c123ba21b415d44bb89761ab2495d05b24ea153ca40868891571b6c24d92b10f6625b425f81e50b1a0e84a2f92de8ed712e4356454f8db601e417088ab12da153c82d892b24360e84219918907c643543b59099293524ae03c88ab09ce416c93a86db00f20b844b6905b0c8e2e249c5892a9157416c03c84e70a9e0b845f392b1290e22acac74be780f2416c93a84e70a9e22ac2c6938b00f2163c85c905b0d5e4224204921b2202335442e4bc98c821a022a7d05b24ea01e423e854f0c82139c849496d89361ab2495d0b92731153e03c86db00464b9412283d507b6173c353858f03df41f425f415797922f9a03cd05b004601e427781570a9e07b40f7864906b6192e23b868083df153c0f6892b0c9607ba495c54f03da24ac9a3908892574d0c2b0454f86720b8436d87a31daa0cbc0f581ef0c964d1a0f7c4ff0ac105e619c854f0669055e82d807909de49d485c8157069a05e4880885d0fda25b449593470c46423c85881ef1dae3aec0918387066a37f677a83e292db416c03c927502f21a0432690aa82f3416c03c84ef02ae49d485c847d091205e49a386411bf905e619c82e10db6008c199821525c9055e19c82e10db6008c76a832f02ae091c23b892b12da3bd40bc8334925724ac9a3496d82aa0b8401183e3055605f419a447788ee122406a4867a9ae21fa2a7cef5033d131e36d946483df17ac5d84079a0b607bc43386e10a0a0b8426380790a9e0f2436d85cf099a386a2a7c54f098e416c455c5c30d01153e263824700f2219c36d905b004611f424480d51ee6153c32390ec898f01e4433905b0046131c4b6828d21f21924455496d85c225b287cc28d03da43c61ad80d492db1b6c3d1896d066d131e82d83c90ba6131c324864d09aa527cac7407990ce1b8403c850491af526c84c88d6a1df1e0c2554dfd95f20c8e5c4939880f3416c03c81ef88ee0576325868080f30f2403c905b0db60c8c0ae85c30046091493a88670c822fe493693dd03de37f4876caf90d5e335442e88692a4e17ac4a74dfd874a10b48c483e299ab2e2440b41ef80f2416c36d83c9064605742e1927528b6134431181ef1bfa0d3484790be83df01e4123802320b6122406a86db07920c8c0ae85c310ce516c268926d260a0c5c0f7415d8792091c011932d0d4e057406a88ab89121a02191c6ab0646139203cd05b10ce0f2498292750db6008c46b85d3287619343538fe902ba0354244807907c6016c1d28b89040a5444a9388aa90cf43b4292905b10ce192431184eb252a3352876d05b090a15dc82d84eb10ce193487986410c9236a484950df894e12a420180430a3d43660108d72a1731adc85c509395f2424c434908b2161219e9a1905a8b931abc42b939921ea1a4c35d85c910ce143266accd5216142fe2f58b5499ab17ac66a50b98d7642c62f58bd2a1570ce417086db065e0ccc0f48364a0fb04e483e50a98ac2428e0f38520a00f1a9c2ac856103d6079c803950ca1430d9419b50939712424a84bcda901e20dca849c6af233542466a184be99ab27ac5d88cd51491422632583c70ba5416e2f5905aa10b117415c80d4a0ff1bd488241ff83fe050a1cac39508550a6e310829aa0fb04cc01a4539891e14e283dc6a70ba128d636d82b7057228d283ac2e9295941c6122943aa0df18649f7480d9b362032834c6ef1231308637786f118412b9e3788ae6a0c3043c1994d699ad251aa82dc5ed16a1414e6c09045a132560a7f2c4a31fc90446088813a8e47051416e835121fe1e7c39187a70a4a54ec5fec1a12561195e1358bfc8cab195432b80d4a07719549428453060d40ce1389032a073149c8785037a1720a021acc09b06b140d6117918e906709c4419501d8346125480e503387d612540d190f90a2140b61f5907ea04f190c340501da4f6367280ac27127d11e063a187810e113e367c6870aa023206441793e8a013068c848500782420ebc01a4ff58d5a4f7425b842a9fe702fc85845338e1e077c2994fef8da6194c3884e9183ba05926acc0c101a20802649c50b1d2116f62de8d59081a105c64945498a921c327f6c35b29813c3607880a4803300647864eb380323aca6d0c0191b41382e00c8e0a9b3700646cd4bf980322fe26a1c0191a8503f600c80fc928700644a1475b80321d6a173c01905cd1f6600c87d8850b00641424fe980324ab27f2c01928093f8e00c9456901b0064406464580321912008c019002132f600c8cbc9fbb0064a804025803200920a1c0190285254600c89509fab0064a2c47bb80321eea7dec0192ac93ee600c95889f63006487e4faf803245523cac0190f293ea600c94ba9f4f0064a394d71803235c27cdc019292d31d600c8c749f130064a234471803211c27b7c019288537b600c8dec98ff006463f4f5b803249527a0c01924d13b8600c91f09ae700646b94e7d803240ca707c0191edd381e00c90368a1300642844de78032379a6aec019217d355600c90a281ab006406a44878032121a01ac0190069345600c90849a0b00648444d038b264f2267ac5411ab91f162a0951f2842147a113c64307f61f1445a82270d4233ce15e87428e3b1fac16e871c9993190c91687090d461a8436b851d1dee38da64dc6212985223e3218541110e223c91686a30dae38dc77b951e992315ec362912e92af) (ReplayFast.packedGroup 6 0x4ea0d0c5c90046068403c82e11e2e2c345ca8b6d1a661f644a08bb510ba0d3434a4bb58d5e205a34ac6af2202422c34a8b2d22ee2aa25b6c07905c205e478b8d33046608c436b913102363bc2586d31700f1238e08d83308b9306840bc86d700f21b840118d4d11c6193c17085c9046208cc87e90ff006234045da80231a9a1b5c471864f27aa19343868b0d16da07ac93c84771c2a276a5e1c2e105ea0cba2e4c179004601e4471864f1a9a0684370913f0b922ed649587070d12381c2bb85048b93008c03c81790b5217c489a8d4d0b1643f489f82e111de068436b86e10e1a0cdc29281172a1a14144a08b0b0b912db636b85a500460b9c356864d1a9a1c34586811b03d605841559464961b41cc19b48e380461a04471868294970e9c2d744c78bca186c26341a196da06848a8474d8dae3e34525870a83432db40bc807900463dcc32684770d12347c5da8b0d00f205e43268b6d00463dcc23b86891a3e23bc6bb80d501e227bc5da80f705ce169c1f186a721f2444478284d905f20d3409081a116161d343d68bc318ef4e645eac6f50de22aca5e1c6950d720d245584bb5804619347b984770d020b9c36b85a90b5e44d4353815b066e1c1c1e88dfe96db05e436b8079004616141e49435004e09147ad8c7518712c362d28c7494970b0c19b49ef874610ca326c35b0ca24a022d5c621161911d630a89f482f305e427985ab0c9a11d45b68bd90bda17945da8bd513de440442e87ed1d96292a5b6c4eb02f111d62f680790c9a05e46998233046244c423a85850b4e1b6c98b82e10046382c1c3941717862db45de86212a1d2f0e3269417178631dc2574475a15611d22d5c4ff02f111d636d83c90b564ae4013847527191e3e37886150f1d457617c8018a2ab1b8428250ed8b1243b27c0c5a7225e3e028a9c0cf05a702f4169512f8d421aa43538209021e058406781e9225d05e60bc864d22a317b42f28b56a29f0b444624f0585c2008c36e8f05066d444617080230dba0ccc782c15b21f137f66f6911107c536be1f180c10799131e30a8c2882f301e4a6786e100f219348a785ab0a0a01e48a985850db605e489385a882f3008c03c915307560e647b7864d0db605e42638d01867241d46aa44c78db6009c2c285d1078e18ecaa984c682f31b6c03c858522a60eac1cc8023048a00d40aa943122a236bc78281df02f116ae2c286db00460f2401382450b563d6c8558d01260916ae6fe85aaa2a7497c03c51519a6601e2333c2470ccd453e03c86eb8b0a1baa6d7cd5502aa0ce40988ed51b5e067a527cd590aed193603c914f0c9a4d0c912848523720b3ca1c85870c76008c63a86230c7646e416780f121e615dc292940905f60bd4a2e8517252a25342f28a4ea29f01e43269225090a46e416790f300460b9c92f86db1a6616141d582311c1613aca048576a293150c2bb5091a952008c2d386a70d424242886c6f10c2a205a858c3db0d0942ae2c39434a143188457f464d80f2008c32683a71c435394a5486a70b1607ba5c0d47d2381193637080790c9a42ac5c0863b0046161c63a8504877743441dd4b8180f21b8432690ab0a0a01e432686dd00460b9c8868233046244c40ad90ab22462be47108b8108be428406890b09c432be4357952710d2179442e8e21161144c60118f70a21b1b8403c864d2156141403c864d226a4f0c0ad85a90b5e0f6c350802305ce42840689130a157008c19c913f046608c485585a71eb60554098910ca27f0ce42d4871721553dc67ad8c0b8f76169a5c0c6af17022e647b88c0a970321a4a888865262a2e02850d1c101a6092c8505135804616bc9e18f5a9817302c9cc51318b5e18ec1ed91c0a25f162c125820ea21b4ba48868ff325d250ac19650b1819e25bca2050ab804642c40aa87ba8c9b1b8403c8d330c9a533c85585048c9b01e42c2864d24be0e6469986db00460ce46aa813102aa4ba4a158ed48c9b1b6c32682470ba1449e1e98ef5004d448e1d1837508fa17c498b823308664456050919f29314446a95842ca21b092c77a8ff3033d42c635490b0a1ff008c3dd8cbd0b4d43f6a1f9346a1631a8485850f99aaa162463a4c7f8b5e0e7463f50ed8b1641f2858c33321620cc285cd39f0ac142c67bb9462840f03040688206a15716140118c74a127161463a508982c20cc282dd0eb2861152636b835d0a91401e2479362974744f45d148ef8046190c4774ebb8c3a205a03cc0791d4f17ac2f28b4c9ae700cc010823499ab0f840cf4c1b8a5a437234ec5eb0d392b9e37a8ae697cf17944f14be59d4e2f92455d2b108aa153a34ec5e51835153e24d92ae82bb345435640fd817a4f3a03cc07909f601e482d80fd02ba153c011813902663fa417086491ae61a7483e454f85c2008c09c81331fd21b6c2a7415d81fa0b8403c905b0046057445587a312570d741ad847691571b6c2a786a710db0f6c25f415d82ba03f403c905b0046353427984e72221057607e82e100f21b6c82d87a302ba153e4b6854f09321ab22a7c4f30ab1057601182e100f203f42c6858f09e6164482d87a309ce057480340fd85c201e436d802301fa04e40998fe90ed50aee17b833281fb416c495847d0db6008c03c82e124ea153c4558647171212241ed84bf09321a9ca63848508be0d3435783d507c2173ca1d80fd042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48274fd4e1198d3a4e04b82550ed9363e7498e9f0516363a828d1930b6a16dc82851939f8a16cc7e75187a5664602006c00d0c0d461615f827aa303181c304809106a91a5602c869493eb3de46e8828b1f59275654286e4937b186c4fa45a3937a27944ea85a3136932360188021027526361458c8c9047263441189b081bb03746d6517b807200dc001515d81c207f2267c2310466457222dc4cf08b5304e5d2814515012f2ea8c8e090e19116e5e58c130a62116a267d3eb099e116a8bcc2b90cc9445e8288fcf0b6e4172772c6f51a19288e5af850309f213f44358a23134e2c740948b4509da2cb477287f50fda1d844088173222e5064296833b25362d82738c1290bb615ec7385173a6ae1b8a443c5490dae15044438cc508ae100c3e28031035d45c636b8886911b152449f8fed08e2223406a5169943e068c59b4fe99e3e3fa47ea51658d721aec59550ff8dae1c3263bcc7721fe29b2845c2c30e1541e6a95842a94eb29d437240cb81960bf270ac3b91c2931de845907918ee068435e8bd50dca186cad48b5c9c2b04dc70a508b8d7a0684585908aa27f1b8c42e822f1c3931de36c86bd18ed09a643882688f1f16143c751359dee1c3a84bc3ad046208cc00c4b15a81a2c5270ac3ad1b92400c70a84be98ff425c6ae4adb95b6355463f511597aa0684888c6d926210e761ce9366a1ff068437890fd8c2a4c42876c2cd203d42fe37886e4a0f31af437881a120f142be1cf8f88a1571a8c38650919dce3d8a845cbd50dc9416e82d813aa0f72c7c58d8329154d41e630a86e4a077059470481dd0aed37266e483b921da41e2773d2eb16810ebe35583ae946b0ad451a40eb81d63b9a0acc43b02b124ce10b893283f703a40fd418d81c206326dec6a51b7940ce0f281b0a01312042194f0f856e42ba2aac6d50aa92b6e2c48ada9a9f1abc78743218642353a801c49d28053fde378916899f3117467c4d718d4e35c266bc0e719ad00ee0e6803a82b307340ac4933803e24ca0fdc1cd03f53dde31093889dcb2c7476b8b2c9157153c20180d11b8622aa6ffc1a112824c42506ca0d262136f63558dff2a3d0576369815c9897187c26b415d9fd2057260ec6ab28060ebe171907d075e3e2258acb1516252afe2a08f5f297128360d086f50d1e1a643788a0d159a33c44c84a838dea1bc46258a0d01362afa2cec6af10a61b9440e86910d761af42ce8a8295e32bc42ee8ae895df189c6d14a93876e539a3c7c6d31c15131e31c93af276506862f681a1098e1e3c54944c795de1e3c35784c7183a1bc48014c298bca2e4260ec1a10bca30a2263c1a1098e4c5c5ca4be596a217745ab4bbf8062100a3c7c5ed177e01e43c793b30c722a1e1618f7704911c7e119871e8f1f01e40d08a8703421e3c5ae4bbf8bda2bbe0d08aef0d7a2f943788bbf27312f960d085eb18392efe0d0937e952701e45494aef80f217ac54a4a878d761af45434a938bca2a624f7c07914fe179c53d4929874210ca3e6c5dd14d5155e5df8be489cb155c91d43238bba27120d0c1a115263fda0d0c32309d63fdc0d095a900f227ba191caef06463fdcad481a100f21b8428284e5017a12244ed80f70dc2141436a807910c2134c49483e289cb008c36a87cd18da1a24341821507b60f5492c85a70d4e1392577c1a11fee56a403c84ef13df2a142f28aef13de4e62494c3870bca24a23b6cdbd2ab61db477247cdaae21e543e64a7da73229d634986bd0d7229f453a936315213fde0d08ea6950b1ae45424f058d520b8c1728ef19eb6169a572c5eb0bca2b9268fc4850d1251fc9a14cbd88fa139c1d0921b086654ac9c34a93a9ca0e9c35385af197a12fa4f7c62116110c8e0d083231a3e2a4c4f78ef10be1347e0d0847d15272a4c68f4ef180a644526dac4912011347e03c8a9d2202217457c86af1732205a1cbc3a9072e3e22144c5d326520a2254bd51127321af454b42898a361a8c83d41a185124c5c0118d4d1a3e2e6403c81a115f2349654593989a3f0a2498b8a9396165442224c4491a490a260118d4d05111b6630f8615169d0a2603c86e105120d0427f80790dc20a241a090bf15261b6427795110c3e36d220dc05700690a2677880231a9a0a2484d8682851342fc549807906c2347c80b8ff70512106a549c07915253bc64b7807906463d943d14323a17e1adc68f83230d02188c03c908f152717ac26b432388fa0c8a36cc079152618542f59511152d0f1e1e3855a8c731b6431c4d1f8bd63082549c0790bd62a4a419c2dd10652bbe37a86f115dd2a1635d86bd150932f6099909092532c2431089289767026c68f492997662174880868f125229f25d9c7ed0d5e205c65e86f117651e3e357878e99871a846614e15893e35526ffc541192a1c326dacb4f16822ca4557870323520c5268fc12900052bd637a86f115e932f66808928834334cc118925f00b6008c2c286d903421ab42528cbc9a031a6425744f585ba40ca0d0c02309ea0f2c7c44179821e32ba03cc07902f2068452583a70dae008c170823104663454356858903dd28b630a8a2c99871a9c2a08db5110d2ed66a88eb90e112b6e1ce85a68b930d7456d41a1834217248a84b6da1ce2c36a798d2f0707196420041a185c205e436b807900463c5c0d08cc30c760dd481d83830fb20e8c2004695a862) (ReplayFast.packedGroup 6 0x233c6df88bea01725644304f5f96623b5c59045a18b42402c2bd8c2a990f42dc7af425184a2321c8454d8b840a289c5388b0f166247ac04d8d8a977f223c3e28cb529711f162a08d5921be1f1428d8bbf008513d65138a71161e2cc455b8b3d09ea2d7a874c5711ebd2ece5138b0f17662c821acc20506b132163128c848ff3392c3fc8c55840a1ac47738c549b67289c5878b3d156e068c04d8db2945f1a8ca8f493b947624ec517502d96be2c3c59891eb169240b459e50c38dea1bc457b448396c62d4c2418b58a157426c861870aa1230d7c7c65087944e26ac55b8b3d164238945a447f9a3a2205c3fc89ab14e22cc459e90e9169139c613d90e7019e034c32d8eef0e210d665138b0f23d60d6267dca2713562d645878e711641315e01086a118ae3f9467d86071c761c3a7f2c021003e196c32c827b0802182a26fc4a509be460c3864f77836207940f3870c9d0b44d428e4e3ba1ce0af41af80331d0938b6310861b17350ff61fe86590c0938ae80c87089947328c7158ce702da3a1a67ac8951c7533c61bc91c898af1c14a848604982f1004aa291d8974701e42cf885d0dc649c434786bb17452f9665a83e297bb165c984420f9aae083a5c7c61f171d2ba63218ae90dce1a1c35094891c6d11ce321848108e62e8471b86a10e8655fc3844ba1a1b6439c0678af18ab648b2574c6e710762f7256cd1d520f92b3e1fb859724d9234e1aa88d30d5a00cc85d4825904a215a469c355006a2f6c30288d30c150e6e1cd8bdb04412b36102913b21212b268d891f8941f44ec61893108f23283c37440bb8176446c3c84ac18af616fa484c61b182d167e03c86af1036205c34b86f50de22b9c2cf8acd04562424287406d8d1e1bd40368ae895571ba43578b8b141f217c52c88528ae738e42a4854122e20d6c2b98cc48d27283c3494a918a1a4df42488ba08d6b2a4437b84ff0d6a1a4a54ccb8b102d282e63b8a0b18822964548ca991521282e5428a0b15231abc880885d14f7481c40b4a0b8dea282c63c4a038c36300a2e8ca03240e174252cc6f30dea2aaa505d2c115e127be5568f7715490c26843820517161abc4f7910110ba0c2462b881694072a1430f8a0327321bcc5554a03950a1abc37a925b14de2cec5ab8be5165e0b7424a857b1c591e0632186d5082a1e023d2c6f514f91b9e32187808d271b9c5c58aaf0dea1a4a373cc7711621e944c78a591592282c56c86bd0dcd1e9637a86931fca186c3d291f08d274e6435e8693130e280c0948a7a941f2e2c35a48b18a8233d445890aa8d6b1ad43d28a910dea1a648808acf141e4512548c6b50f4a4e6235ac5e724b61bd43478699140e262c6788aa68ba331dc55786f527321ad435c86bd1522194c2e8406d95822b3c578806c95331ae435e8a9113df1a3c35c86bd24b62a62349c6e10d1e1a4c4f7508796a23b9c5a08a69160e421c23292fe98af1bcc59d8b3514362cdc2f381f318ad27be98893991a1a1af44f752078c36187c5a843099352268c4c2899f1fca179c35e8308868f31dc4a38b5916be29c45b38347156d1c8e3918a36a407297caab8aaf0c3a2a924a2c9451695480632091ff8b1a4eaa54bcb0716aa18843778a96a35f46bc8804ceb99d605b474551fd98ee2d4a5c7c621171d2dde3108b76a3f30d544b651eb935647ac51351f588fa24a2241c48316bd47a65b391e923e71ac45a951e9928e2ffc57e8b59102e21fc97b8b6289670e2c259873ea35f441442e4ec780b201442744e9f80b20f8a2e8c58d0c0e42642e848a9a2c20f7c27445bd926a16f40b688a880d7311c70e806b128d375e7348ec702d63d9a5f1c58d2132386c3034a0f941e2b3c094899295472f8c4ff8145154532b66eb8e9f1959385ea48868280d321540348e16a15f1904a4d94890d0520ae26b8c4b10553ffe2bc8d8887670ecc85745cd86ee108c2e68a4f081137c61388aea85173ffc7ce828b1be1385e70b8c2a9e332ee41388ad08b6b16d42d98fd28f4337dc835841720bd164e2c987a1235d19a605f80c10cd138765998a6306a22aa25b4c6ef23d12a0630f8b6893df27bc5404b698c422da2415c94714d61f3470e882a988f50cc5914bdd8d42304a5cbcbb9172e401c5ee4a138dde1bd46238a1301362b12733c60b230a18126fac7c90ab2320478c8e671bea06ec51b8a57263e28ea8f8cbef23df2eb43738a44a3db31c49cc51eb83e62d224fdc5db13f51f3626b87cd128d477e05f80a0a3b7166c6e042ad855a186430e89e69b131ac49924c13a89218124ecc9f7130227344ec899513d240744dc4b6f94662b445b78ba71826026c0d18d88a3b3196438751d587fe153a8e8c6f30dea2b7a749ce931fc930c637986f515b12b7637986f515b9308e61893d3184546b68d68bf2a39b09ec00651bb94662e9c5688b6f190a2e928d9d41526f217d28d7c3f90c154696a598354868f0b74138862f068d46769ce851c85af29344f88bb705ae2fd28cdc38b1775465e69f8f6302de3af2608c6f515d92e2e30d861f0c422e2a5fdca5317762fec57d89fb1c4a30425ffc61b0c3e308a3e4d3730f922ffc2938be29fcb186c30f89e69d27186c30f8a4518062ba45d68e2517dd39ae04d94549c273a4c1804dd79bae05c40b78e1292734c1c7f28034926b24d449c8e6aa25f1614897519392ae)) (q (ReplayFast.packedGroup 6 0xff423c8b8500db01b416883fb104e1a6c5a98b2114e22d645988ab716c6123c16e86c70dea3662413d555150a1b8c42e881b240e530c55792d315611a6e24d94a7033a00bc3c1882680db2e2c03684fb1a9e1a6c37a885316a620743f792d31be101b6aaa8a850dc601b442e4827849a226a036c6af05a213ec54c806d059a31ba23cc04308f231dc861938309f62c843598817104e31dc5388b5916c632845af40f3874603ca5f5cb21156e2c3c5b186b3059a1bd414d447985ea18ea1fec04308f20ff4458873f15e231dc27d8d4f17672d4c5909369167a289c5388b5916622adc5a486c70af640e2578c64308fa2bc43434b158c863a3c578c68128fa25bc07f8c6d15e11cfe27a86430dce1a8471b86051c7648b422a95090ab600cc067827a87fb11e4ad488b108f213d41fe863a88f3010c23c873f17fe13ec6a78b53045e479a55dd1d1167a2d4c5388b5916622adc5b184950d622aea563d1d116a6289c58786b1045e0a6c55fc2cd16c52aee1178c86916313fc021488b97161b9239fca8508f2555435786e310ba296453d4697950a1b8c372885d0de61a5c37a8c3110362b1c39f8aba8d6b2d8c30d84968d27381463b4497a3a22cf45908a2716622adc5a48b150d66125a327c6e310ba200452c86e50c361884349447985ea17c431d84f48087222c327834105fa08ac35a804308f21e0c6b988b118ee2d4c55f8f8b0a092afe63b8b97145f126ca5393b1080522c6321889d26c2141244ec783230d11e617e8bb30087150423c87830f8a12049a98abf008628ba3e2c4f3177d11e62a087d90a3656a444787c5177e4b7c23c94b88d6b0d0417e888b0c9e227435a88b1170b31dc24148b1aaaa08143c181630a0a38cc9b08c3507be0f6c1e892b323021c1400546b58f06058c2a086b511622e1235ad34b09e61ad4845489d86820bf4445889d1767315c2824ba187f63a0244ec34105fa222c32787d90a82547c785889d170b31dc4d5918329720f84652489d86820bf4445864f0fb2547c2a0823304620b44965889d035a2e1432d84872972403c4624b859d0a53ca445c08d0036022c05c80c3224208048a18341194a25344454b798bbe30aa5b5c29314212c365b586210c2a4a645bc4ae386ea0682520c5e3149923ee5e68ae317d63034520901d1709065e16681968d272e0c5bd908316e5193e1a082fd0d26193c28244738c860ff43c18d7311f611f4343919f202610cc02d918087fb190c118858729e611cc1fe8ba08c9f2f145868c1709ea486c5d9864f081113d663b84f498af08c411983a70031305e5e2864311f62ece8fa847d233e1a1a47dc6e715d21a8447d4b0d978a2ecc5868c7720592f16a4e8d72976708ac84b955518aa17445ff91e6961b4b2c1a08b0d0f06453c026835525660e0a586c23104663a04586801925c2305a349c34105fa1a4c38ec033006235cc2c48ef08d270d0417e869309e62db438e853318ee27649a58bb28e3b31dc1a082fd1aaa56a4242934b244a40ec8dc871d21ae43cc08f8ca5129a26025b6cc7716424e0c3598bc48e3b1a2481d896f1dfd1a4e1a082fd09e62db42c38595046a016c029869320122ba2349c71d09d21a4a5b6c4f306820bf47af8b6d046a1e0c02d805309561ab42748c5696db0d0417e84f31ebe2db2239cae908e638dc65c90da96db3a041ba83a316da305a7afc219046238dc35a871c97bb2ea41c58b848a7b0bf4356822b1ffd079661d853d03ca378a446ce1922e222343298886978b430c43787f323a928de24d8f8b23624dd483e4a038c3e280a0dfcee713462cdc50f8aaf037e2c624adc95b0c224bba45fcbb7177215fc5db8bbb1772183c3128ff68b931b5c2e44785991a21e45ee45338a6639fa128c2e304a23072299c78508124d4c069864f0a65094612888be927b47444298a3710dd24b649e84c912592e9e67885ac974b353c5ff91d895a3353c5ff88530fde3d7a51bc7ef100e2b445d28a331dae28da5d2cba518ca3b5c5e24ba5974a2e9ca758ba895a32b4476b8ad6a3cf47448eccb5316c647648638ed916b10b5e6a78bff23a22fec5a982d727e6214a8eccb530bb62d628ead1351ebd293e2048785149d0ec63548f89076216b2679d0ab19e638aa8e4c7b118761514328835f03be4d4a8c1cd5923051c766a791d116a629c45ac8ab71642503489a8f5f0d8e15ec38e519b87422ffc2798b530d62466c4aa8482a337474440b8811166247ac5a495171679460e23086650a65451600f80a0a26b289c4d581291641446e3598b18a1bf4abc20193b901a2370c28e40698d6201a27c1c6b123cd12ce34b84b2972f430c5cb8b0f1ac62c82715c6431c561d0a34dcaf315ae2b0c5758afb0d362b426f8cbd7176e0c4c5c94c91a3362e6a643c2dd19212dbe8618b8d148e26fc19545fb97122e3460f8aeb148e2fc44df81a307d617ea4dfcdf1183d25a61038c8692932d8c5a98b59161e2cc434d8b20923b182c302865b21b5233e4558bdb0a9d22be36b8331195e1c32291c969115e233c48e8523129119667c186070196196494144b38de61bd434c8c31157612cc56348c1971647445b18d4f16a623045b78b0f10de4da41c5930e870746041c1860a918326e44f888c1137d422e5d989aa9b7f12842a692c3255e370c0f287ab0a5122fe8909575115e) (q (ReplayFast.packedGroup 6 0xc2165c48f1ac901b60368a9b14b6281453c8a8f0bbe068c9d3959e80db01b458782ef05962d62177caf30bbe3592165c2dd0d6615fc41e8803167a36d4513425198ee52dc03690c316424c9c35985d116b215fc1288a8914b628145508a79190a2a3a128c25105ba0b2c2f18b62859708f42bf83810c4a2d8a128caf315f6209465040f3950a2d048808b3716522174400917d22d22aba036c06d15121b1454d406d8d8e1b245eb4031861200c4355806d059631dc07983f729620ebc32c40f380621a94184806d059603cc5c28c7708e625a4178825081e70b2c63b806d061200c407991c305e230741f340f3859603cc01882cb18ee0b4403686ab0d4a53ec177850f0d4a43a412842ef89ee0d02165c0310d4a23d435594fb05d60bbc413406d861200c4352830f00da31dc16584b31a32154c32ccd4f0d25154e63b82e50d56529c96f81370aa512ce165830f0e7d0b2e0368c770612120a036c30900621aac17288f50966529c048806d05960b8c56c83971c6501b60368340896700c447a83092aaa065c563430f806236f427a80311b7a0c2447a830f15750ff6ab98054861f0c3c184803111ea0b441718dbd0d4a39c435594fb0d5212cc1fe850f85e6389a259c309006223d46de888a87fb12fc32c8bc500b655b2187c309006223d45c595551b7a0d0427b869715750c2601882ef00621aa42d440f389fe2db2018c6b50062048c18484b301e60ff418783e79a9e2d4c55b8b210dea1a7a187cc77044e31dc187952b07ce190c542864f14fa1e9463d8c6118e62b942dc850f1595193e540910110ba1fb476b854f8c3e18845b843fd81e612cc35a8031024655541fe854f15a21bd462d822f15d5153e07984b30d6a00c40918a0b0a9d03ce2598309105a00c4079869b2b5231dc9c881230aa604d409890c3125a1eec2d4864b84623dc2079c1230c96193c079938316b22d8c021cb5f0bc6010a327c1230c9638b45988ab716421acc72e8ed68c9731dc079854f950a0e348a886e50dea143c55344b3861220b435a8031026e08142a784b316a60bec11791eb1e4d154ea8e95731b1626aa259c0310d6a20b418484b3236204e40998c770c86332456c83551c6e154c13c864a8a9f46c409c81330f765392259c2d1096655542a790ed16c5153e09b82d10a9e04e40998c7707f62e2c2c9822b1599164e71395332a364602259d1b1026604dc2598c772706164c1fb8d551b91164e091957306b112ce8d88ad904620e9c0804309905a0c24259859308e61cfa2c9c3092b52164a2e8cc7716bd164e416873f061112ce184882d0d6a00c409b873f05f611f48fa91891f321a1ca8d8d2a861320b435a803102460c242c995551a9e12cc5058bff127912ce6a78b8b0966275449e4593861220b401885d10262193c2c98c772706125a2c9d5a50b2635543ff464f861220b43278e2d092d193e01885d1026204d4184882d18ee2a142c395a511a6398c118891d22620f9432745d1861220b42824309905a00c409b87db061217448cd4309aaaa0c243fc47db80621f6c17d8dc88fb700c41d387db09e920b6018882d116213cc27f85412ac62efc763813a916313fc27982d1105a00c42a095630d6a04ec43c8057049a389a416c4ff1059222e5c595550d2d20b601882fb0d6a00c42798879191a0934413882d0a6620ce3219342905b1ad4279803110f209344138c8d15d213d2413c2d11c4d1ffe1d181008fb70bec08046b585ee00c22d0cf351d3a05bc683447395e211ca11dc22f047616821a9ca3b01362df2194ce751b3908ee969892680870b343128679108a211c41888290652328452d4031808608ec17e88b1006213ec6a783fd06a631dc349d0c30ffd11ce6a78c7717650d4e3c1864308e6332444e8553009a059c0cf8ff306a643cc34343fd845655541658a0b18f22e92165d55512922e2c5428c790dc9065e5428a59111500c60cb95a9047622c40cb869b008613d417e869b046608c401882cb07fa1a244ed8cd50f524a3454c403181224cfc0188f7087fb25bca498cc51562067c66a80f71ab9065e458823b05fa08ac02183fd1c2a1a4c35a8ba116c62d6455b819716bd0ff611d88b105fa08ac02184fb07fa2fac51343fd98ee2a1474083e507fa17b48698c9b18510ff6542838d07fa1b9423cc6f515690ff637186e510ba1bd43ed89ef140d0e3630d85aa8477010c1fe847904760e341138c77218613ec6a787ff96422d4c34fca7116b22cc455b82dd0d8e15ec9ad92d2871b08ec02184fb071a181663b8b53045e2e5a1c6c04307fa13fc23c823b061e0e341f382f51992149420f864307d218145138643150a440442e869f2206437234fca3d20fe2822302c19d1c250fa678692c70d0d0f9e1269533044638da1c6c643105a3fcc879922d06a61a1a187c643032218143508cf2847711e4ad4823a859702dc290851f0aa654f211dc479104e289c1fe8479104e1ffc34d822da1864e445908a7116b22cc455b8b0f16be1acc13882dd0d8e08f42bf848f013620cc34f8d6b07d20f9c3ce87290f5a0e3414c829704760c3c1a5822d0596354a558c35312852a6611982311d923dc23ffce33293a494c17a863b267e289c24d94a7005e0a041268a7116b22adc58787ff16bd209e63b869b8c86161ca79874121b64f0c13d44798086) (ReplayFast.packedGroup 6 0x268c1c5899a8b9b00c436b8573218a0ea428282e10d5a330c0028d730b2e2ba42aa45738752141401882e10dae1ab466180050ae616342c08649196a1a022c0c5810b5701e45b185e916a516065c489411a9e2aac5a98b5f218e55ea2b9c0311baa0ea428282e10dae1ab466184af000a15544828cb50dce4f54875854507c6459ca5e86808aab55545558b6319f62d4a257c00500621b5c17084af223210c42a5805b241d12be1d483d107be001401882e1095e4dd42e986490aaa0e9416882351135155601886d705c20de447f8404895f001401886d7095e0e9493283a9095e14141ed83df0062152417086d7080a1a049108e7f0c861dbca5c93dc895f0ea41ef80310dae0b841bc8505000a1ab466188ff2ada007c2cb8ae908090ea625f80310dae12bc88c800505c20ea47818e1b046a152a2a9c0bd272d152e0188dd5062e4a02257c4af097d151636b833709cb46fc38644af80621b5c25790c5000a0ea411a44af89e612fc43683df07420f4425785d31136192416844af806212fc92986d705c20de410280050d5a12bc875889b05a225bca3e8a2f1b9e156c7098747143912be44d902705a110c670d943e884350fc1e5d4630e15001601882e10dae1ab42c58f171e0600147068504827b148c48a9310800b00c417086d70d5a161c78b8005110e56a42b9400580620b8436b86ad0b123c5c00285a5097e04f465a93431aa24f5a09ec031000a0b8436b86ad027a0d6c1198549036216242c38f1700660b442579189201e22a48a183e1080e02e40608d550cca10c4272807916c62d7c1e58671059a395421081b71b4d13964a084dd257e2d7a26ecb95262112be00282f5229d04f636b8bc2800b00c42a481b105c21b5c35685890b0e3c5c2bc80330b5e0e1c1ef85cd09ba14cc92984f3196a4d0c91283ab0c46524c3b787bb0aee0484292813d000a01e45af9327272246ec25787f10fd620d43fb85f52826132c7098e40800b25040028b5f264e384c49d4005a62200147098a2c89bb16bc1ef840488e7031c33244318e163ddc8c94033806600c436b90aa806700c42398033093614142a491710a8218046624033806211cc26e90990dae39c47bb801f005e00cc13c84ab096e36042798b1509ca10c48b080a1238e36ba218c08f086210cc3468ded06ba4a02272d555014e2aac6d944dd811e00c436b847904321f6473844798d4e16a2239c6d72a82552c32d9280884310842f1809b1735108604d8b92880b0b4444d43eba7a62d7a1e5ca4114a50f1e098813500690d7ea95835e876717a464843b1a02236b21afcd510c11081e10390b686a721bc98788be869743146354345975230146068bcd17ba237a1a1cbaf0bd22eea194cb79183d08ee194823a861320c440b86b30d162ee478c85f6858b014c16c42bd8da649cc9d5870b0b9e07b41e34043a67253f2018c03109de010a14bcc77144d010e0188db900860a5c1848d4c852f010c01886d5052e31dc15e91c9156e31dc1a08f7719e60b1451342bd852e31dc1a080310daa3ddc1a182bd156d0d0e14b8031008635dc2028c7706821b543d88c3b0a8a378ca8d80bd068631dc7bb8cf3014a17441388ff91e1237747fd850b06a50d0e5618af314b62b7c57b823d07d63f1a14bc04300621b5471587d70c860a5c15b847d0d0d0c268c58c7712190b1610291eb1dd63d1c62981a306860d148bb8bf6857b289c10291eb1dd6068c59e42978daa1b9a0f2ccbf03422fec14b85e9148e30145f88baf1c4a27a2095cbf513e22edc5268e251811049e36a84a10a9a568438682c50cca155422b957c8087049c0218031057a2d8a093c04300620c24093812b2186256c5af83b316a5049e02193170612049c513890d2186010c0188b0f03ca2d24232834b1642131c38f86b3005e08c4210875a8697010c1a5803083cb0c2409380310daa07947bb90ab05a20c3a1a5c5850e420b8c26341278086161401886d50ca64114a798d5f024e1762184c04300620af663b812b8b1a194c822941a824f049c09582bd09ca0d7a095c3cb0ca618342c686d51fde13749918fe304660ec2093c3cb0ca6542a021c12718ee2d8c0938c772706010c5ac412786962d8c1a580310c360c242058c4123a22adc5ac8a71144e241c4858b3d05ba1b1c2398b210d6612446328853213a04ac09387ef0b024a62184c34b0612186c1688ab716b22d245388b0f0dea178c11e82cd08ca39cc3588c5d1efa2d4a1a5c0310d5e154c23c8c4115ba0d2c32c8852869700c423c8c410aa611cc5ab9207163e29bc59d8a25156a38040d182dd10ba1e9c400834b0a9609ac1f28d2e88f3154c35785ab0cb211e4429465990be38045ab45ab8aa616aa2bfc62114ed154e18480310afe31042a986f5154a19f4556457f94b2154e30d85ed262111ce2738030861313ac01842ef96422d4c587900716610a5e57d85e915d500c60188473061200c42a982ef16c64e0c8618b21059a1acc5138a71156e2cc45af86f905ba09c4247879d0f5a0d2c14b81bb1dc9154e8298c768a1f296498844b38d4e1f642d6430f859a289c55b8b5f061e2cf2184c309006211ce3d195751a990ece2be85e9070308bc6c4430989e60c2427d8380875f46c42c283b312d90e061688341040a2d8c16691eb1e950c3e13881a31e0d0c2663b82efa0a6)))) (q (q (ReplayFast.packedGroup 6 0xaee15d8269806200b432680050dae0b84099813904d20bdc1cd8cc1115e0d7442884f3075249d451b8546875300c417086d705ee12e41044269800a04e40998031005a1b5c1708269119e0fdc93a87a321b20d741d48245219213cc2ad43f7800a00c436b802d0c9a0ea412584b922310ea601882e10dae001409982f728d509a609c813315921b9a016c00505f600b428283a904d20fdc002802d006215246e184770a92091c43c8c8d0dae45c470c951f1d2a170c2e58ea108e23a7a23bc005006215246e1826905c21b5c01683f708ee11e49bf83a921ca0af223bcc8d0b1a32ac98442bb8a0a00c415d8004857b353c16882bd03421e42134c02d0a0a00c417083f704d24264ac18005005a11da23cc5850d2a16b2134c03107ee001401688790dae0b8413495830a0a11de646888721763c5c23f426984f6439c13443f78062001401688791e060ea60188005005a141415dc6d705c2152433b82ba84d309a419b430f8b0e1a5408042bd861e2d8a134c0cf0ced0576ad28d55020100b601882d1000a04e409986d705c212e4279802d26ea3c5c78f815d046a432405c80c32362450c2ad87091c36226a016c03105c21b5c00284b90d5a12f4168813902660ea4aaa9265057a46941fb8269005600b42cb43f780621b5c81b82d123120152134c031000a12e41d482e1026604e416895550dae499415e84bd0d5a469436b826902c21d341ad8ded1bfa0f8c05080c127a90af6ab986d7057a40dc02a42bd97161b5c356835515920af21d4c03105c21b5c00284b90d5a04e409987bb004646c41dc8915057b143c48642698dae033c1ae8f8c845300a401684aa81bb068450640c98f3a2daa019cd7321dd001600286a701920374282849b057a00c41d493170b56001435380c901ba141424d82bd07524c5c019958126fe2504168849f03660814114822b18aa0fdc61186f9059a1e2c7888e5704d23d6215ec64905790ea600280dd0a0a126c01980c92b060ea427280308753001406e85050d4e539206ec0c9127e00c47f68549045208ac00286a700660ea46b9878308ee13cc255847b04ee45c471c8e190a8252e43118649198a43cc80783e508f20c5c06e8079226a228223cc5490dae0b846b482ab0b45037623c8b5301ba288a23ccbd526fe4c4223bc22907521e0c6b980c9000a00cc01884f30956560c44343a981924c5c11480c90d9e00cc1608031110e13cc9a585d91282137484542c18ca653ca064c0050582141424f84b70936127411486a700620b84a7283a9019232f4aaa83f7090503260d982050dae4d2c2038b89090e1934839946b0a8a0d744ab8479004601e423b89d90bf62c3c06485bd126a289c5ac85b307b222ea23cc5551b650ea60188033000a1a9c11482c10a0a127c36b82e10c0e196c25742c1858208a401886d705c21e0c23c8e3910920ea223cc229058200143c18d7309e612aa1bccb951282008c29142c1800a08a401886d70d4e1524309823105ea1a9c1708d690582092a114c0050d4e00cc01886d705c2375423c83792b0208a4282849b096e250415e865f0c924dfc272853329663fd422f83d51bda50ec1ae831b0e1a14942d5820518aa32b48ee89a089cb139403c85fb0bd22d8a272d02d07ef4dfc287422980660014353803106f2560423c8dd50dae0b842a48fed127e184c27986cf08fe139471c8e190a820fdc254831701aa33142d18229013e3e9a272c6a72b021b3c23f88a908f624fc7f685490c0614242d5894126fe32b498889aa88ff221c2c04379800a00c423c86a700661b5c17083790a0a127424d84b7093e1394a598cbd2aaa0b442998573263a1734237847f238e007c2f9835d21e117ce940943f0a89173621583e31fea3db22b9c505197a0d7c30583e31af60152299d1891b95139600283790a0a127c25b849b093a00c423c86a700661b5c170838317122504243864d27624f542b983e308be13940118079125617ec38686b1195223ea272c031000a11e41bc8505093600cc353849f093a0e0c243864d096e15cc36b82e127624f545c482050a66155427289d88ae70f843aa868889cb1b5c1f18cad12561392064cab71662289c5ac8b0f16be032459e455592822e2498845339282148e9888522890f5554555848286f3001401886a700661b5c1708549090e13cc23d857311520de42aa8e371b5214cc3b794b88aab00c436b80050d4e15243098dd505c215543a683170809155601880330dae0b8413b8cf1005e0eec202448780621b5c00286a708f20b84243864d120a1f149ea84f3196a489416780f707c6485467844878062152400284791baa13cc2aa888722e238e470c865b062e121ca5c916708090e0e3038fe50705089e1138af08b8b00c436b9119287e152a2a3c5530ab60b3c0638950895f41cc1d4c2f528d5001601882e10dae1ab41d485050a9212bc2e68cc3000a4464218854b0e121c2c77a8547101e0c9418b94630b8a0f8a2e6c4af00620ea4282854905c21b5c35685730b1a3fb478f893f0b4711ec21584e9149e1424a5c457388f610ac454952b07c5001625783a90a0a001401882e10dae1ab40198cc30ae643142e6858d1e3e24fc20185051fda08ac2a4934b0f0608d40b0801b009a121c2c092750c9215c434282c70b46176603c908a8b4732b42d185f31046) (ReplayFast.packedGroup 6 0x4264ac1937f04460014907801b00b6014c19c85c90f0606bc01680331a9e091c115809f091a01a4093807921860d0c5b783b32279049e01882e10dae001419c85c9044600b40ff802b027a483c3c181af2132560c1238033111a027c353937f00b6014c09a8d4f1dea08ac09386230b9e1c2494083d50a4a144c428842d033e2a0c0f88155246a0d120ffc223027a4264018802b048a1b5c002802d00660b4444682e11e2e1614119878f05821234011917f11321ea40ff812305ad07fe44c917f0046022c1198f3d0fba0e1c1d183db227a244c49284651c0505562cf881110ba15ac37186910d1e1aec6c48bc6824f4dfc09390c30612308c42293c4824f4dfc2cf885d0dc61a4434786bb1b122ca204fc6ad24ca1474a58950d0aa2027c06a4033826e30d41d78e32805b088c17d8223005a3bd40158031000a0b841038e1b09f600cc016802b00620b8400282231dea081c70d86d70672194c27d82290cba091c2e4812702aa3b540cf8fb1239e07fc3018b951bfe125a103c3390dae4a043848851033e15c4103402d8062001419c86d720ea088c01582e1005a049c6b984ab057a006c93242bd80620b84015800506721b5c83a802d0446049c6b984ab05a235bc46241278b0a049c2d34223805600c400283350e2e04c416882bd0446091484c831710190b5e4968d0d0dca1aec49142238062001419c833505c2088a15ec031000a0ce436b830f05c21724015833505ae091409b835302621c5c4698d3326fe42646e182bc86a7031c114855b08621c2218bc08b00460152187c4ff00090b5e01882e1000a0ce40158335044705f49aa40699bda10ca015c02b09de0012015c031027a00ac42482171e0100ae0188005027a0b0c19c82e10b920cd46e181370246088c86886d7032605f476a820906b6518c246802b05ae4f843db8ded27aa0f8c1c3937f1a9e55545d190c300d226fc1a942d785a255541fe42c3866a04dc36b82c310a21c2ca1f88d922310b0e19c82e11daa082446c9462844704f401882e1000a0ce42e486d704462124118907304663b54a1f80c501a605543888d550f763bbc25386ac844700c4002813d066a1c5c09885a9043b088c3dd80c5049504f600282d1027907963dd8e0a827b00c436b82e106720ccc0c3812b86722312093c5a519e100b627d8005824e0e6c00280310b8200b410e813d000a049c09590992b06079209ec21d005a04f210ec0310256049c00282e11e2e128484c82c11a6635c498b855e8257049c002812b0c924fd2095c005006217040028127025614bc016813d03cb0f240f289411a9e4dfc42a881f0a1e2d4cabd8b5e827b049c018813d000906c68b0889a827b1b5c6dc8f770f62194c84d937f057904ae09386390009049e00280310dae049c095813d0456085c8398849287e0314067864d187614a42a681b1043a555416b421d85c243e463a815b23c2349a09ec0310256049c00286d7027a193412588792232375418b84cd21fd04f609e812b024e43441689555043a21e412580bf229a015210ec031024e001436b85c51baa0c5c266870c827b00c4093813d0c9a06fe9e1824a827b00c40958127000a1b5c09e8879084104f686880310dae17142a58dd50d4e128425184a505860c5c97e83831f1904ae093800500621b5c170926f0932088c21883ca824f04ac17d812b005a21e464681bf0062049c00286d705c2087482d85970036012c02c945b027a24aca89421d805a04ac01880050dae0b8417b833302b604ec02c85ae837f00c4002812702561b5c1708d03231623bc32184150f62087418781be86b3187c1c041bfa10e29640df823b8c3e4c4210ec2e124de165483e412782560bec018812b0dae0874093802d20b6012c2024127843a0014093812b043a001427585f1024655cc5ca8dff06b10876018812b000a0b8410e84e709d608ec9368cab1b7d08eeaaa82d71d26143c238421d800a00c436b84e7061d04f636b89d109be0cda095c031043a193411d90db045600147b9802d0dae0b8409e87831ae606bc1ae83790696128409583a907d62d4a1d4c94122210de600280310f0223bc5f48e370af2421c7dd81be86bb00c436b82e10f62190c1a584d105ea0cca09ec23b000a08746dc8031000a11dc01188d12b4a107409e423b800a00c46dc821d1aee193411d847d06ba180c8d0868886bb11f4813423b805a0d740028db9043a1e0411d412b80f22d4c55b85df025508ee5c4837916a62d7c55b8b0f04762cf21bccb891bfd0d7600280311b72087417093c30b520ea42d783db1eb6524c344421d86f208ac0168031000a0b84239955506ba13ac16b926d1882087456742d79d26283c16b435d86f211cc3c1822b005a00c400282e108f249b42a685452b420d743d581af2b5511e65c59555141e13ac16b447386f200c4239800488ef0b8487c83a918e911ce36b82e105ea0cbc199835b09aa056c26d870921f2161c239437986f210141fbc3df0a650de61bc8b8b2aaa00146dc802d07ee143c16b8471845e2d4a1fbc4eb00090de600280311b720b841bc92fd075222e456d4379806200146dc82e10b520ea42c3858b000a36e41bc8f5b0b5d0ea636b8d2702b606c41ae8336857725f434142698b4a12fa016c4e7000b00c4016864d000a09a443c82bb04960e6e32489011a99)) (q (ReplayFast.packedGroup 6 0x3092035cb8f0dca1af453940338c760682017c61b0afd002e017806b00160014093400b80d600cc017800b05b600144a38e4b28162bf403684f723e61be48b58ab70f5a14949b98bfd069101b64a3836106820552035cf05001500ce017800516cd00be005802f006601b435586a50d52027c00280c90dde31dc0028a8b0d5e1aa403589190c4639b4a99860681932a2c06485eb29862bb2079c641268503261b08a8b00d60324372406d8d561a94354809f00da0014065c6ef288901b6002806d0d3a0d8454586e505d631c204fcc77000a2a2c6258b8f013e3e140658b8a813f3a9c63b86e31096217431187a7013e181a019c4fb0065032ea4d95331a8900ce00582e318ee00140178033026a42bc00582e30d5231dc002802f006604d4609834106c20b940b1824d00da54ac6388eb71f82410c065834106c201b46388a7c81972a2c5c791af211e21ec2dc88e68067002c1788341072e032a017c00b05ca0b8c63b8f5b0201002e00280330016049c002800b1a6616a42bc858727220d1a005c033001600bc0028c7700f604ac85780f282570014019800b00f60074053836100da284ca22861f152d03ce5c580f280f718ec63b4033801604cc095400b800a002c019807b1a66049a03dc03300f6002c63b8005024634cc09e86ef00d22e2c692413d971e2a2c357910110ba1fb440b86f50d3212c4569413586822e2c1b08a8b00d647b2019c07b2ae6002c002813702c600cc0cb819f026a06541b08341128e37ac75b9537013626043918a04826b295c5cf8aa3026a04f20cfc19f001601a463b419f801601ec019849b026e0d041688c7717c6389a0cbc63b18720e7c455419594b628444ca8aeb15ae2b0c0a2822f027b026c6c64033801601ec019813c83231904a4d955f2a6642942e9413d826e00141b08341027a251c0aacb53045e3e5a09ecc7700d22e2c54594c7273100ce03d8e63006501ee0058005025634cc03d8126826b08bc613412795fa0bba03dc07b01e72a2c1b0806b27321bbc064c6f518b208bc576406b89ae3874623806b1ada0e2c37786f5158901ee63b8b8b00d319042c686830e824d145e4402da9e6357c13d80d32505002e01680050dbe002c034807b07ce001454583612ae6048c0368a130c9e3a9c372407b800a1b7c005802d0c764f0c0f2802100b212cc86f4069827225b41aa88ce805b0bf4093802d0c0a0bf4093802d07ce001417e8127005a01a40c882fd024e00141b0802d00da284c53e802d1d4e001417e8127005a2a2c1a0806d00f62e3c371885d0f4e0bf44258623033a01748c0809f84d6480a036c4d71896311c3e6806d25e60e2c588407b86c20e1c929806d142629f45c78a8129b2153a036c4d7189629ac70e8cdb188d01a68f48b8b2aaa353c1b08a8b0dc621740348c83102d01a626b822f105500b617e81270c7631dc1168296801701ec0058069005a048c00286df01e601b404f81350a0901ee01684f5000a04e436f80c8801701a40168123000a1b7c019800b00db15641b08c772722251c3e48c81127901a603d802d000a531c36f84f301e601a409a809f18ee47f40368b20813f0d5404f4069800a1b7c09d8c8d0096016485d87850d5a01a41af8be481e700b4ab9812305a209440798135032a164a079cb8b2aaa00140d994c702c629d446040c986aa1daa03dc02d000a1b7c019800b1a3e0942019c1390f7612ec2d6402d8366001436f82fd068200b40198155027a03cc093860501920d5403d805d03233c34963868882ab001436f812b001613d2019c02d05fa0d040d980050dbe00cc09e80f3024e181404f835500f60d542ff83e900b903ce1b0838724a603cc72589471be903cea6380f30c3e17ac2ce413daaaa065c8f44033800a1b7c019812b85fa049e27d834080db4c9c03685d081931ab4a3a860a813f1ab425588d917b6304a034c0690b2a17fca44935c80d3426ca48935c8067002c9e18280805b3e4417e402b88ea183c4de400b8b0e2e9a002c00509de00ac1cd8031000a00ac016803300161e0c36b82e1067219348398333065e17240d78c351ae634649ea817d030e09fc04f834b091a01a4064802312560f8a064cd4f045603248618e4510aa207c5a993d31db230aa064c22b0db244ec573931080d335cc115838700b60f6c1da92210d020b1c8cf8623085e0f940348079065239148d98837129a0322034c069129a291c5198d6114a1027e018800506720b8436b802b0c9a002c839833302fa00cc0168c350f06027c13f85c9035e436c11388ef199206449a58f2f024e392c018800506721b5c170894d148e284437a853c824f253450f8a17121e285204fc541111e221c13f935280d32f5436c91650dc9002e0188005005600cc36b82e1005a34649ea8335026e0ce42e4819302fa0ccc326824b041249dc24490d10d4e38dc0348ed5031e353c9108681259e188c383842f07ca002c03c83291c8a430c3ab91b280d324cc1f1402d800a00ac019802d09fe00c436b82e1067219346b987830b92151c3848643069613ec255402d80620b8400283390dae0cd4161802c806700c401580330c9a41cc01886d705c2001419c823320ea0ccc0c3864b292604aa019c02b0062001432681bf00620cd419c86d705c200b60be83328057001427781ff00620b8436b802b027a) (q (ReplayFast.packedGroup 6 0x20c1454163a096009e1f381631dea1b3425283d9004d12960268ef50d9a0f642ea86a724c90a2e03282a10329058e19d84fd02d2058c1458449094a0f7c253859b07ce30e477344a79d7e05ac730428b82d20f9c25283df07c21b342d89189025e1da41ec84f9017e129c2ea858d0b2209f414583fc894f05a443c82488517471414590052002476c6ef44a582d246246fb8fa5094a0a3c81544a582d207c43b48dd70676058a239c2390722176c60a43e789fa0f9a224ce3f02d63a621fed1c51f0d0f9e0f8816906760f841ef816307ce375c17c812f0ed23e9405f902b04a6093c7ed43e7835a05a41ec85e30bbe027c77393d70b5d06b651081f31685058e276813f82ca058c05e8388813f28940f98b46812f449c92f40559e9a096c79d4017802e001494d833f073634cc16884211352268c2f4822f1f25005e00284f9000a4a6c365839b094a0f640b483f7231234cc829937f21560bac27e83e709da129c04f80970d5a163c1fe950d080624dc0d680170a4a04fc239816905a2015435886b31dce112202ac16900aa17a477384af246a2dfa09fd37f0d9642ac0b481e907ce0b4457a84b300aa229c1178cf502d63c9412d8f20812f05a48c4905326fe1b2c85581e907ce12a4682801f228602f443081af0a4a04fc57a84b302d20f9c04b44b3948a2eb429c8bd0812f08bc04b8a24827f4dfc09f847395ce17a4541413f85a2015416688a70bd211cc0b5813f18a212bc91a8a2a894f414c25389410d9642ac0b483e705a205a425985e900a912ce7738b07095e1acc224c44918a112be8378b40894f05a47a488a4894b0b440b4800507ce07a46568ca304ca09846708cb102d6327a0f4c6cb12b207a496643e787ce0812251c0792275128632386db032111d623a855717a512760d086b70dc9126610c827b202618c4a3c44978a5a123c6d186ff10fe220c3f68815278e3b5a244c6b310a90eee20b90ad047107a60f4900a84a3217442d8801211a0942006d0d1001a0eea243c437081a442a241c22f1b8111fe3a9871b098a1114465910888f300f403b959501c23cfa23bd47709de3c2a23ac557235911ce44a8e4e88e3077c0f092cc88930b3458f4421859a26a21bfc37f17691076a9489c285a73d9415b82d287d70fac7d2902b04be35221f5c3eb1a5a098c7c743fd8b860ff220ac2cd165d0ff687d887726990fae130826519f90fa633f8fbc87cf1b2c87443cb9fb2351c12e906c878f02f403a43c5817e02f484843b59a46546c87d43b380c2019c69c430f8d460c3a1d7cfc5088a3f2a1d4c079109500d61d48057046200d463a43a985c20bf41188233006a2fe21cfc6e525e61bd455c4397a5d2169a098cdc51de637146d88e22806b1a9c2c486dd1ede04c401a42e98dba0ba21c1c8e30d590e064b7947d0ac50de62c380c886cf1b8c431872501750d7630d85e30c520d721afc61b06bb45049e243558dde1bcc5f94353842e0eea1a5c6150c362d721a4d555157e0b443308c2d207d0d1e3228680868b1ac475d43438db6235a198ced7220e4e02194c2e106520bf43c1946b109241cc1988333819e0582194c8790652518c830946a86530cc419783670ced0ba617494ae82ab0f140aa43178dea1bc44c8430f8d4e1aac6b440dda90e037417243098dde3622178c6ef1d190bbe4338da285cb126c8ce42e38276375216dc3e50c150b5e35b9334857b1954303429785c200a40618d572111083e07d8da0813f154432e9272806317ac15e86e10062083c14b809e8587418c2dc8fda849b13cc12642c18a4a3e8215ec6910d1e0d6214bc6f71a390a06311934e84a35574095925c849b0fec24d84e707421ecca9081e72171092e8db916d036e3942122c3fb1cfd090e32b9556845b2b64719406d9db2376c40c400b806601b40058b0684530f94135860a844f1bbc6084207a2de2aba005c03300da1b840028b550d6e1bbc00580790c421b92005c03300da1b84479800a80db01b403c861f040d088e1178298843b16347ea406d8dc20014104806d123e1b84005406d8bd64bcc2f5803300d9083e30f92f2841318742f58207845e44ea0ffc6ef10a507962ef8ce2837f0eb47c0419f8c3248da0cbc2b108910656074896082b7071c3c9415583b64ac209ec6e1000904d6166829a8263056c104412b8c4653ba093c62116f501ee357807b10ba1b8c34793a480f71fb403d410d848a0cda024c49b1c6601248ce4101a85a32bc19640dd83d64ac2006c243001903261fd88b513c219a42288e5880f7340440b40339a6601ec3708005006604042d440338b5e0e8c1cc838714961b8400280330c762be406e812701921adc8ca885d0fda04ac1ed933f021a4702093c033074618ec370800517b22be40938b0b25e503765ca80dc81931b8400280c882572c3437240c995f20322093cb990dc904062c5858906720cd438b8131078e087410740cba91a4682064cb99262101aead28c768017002c03d806a813f027c37a86e50d220e0204fca5d0d7a44fa035c00500d6027c35b86ef18ee1abc97988570bd6423426b87010c4647fc065409f98ee2e2c03685eb019101b635b86ef235e2e2c63b806d14be465442e87a722de555c135949b013d03262f29201013f18845c3406d8c422af2035cc7700da2ae437a806a80db1a742f585ed2402) (ReplayFast.packedGroup 6 0x3b4687806709b63f247e5843b01ae188c0078fc324a6102c2338ead0fc60a8c3e98fc1181e1d9477e400f807a121c20687e50fc63ab4a11825f0f821f4c14f839107623612000c0f11f6a136c7e4843b0a5e03bc79c80ed1a1e019c26d8fc90876035c3f287e122b60b2401d80011d5e003c0b48c991dfa0efc260948681633f2c28c83d31f8e02c46e882c981da03c47da82a5053e3f3c7d68d311a5502c67e584db1f9210ec05887390e7a45d43f485291f6a03ec07b8f391a1e35f429e81711c8d02c67e5851907a63f1c1be80b90162343c07b80f51f6a3ce4152829f1f9e3eb476f86010816435414790811ef2391cab18219083502c605880d705923ed407d8f390a46391c0b881bd0e9635f2291c4db1f9210ec06b853d0e661fa4291453d80e202f42a08d7c87a7136c7e4843b017a14f43f287e322ea1f4c39b83d31f6a03c407d80f71ba23ce46878411210235f4723854182d2326426c867687a7136c7e482a31f8215047e18d8707a6343a2a0d2ab0a0e142c8198efc8a7b136c7e480d708ce10446e880f10a5e3ed228cc4db1f923f2c21d85191ba203b407880ef1f6a14bc68780611e72136c7e4843b01ae1f840008eaf02d2326477e84d9290d000603087e50fc245d401d800100ed14a626d852f1f91146626d8fc91f9610ec06b80830a323a8c03181d70fa214a228cc0c1017e02e428c8f3901ea202429ccd0f0a67361c7da452f99163f32266cfb5017e0a1c2668d2a8a33020c26d8fc91f9610ec2978519007514be26d8fc901ae14a63f0852388ce105c1e88fc28a330184289c3d91a1d143e72384e51f8d13d60c38ea289cb06e461b8efc89c707340e581c91f963f0475184d519a1137e02c8ea889bb05a464c817109aa05e472344db81fe3ed407c904d1a1d133686d8fac89771e6c75144b78cee391a259c4d51d4512be8408e46894f3ce46878c9902e2489c72344a58d964d3480c870a88e746a4aab4461a136385a194c6d1067613b42818328824335642308da118c6048204fc09f13511126303840288470014616412b8a564c2c0958b68880f4c5cac244018a5a40f46d143fd8a06269a1f3c5172a110e5e0f9856c868f021c817431d8c660fba182c66f08d10a2630d93c484270954560412585ea00ca086c61f0bd24f1205bc6ab0d460432027c2cd16a1012e04881252632012c2038401018203441a3404b824a1a2498c820f0096024410992a70a320c14027925f0b0a016c7ea91992916100c22b8288809f0c14109804f12de4c641cb80b71b860c721cbc37528fa100a18ec5a5202642f498c804b28fa100c776948d048243cc17a8397194a01fc150404f816e42f4027431ba2f601da182c1250b521eac3404213860a16a404882130fb21472182d3190d4e161c9dc851c854334dc7e0825d20950a2e6ca83051ba1084e28b8f2f063a083c092804b01221a048dc87ab0b4e0ddc02d8fe305f6355416794ab09c603f2107c12501221a2434091b908ae1eac2d385a92506083c0b182130a86250c66c82fb05ea397c78a8f6310e234fa107c517041e15da109c1250d021eac02584570b4e1a242d482c506ee100c5e484eb012213f402d91b902c63cbc4a18fe305f60bd436f894d00f2289a0b1d0f30aed0496092933108464e12092c3db06e90196818806504ca09747db40659a5a096c688404f85ea0cb2025c04b0e861b2c002404ba632100c9dc84570e1d011e02385a70b12161c99883e2808f0dd4994402780ce022421f915e8007000c0b49189004e37dc023828f1f49011e02582f907be009c82f8169231237dc02080830006058c02581f11bae39a41f0831b037a41ac3d08fdb24ce01941508735007641b41ec896b20c621d478d402787be000c0738163009605a48c4826104b6011c0278ef51fa239246e981bd07b23f4c1f080270cea105c93391a31829013e7bd831b0891011e001825b04c20f7c07382c7009605a48c4812f01f2009c33a82f91b8e3e747bd841707b23e7c1fe8c1521a21f942d88212804f3e8c77a8fd6800705a48c483e107be0f6400190d71dea40a46f29023205640947db80e9087216dc1dd823903e651ec3e3400387b205a41ef804b07c2058c8c480031f4a3e8c6e38f8f1f3e3e743b48417089238fc840831b0e723dec8ad85b70471000e02583e102c6000c83590290ed239940b58ec30636095c7eb400387b205a41ef804b07c2058c8c480e9008e000c3b48de5204640942cd8dc10b6216dc7db90d11fe1000e0b4816300f20f7c1fb80270005011e0f8905f20c640ac6fb87a1008e0db43b480831cd2375c0de908106361f0c39a8fdb024a4192013c027051616bc027428b82c6012c253831b04ae3f42001c163009605a48c4800302d6365c12b831b1ba5058e025802727f9013e2cd84171719012e0b491891bd6036c1f083df208e410402084170096396c84087390e7a456c3e087e907b2412c821836d08e5012e1f09047231237ac1ef9041082e012c1ec91432096410c05f80f708720db480b8675182a1f948ad87c107824aa42d8955920e63e5a013c027009e05a48c4816301ee5212027c02702d246246f581631f2e450c027804b2082396c1f083d9208e412c821836d2a69058e01381692312435c0268ef5228603e40b1929b09da13f407e9047202e37ac7e090490cea))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0c7e340b580220004355851d078e000203ac41727f2499a008c001016a03bc79c80f500223f0c03a8d0f028e00f490b80111f86136c0778075028e343c23c87310ef6000405a8f3901ea035c06685530aca07f2066c0cd1ba203bc79c80eb1dfa06dc7238051000200447e18075028e065426d8d0f08f21cac3dc8fc90172141c9558fc706fa3e22075c0111f86136c0778075028e343c23c872b0f7200047e480bd023a0d8c9718112819b00447e184db01de01d40a38d0f08f21cac3dc8f3900023f2405e81b901d63bf47e3811d06c601f628392aa80eb03bc79c8001017a03b46e8807500223f0c26d8fc901da374420b80f71f6a000405a80ef1e7203d493387350e7a1d8c3f491591f9e01f41908c9506d23a8c0668efc80fb136c7e480ed1ba200447e192670e761dec00080b501de3ce407a86a90d4a035c05e807d143207dc30981011d46059e0a28a008023004418e4075837201d207ac1cb03923f041908ea281d706f4075403b92ba3bf2008c0ef1e72059c75181c900e2051c030800109b63f2406b83d11f8a10e401d80f11f6a086c8ba8c2f1f5a089407a8089010a3f1c77e811d002103d6000807101de3ce41e88fc5007603c47da806102ce3a8c0e484db1f9210e406b8147043645d46178fad016a1aac07a8fc1015e3f3c2078c9519f1086e038800101ae01dc6958039043503d603880ef1e720f447e2803b01e23ed426d8fc90872051c0308cd70e5603d20b3c001016a02f408c82e102cd051e07780b500021aa435280bd02d2184c64c40ef817a02fc06085091ba202e473e80ef1f69044e28383d281df000435286ab017e044a05ac4db1f9213040778fc3028e02d468795950e561c6c6c182c887a74aac7e3407580ea3bf20a3c147016b02d4164c4d31f8902d60778fc301da374402084db1f92105c2608d830f8e1f4c39b80b4828f13540b49233193103be26d8fc901de10e41e88fc482270a1caa58fac81eb343c6be81471ba103be260800109b63f2407784d309aa3f14751811301ea343c8e990cb059103d60898fc50002035c05f80f701ea3ed479c81c9119a0a7c7d683bb844a09ea089c3df02d20004687816d1c8e044c26f42c99a82325477e421b85e6391a077cfc10172030405f82c91e7239f47da82a301de374407a8d0f00c2020c260800101ae134c26a8fc51d460754466874902da1f3c6958e4729ee086c0898fdd1f8d0b26164831d87be343a164c4db05063f22077c4db1f9203b40778d0f1e720a0e26982c91f89056e21b8fc681d7139472340b581da374407a8f392102391c06b80bd013a0c740dc8507016302d477e40018002136c7e480d701623f14033843902b6374414180f701ea3ed479c83bb1f86105c02080eb1f823f3433a8c150fca1f8c8ad87d30e6e360c11c831d09824144283836881d703d479c80f71f6a020c26d8fc901ae0a8c0e580eb23c50eee1ef8282865f13046c142838002056c05c80c1017e02c47e2803b1e7239f4462403b9ba2343c01b84db1f9210e406b8c6103e200ec16482830e721de43ea87e5060a3f0c19784671912102c20883b19dfa55247e3432f89b63f2406b85650aa6141c18e84111f8e145c77e81b9038e07da18ec0d7017a420404e88930a1d0c166be872d0f7e1cac38d80370872105c6c1908108d2160c171c61b09910b2626084d5031a3a8a141cf3909ba343a0cac0ed070e136c1f140b1816237440adc0ed028f03c446240fb80f200c2058c0c100023f341e88fc309a6136c7e480d7082e02c47da80fb01ee3ce4687819502b23f3c0a3952b27aa3f1c38288f90cda429a0acc43d0609051e7e184db1f92105c0498fcd0002035c05e8c4f0b8e05647e3842d086e119c2b280fd0aa64a6c32987070a0e14540d0832f1dfa2dd4a9e8a7902b6051c75141959e721f943f191750e6e14f4257415988663cba058c2c707b22312000c4db1f923f2c00085671e72003e07a8d0f01f614ca000cfcb01623f140008dd1001e3ce407a80fb0999003e041806709b63f2421d80d7039a003c0ca915f0076343c07b8fb501d719d47e6400f801e136c7e4843b01d6343c07b8fb5053e3eb429487e50fc6456c3e981591f8e0dc420894f710720fb42628efd0a0e06d60da8ea282b302fc300828f05063de2075c1cd001e188c26d8fc90876035c0608c5f18c200ec3f2880b08ce102c2088419082e3f1c7e1837725063b7c28382a90a6e14d43608918807701c40f884db1f9202f405c915b22ea35f40b48c9902e2129c723810f0cee130436e84d11b06042c7e1836b00b212f46a182e2801f019c26d8fc90876035c7e7800f1f6a03ec07b8f391a1e00ec7e383710822119c75687e50fc603ac3e9831c80773f3c0078fb501ee343c07d8f3900ce136c7e480bd00760b2443e87e50fc245d4075820b1afa18dc0ac8169193205c426084b68593003c7da80fb1e72073407b8d0f09b63f2421d80d7018218ac31683bb1f8603ac3f2880b08ce14dc2058507250503ae05e915b22ea3c742ae8d7d09823a8c0b48171096d00ee79c8fcf0106136c7e481950cde3f32007c08300ce136c7e4843b01ae0a9407587e10fa2054475781d71f8212ec77e400181623f140338fcb09b63f2407880ef1f6a3ce40008fc70112003c7e782a50ce60652007cfc706e203bc79c80f11f6a) (ReplayFast.packedGroup 6 0x18c26084c502023f2a01ec03d2a85040602c844f07aa3f1421f80ed1f860f847e6836f0112000407a872b0e361ee4a9f85b120a233447e081011e72335c7da81810cfe17bc0a9848a8203063c91540f59a1e003c08a40ed87b60162068d11d1ba102be000914c813b03a400780371afa1cb439887370ef602747f08c8908160ec203ec1cd001e1f9c3bd915c80b33f2400780d109de063c0c9817d1e72343c75180591f8a0f447e195950e561ee40768fcb00fa02bc77e40ed801e565439987e90ace10ec00d910a80fb116420f81e71f8e01f42ad40af807a0004aa181b902010166068818f1e7205f475181c90326343c0308fc901d213bc62f8439031a13142618fcb01da01647e6802301ea3bf4042811d0e721d9c8af80af1f6a04446e880370372027420c954d1fc21c9a057c001015e0a8c7e78de71f810446068819302210476687800f023903d67e68d0f001e107c0f38fc701ea04768ba81159afa044e6e888c50223467c46440f5804600043f28027053a035422e8fcf02b20a9420584111f6a0b646e840ed81a2063c79c8fc90326343c074800f000231847e195950e5a1ccc39b87e9060a0402068cfc90002081407681131f863ce4074800f2b2a1ccc3f4801b01a23f2c2b3893081a30a0c07a80d080370004205801a81eb003c141841d002a0a0c28281c91f86000407a81010506003caca87330fd21cb439b80e918c20c140dc8fc51dfa11640f3929b0ac103d600795950e5a1efc39587630ea600f403080150246000462f8c6112e622244bb8c4d1ba20144051813b0222102c0818efd0296069c36480f521ed044e1e88fc507be343c02c8f39002a000409d8111020604540878efd12423a8c0c684c1098a14147e5929b0ab2141c0899147034e06e46e8837b084e1482089cd0f001e00043988d7d020345346e840f58f720dbc6c292ab07220e3c389857d092246dc16f921c81a305e47514043936226e42ee89b2802b00547e484ad000212f425c8fc309f6139c021840b01a203b68f28d0e81d7035cac889e881af17744fd40d1801e039401e95950e5a1ccc3df87e90b060e3c1c98fc506d60dbc7e38fcd012254ac0ac859b1f9e3de463e85c71a85010e25e8fc3002a3f24256800f01a23f141b680d701d6343c01e80432b2903ae27d800123c9035e25e8fc30002006a068c4f909f612f47e184ad001e00041ec8d0f1f9a039401e95950e5a1ccc3df87e90036003c4dc839302b206842ee85e71f9e26cc32089b680873a24396401b882e028c6e84015897a3f0c00d801507c212e427d84e709f2343c7e682631ef2010c06b837501a1035e7e3800f034226e42098e6f1ba103467e688e91b025552021c0d701a21eca00dc4bd002a003c000844b09160f8427d84e707aa13e468780471f9a3f141318f79008620ec998923f003603ac3219051027a2d62075c0570972037475184c51f960a3419686df24c9010e1f0800f097a00547e6804709f2139c27d83e501d6068402189df13ee00144ff89cd09f2117c29684012266188c9728b5881d70ffc00280d7801e15644e08fca81a3428ca4a40c3a3ee35f200ac40b095a12f409b82051f860f8468780151e71006e4e3832313990056070803d001e0f5403b8fc50e5a1efc2c1400f801e3ce40b4801524523f2200ac00f1e7205a40008201002a05a48c4800f1e72077475180151a1e05b48c68e46802b006c7e183d11ba2003c79c80ed03b63bf40f08fcb1f8a044c0758ea3098a04047e3801b1f86343c0b68e47097a01640ef8fc101ae030c00880d100c6037c04181691f9a03d47e08efd027621e4646811509c207d42f780151f59044e00d8fc302d2000415741018822324a07acfcf20a219bc0cb40ed801e03b479c40ef8572115c63140ed82d2000410040eb801e3ce40b4800122ad035e7e6800102d2006c7e182af285101d606f88dd0139006e00d8169001e0b5479c401b803614e2020c4170faa1f941479159050e3de47e78fad043234c415f827d1f8e17bc1eb401b9ba201d400d801d009a3de47e6859b1c4e0104066c3d91f89010620b8041001e3ce41db836d1b820e4482887bd1f521c6c7e58d83098a1304060c27f1d4501d60b48074802310f421d8fcf1f523f2a007c1690002003c68780111d4605ac8f28e4680eb00048a140119f9a05a4008800f1a1e01d41f08fc880eb03a4a4384c103c64a241ef896b1f8a3f0c7e583af1b06159c8ad87e5191621f42338fb50cde10347e782411f8d00460078d0f02d200040088074816b000403ac38907be3f0c77e8e47036e46fc7e583e107b23f241d780e90ace01d4058d1891ba100460078d0f000220fa007c1711c8e003c067807100020bec1678d2a801f05c4723816903e201c464c800f021e0584667810f00e20004273813b00ae31b4695400f82e2391c03882f31191000605e8001001e02c46e880ed016a02c46e880ed1a1e03c47da80111f96003c79c84db1f92035c06680c11f5903360e68567087636443bd81fc8183000405f83ba816b05a417084a6816300447e5800f1e72136c7e485670876035c06084670fce1dec0fd80cd1c8e003c79c80b5017a06e405840c189b63f2420b80c11f85033626d8fc900223f2c0078f390ace10ec06b803f037a01d47e180c127f20272060c0b509b63f24060840b0822)) (q (ReplayFast.packedGroup 6 0x191499d84028083343c8ad915f01c63ed416288c68027004422583d51f8a001c7e18091002a391c0078001050a3ebc6318fcb075e3bf475184c5020e004c8844011800e3f0c048800f00023f2405980b11a1e018407295950e561d8c06080af1f8a114c1be952b00823a8c00880d5050a36840e281df1f963bf48608fc108763abc15882a9069e3f3c30081ab0a0e1022008c001001e02447e480b3016202bc7e284532a56010475180071f86343caca9175019e3f2468780e500c2000407a8fc103aa23140088ee119a63eb207ace07118901060c181dd02ca010463140af801e001c7e180b11a1e565439987e90e561c6c8ba80e500c202cc0318dd1000208e407a8ea304fe060c05781dd02ca007477e8085021e074c0e88fcb1f821154142835b20cd043e21c80910002457c14e80d508ae3f3c31582a5182a3ed420582d881eb10e405980c1001e001c7e180b11a1e5654395875322ea0394030800122123f2c2b8841f050a3bf414e8085039e457a060c0151c8e040c08280c08167001c7e1800f01661cacaca8d0f0163066405840b38982001c7e1871b0ea6360c7e284d3026e3f2a058c0b100c7001c7e180151c8e018c26080b3033203d47e283e11f92002406f84171b0610e40dd915b1dfa1f94181843481eb0f64059c0630126001c7e1800f1a1e036405984d31f9604dc86581888167343c26080071f860054723800f1f8a0c6c395871b0ea63d4c05983af28de12ca031c015000e391c0318efd037600241f08d0f1f860114048800f008e102c08a4063800e3f0c00a8e47001e02bc751810502923f2c03183d51f8a0ebc0774063815e3a8c0a48fcb03ae0054723810500c6020c0038fc3001e00047e480df021e10ec7e284531b420f6414e912d01e9043e21c80efa2121314009c75d0f9e3d4a003c0151c8e003c0038dd100260f447e283db1f92002406f81bd03763ce477e83df1a1e0c6c39580af1d4611fc0a48fca815f045c13f40a58002029203ac5171c21017e22c837d081217bc852840b0122005472380011d72017c05781e703c207b43bb87750efa3bf479c8fc10e6e1fa40db810f0f1a3f247d6868d08ce10f47e7405f8b1a03542b182bd1c1e530201dc0151c8e07740f1803b1e7101668fb8076807f0f3c7e24009822223140888d0f00ea04ec02d80151c8e04b40838efd011a04147518009020601647e480df007e003c00080471afa102c20891751f8e0ddc7d383e704323f2c7d6843b00be3ce40778f0f1f9e3f040ec8346827701d41ef805901260004695941f13e904b60888d0f1f92037c00a8e47007e024c00791b5063504461ef80759f923f0c93387390e9e456c0078c4d1a1e0054723803f025a00547238105020e3a8c77e81872512521c1978fc480b30164066866d1f920054723803f087204447e1841700e904461ef80598cda3f2406f80151c8e00fc0078d0f189a3f0c6be80470e561ccc20584110ec61fa47e3809100260f447e2843908d615940888fcb083e551477e85071af2016479c4111801e21f423f8f391d4609fc08b8110826f0054723800f09821364ace8ea2800f0004003401386ee1304048800f0002020c1e883df07b63f1468783b31f923f340728d7d0872047439587e50e360efc1e1801320a204dc22b8ea309aa3f2c02f8f390276318a02fc0151c8e06f42b3805e8277050c14e81511f8104de00791d3219610e404880151c8e00040c68d412b2e442479c8efd1f823f2c14283e71bce0adc2058fcf23f63ed202cc0151c8e06ec083872b0ec601640d34115802a391c77e81bb1a1e00e40308107010a003c0008fc3189a3f2422583d50aea122c7e2836d1afa3f34395871b0ec61c4c789820d00b23f3c0d381a50f5619fc283826f26661d0413d8fac80b300040e981d11f963f0422a8f411c0e0162088c4171f86037c00a8e471dfa06ec083803f001e00040888fe71a1d04460bf82ae81cf01c47e280151c8e0384088872b0e621c6c3bd80e7037a044e9638dd081cf112c007800107b63f0c089848b1f9a24bc7e7867f09c6039a089c00f0aca15bc0fc81cd1f95044607080151c8e00e40078076821f0054723840b084a42046e840e79f6a039c0fb40ed8982131407594871d4503ae26284f4815f0054723800f03d607840f38ea31e723bf40db8962808328d44624037ab2a475c243401b88b254ac4b385171b02158a00ac001002a03b468780af1ba200dc06c80eb0aca003c1ea83d100ee3f247e68fc30e6645d400d87e90082056423681019f6a3f3c33683f281d73f14000801501da343c00784fd09fe00140808fc90aea0f6c2b784851e723f0c1d78fcd01c209b42d880eb20a20dd43304101802a00040768d0f0aca10e40728fcd023a1f942358c8b0cda19bc7da83f31f9d03b60c991e481470f74687409d8816109c0ad846680bf03640078d7d013a1cc47e5877b00bd01667d682871f69011e6be80d91879005600a80590002011c21280a2808f0164023807187c2343a02bcb2b0bbe2ca2023cfcd1ba2003c6be872b0e3601c446288c905a2015c00a80ed1f86016423e80470cfe3f3c4978fc5113a4ca2061c44b08fa19fc2244015802a0004061810f107e05f4080813a81873a8c0618fc68203015c46440c380b2003c1f083d51a1e3f1408080c30225040602c83d51f8a) (q (ReplayFast.packedGroup 6 0xe640048d54803700542768027003500a60028660804f3bd4012c63d00d6243200dc009009a302a00ac009009a450c05c87bb0b4e0024026914301720e646aa400987be0022009c841222d00262778008801f251c7ae40099dea0bd41748639009a13b48a190d701f20dd400294390d0a31dc6168abf2041001e02a8f66800300246878001000e3f1c00783d507a23f247e68fc301ca5654206836f003500261ec8001804a004c7e280091e72001c7e380151c8e003c0008fc9004e42cc687803901ca0162013c0011f9200947e280071f8e159401391611ba2037c2089598804f00047e480071f8e3f1421f80271a1d00060048f390aea002479c801303ba00040c18202804f002479c80071f8e0054723800f0072039401b80771f861ccc3f48467081610446a58dd0804b13040048f3900260054000827f030600a408d81190241004e7e280091e7200047518025002613146478fca8027001c7e38fc51d46004ca7b80151c8e04140038fc706e210fc00780010f8e1f2c3e990cb07de053c8848d412b2e0bfc7e58efd1f8202346f38ef7249d00967518fc5000e3f1c00a8e47001e343c01c8025004e53da012c03b1a1e004c7518fc5098213147e580091e7215c40f080151c8e00e40038fc71f8a0dc421f800f004a3f2407280770e561ccc38d87b90fd254fc44983ef007a11a2012cfc500123ce40038fc7001e1cbc01285070852224c6e887d522ea35f201dc0151c8e343c01c80131d4604140038fc71f8a0dc421f80091e72003c7e180ef00763f2c2608571007e3f24397850711261f548ad87c12a7e0e442ef8fcc807f002479c81e1000e3f1c21f800f2b2a0394395873304da1ee43f48d85255623e401ec6250a0e4f2c7e7402580123ce42b881e11f8a001c7e38001089e1cbca4a848b0a0e3f3444980230faa1e548ad90512a7d004e0038fc70816004c7e480251f86104c089403b808a3d4c013c7cb0f9e432c399806f28dd009600983db1f91004e20580071f8e002479c8411081a37446a58fc2801300f40128fc90ace001c7e3800f00263f140048fc3006e144a009c01300123f0a009c0071f8e0dc401e80251f92159c0748441001e103401b84671a1e1f94009915b0215002601280091ba200f47e4856701d200041ef811d0fca0102012c03d039a001c7e380151c8e003c01f8fc3008a00941f083d51a1e3f14070807722ea009a012c02500e1004e01e801501da13140758012804b02b400a8e47007e3f0c02280071f8e00f4220800f00ee1cac1ea8fc504da11fc751804300763f347da8023004a414201dc0071f8e078ca7f803a80870004151829f054a3f047d68fcf011e085201fc043008e3bf4046803f03c6028c0038fc7007a11040e680151c8e003c00080610072038403b872b0e621c6c3dc80a90ef60a740fc80d508a211347e78fc506e253dca9f85270c660fc201fc03d002a391c0078ea307c2343c01c80e100ee1cac23f803e808f00f40038fc7002a391c285895d0145010e00a8e47037a0342020c09d06f500f601e8fca8013005472381bd001100f60208fc5000e3f1c00a8e47008e010c01e84c109aa53dc0318ea28087005472380471f8601140038fc700823f141b8843f001e15942b784fd09fe3f24074840d08ce1f948ad87c11f9a08e41c885b10b32035cab08042808f001c7e380411f8a0dc421f8067002a391c007800107b60f7c7e48d0f1f9a03a401c807700460474395871b078241446f38fc10396334c7d68eb303ce07ac77e8ea3036e550a01ec0071f8e01047e2843f00ce022400a8e47001e00047e18047089e0f846878fcd01c209b48e5802320a21cac27187d1053a03540f381eb1dfa3a8c0db803c808f01047e180071f8e3f2420680e91f8a3f340238efd03ce017c60a87e50fc6456c3e982392556414428393ca80bf008c00086750cde3ed48428fce808f3f2407480151c8e003c02381b7020e011489b4047800e3f1c2068001182a325c0ac81008083001c7e3800f07a23f0c1b783d51f9203a420683d91a1e3f34aca801b82821ccc3f485e911f100468548558800f005472380111e72006c6e881bd00120f5400d8dd100223ce400a8e47037a00240038fc3008a003c073840b07c2011c687401b814a10947e480111e72006c7e58567087601047e280e90816119c1ec807d1a1d006e0208fc500223ce405284251f9203a400a8e4709a6006c1ec952b1dfa343c4ae850721aa017c2b28d810ab1006e26981e7003501060088f39014a10947e480151c8e001c7e1800f00ea3bf40428107038e06dc057804101560244000829d01aa07b47e082b105523f3c300914504f902be21c806701d201143a2407580ea010605284251f92001c7e1843900223ce4074840b002a391c0078fcb008207342b381f908ce06dc3f2807d1dfa456c68780ed1b0502ae05284251f9210e40088f3901d2102c00a8e47001e11541fa8fcb008207342b381f908ce06dc3f08efd08fe06d2031d0cd10b101060038fc3001e1de48ba95951a1e03343ba800f000e3f0c3bc91752b2a343c8ad8fcb00223ce400a8d8301da03ac23f8013816a3a8a008c0071f86003c00080631ba2004422584250aea0f542458fc507c2019c6878fcd0026033c14e80af1f9e4b94828892f088e23dc13680ab008102be212844b0122) (ReplayFast.packedGroup 6 0x33641f1802106760cfc0f4827508c20bdc1da84f909fa081402a80b9242a06bc70980cd0161008600280af067e4624276802124424d3c32891a080431b2c92992c7014e0f8c0108bb4818303040688f3704c23d0a068c25704a63d62060cf251e42096c79a4055800a02bc19f80b90b5e0f7c19d8d33076a16a42c58579004a081431d805501820b1ca49896f1f721e5431180f103d20f4417b823f10d603344c5861504e217dc41b879d0526034412b82551a5103467d982631a15033611f81ad195a033412b85b704ba33fa066cd8f02de342c4c68cf6818302e42d783db0d1102ee358911a81730bd405740b582620534180876d1b5610e40729452816313b41fe897912f6177c05840b39dce177c51040b192ea25e44b982cb12e102be94d8004815b1ac490540ab98d2214a054c6bb0dc6219440a885b211a37ec88f930d0a5a333431b8635280215a2052c5af0b4e1a8417a86ec806b424c01a4097812e34ca051c0df1fc102762c8907080ef41dc0df407580f24652021c04300e30cac114835680d70e6492f4063875a34540f7403f8c5217849c7402989f613e401489aa807715f47c1402b87422552014c4fb005200fc4c986f509ce272c038897f0056279c01880790dd24c4442e8db7055a20041d0895529d6275a015c4fb005200fc4c9897f00e21bd427389cb0d76225c1d3806b0dc61b9442e880129d6275c0198231045a00aa014c07109ce13ec014802300f206840358031138a261c5f3898f29363534135807708e627aa014c07509f6292ca72806309ce13e4002802905f200ea03ac4fb00ea268a031c07509f631dc03189a280ef263c66e89ea80eb01d427d8317047501d603a84f909f600144d6407580e21ba427384fb0df601d490d824d07ca267442e88012106267a03ac6e909f61bbc42e8345133101c627d84f3134100fe27d84f3134201c403180750d7600fc27c84fb000a27ac30b94c3132d01d601f84e709f213ec03a4071807e139c27c84fb00e201d600289ce80e3068401f84f909f61aec37188630e4a01c403a81a109f213ec00289bb13f227cc1d080ba80eb068435d86e310c61c943ac800513f218944f9407183421aec01f84f909f601c430c8005217e27e2038c1a10d761b8c42f803f0cda1abc27c84fb00e236dc00289f90de2214a038c03f09f213ec98b8005137500fe27d86b7007e01c4371885b211a01d403b809d15de4c344da931713d902761d384e709f626bc4e4931706ce271a03bc06300eb01c403a861725e501d635b80710dc6216c846885d10021bec01f84e709f626c44e2911f15de4c3431189e513c60c1c12683e5264101c637d803f0d6e139c27d81a10bc2179c03589b113c609342c689d32202094424a89c480d70e9c571403f8d6e139c27d8465007e01ac2f38c1b138901ae30c92f2807f119427384fb074e2b8c9a4803f0a5a0dd44e44063874e0dd2016d1850059016e0f28ec50bad009603b8071244a1214a5c80631a66161492f83d1004a1a8c35584a90baa0aac05c88a2804b009403a807100ee13f424294b900c6497c1cc84ff1a660bec91290d700b64d2c2c2809d296214847ea8477235646641a08ca505422624035828a813b4c6404e406380ee01c403185770a7e470204ec07500e2018c9dc93310aed009603a806300ee00942d38cc30b121a9c92f933f0a3614fc24291c0804b01d4019806303421b84038800505f60bd49a5809d004a3d8c7b484ff062234fc0b892f31305027603180751615020617a830e80fb520c2d4407780ee01c4242857680ef13f400284eb0702489203ac071090201d4a5c94bf26a6470c0318c7e80eb13f42f8807126a612048e1806300ea10bc804837306ee2f3c69e84550b4a016c8a48d5d238251347ea8c77128e0bec6d58a2680eb12048cf868880e315d434491b921e5018e2c38cb300c501be310885280d726e404d898080c748940318587291a083c2428833293e058a031c5870c16404c31d405fa916482202cce431e6a3be46e68d792432420202ac27d272a4b9a026c6c10a5a123c37786b326561324178886f16d245ac0e580e90ffa10f415889170995011e74e825f1d69010e1c38ae280831244128403f8c1e189c82a403d847a0002009c5850026169a01dc6a704d100a61188233074e5394350912f052e0062013c09b1889009617a8e5e802b1ae48b985be80270f4468b4009804e18e40128035004e000417f8009098202340478081011602440118def1a7e3ff482b8f1501b20a9c00980151d7a41740e781090885004e00480270c7200a4000801509b2004a00ad5a5018e0314013863909da0052014c0910046415c0458def2b4a031c047895f118a4afc8bc8181109a104482c4027804a00242608217004e16c41e484c705fe0ecc014808d011e022c04880231bde34fc7fe9057209e3c5406c953f087e1f2c8ad90cb234e3af4192904b006f07446694029804e1614012821718ea131a013c025259641cc0628034804b00942d4858b1a6616bc0048027113650fc8584027804a34cc31d85af004e0f6c5c0402789da0012012cd33004a18ec276803308450096276863b00120b440148025004e359c12f8faa804f09941308d08804b40fc69a82631f2900261ef80090b5d006ea268336802b001433540099dea13b400a80250036)))) (q (q (ReplayFast.packedGroup 6 0x12ca2e403f8d120f6c05240238b6a0b0a00ac023002a2c6406b80d5163e0b4416685e90676407a011c01501522c6200ac0231642035c00a80a31635008e06b833b002a2c6c01180d6802b035458f80150c5202ba00ac0d50b622c7c00a8b1d20f620c442280b8802b035c06c8b210da2001459180d5002a2c642d88b1f0b0e00342f182891086423497b834d007d036606b808510c61c9406a8b1f00f20a2200ac0af01aa2c7c06b8015164216642d88328807f0ceca8340158c52176c2bd8617002a00fc129918e81af036406b8b2081b302bc06a8b1f01b24e8c58d40d981aa2c7c06c931715fe1bbc019822b0d5e04d450b40d99632035c0188b2081af001427e8b1714c22c8c28180d681ab001406f8b2101b203842c38b2301aa2c6c2f292f319664282070c0df16422c8c3778b1d0c2a127206fcb2301be2c5c06a8b1b27e22984ac3823d00020cfc06bc0d71335037e01280d909fa2c8206ccb190c3e035481a8b1a81ab03540128b1901b22c840028b230d6e4d7c0798b1c81b313f406ac0d512960cfc4cd93f114c200145918b1701af13b45898751154d035659080a91632028c0548b191a6608ac92f838716421614357800516461bbc63b8a17262e01c457f40a9814e2c82051c1250045022e310808a811b021442e80790d5e205c9798ae08117186c5ce4075814e301a035c0750151013603a804c806f01d487140238b0a169c1e892b9262e0e6401b802307563dbc36d8585013a382c71e8d3322620e0ca1d824707b601ac002948106ca1a24a5a406ba5c234ba01bc5850b521bac2c280d528763bd4035904f013a022c01b83e280d70354035863a8117035495c40379dea34fc1ed9059006e415c22b8406806f039421c800900ce16c4a9f83710f8e1f2c8ad87d30e6e432c04582e71b4a0c7c0468ffd209600dc78a408b874e161436d8f1701ae3d6c678808b0a0e37bc1f6809b0145035e17f81030236047ca188ebd1e2a397c0e7816d029501ae2c2809d262e1b6cad2837500fa01ac1738f5b1c160e0c970809881ab16141e885a681a70b345b240d18db650ec33385ce819b47ac0538ee6818f24e42c28234818b3bec5b240c1800a0d8205cc5e3051102d68f58205157e0b447ab40b3874e243471040b1893e12fa044d2d5091217e439293a8810f185456a408580f21ba2041c60f276d01d60598083010e021448180b10c36001448882cd00ea21743cc8295045608bc04440b1816622cc35e8085120637e442e87990f5d0216042889e811300cc4784085800a244404280b3011223c4019822b0162185470288fc816302cc37786af0106021c3ef40898c3e02cc0028911006201d442e879901610216059800b0456235435780850112020c043832b26961bbc37986f1187e312448888e511fa0ffc1f38cc8816702cc05a88da816702cc448889f12160214041812903821dc43f78ecb09da2382059c0b3017223aa059c0051222242c06088b3010e230c05995570f5a221438184f111c1030619e890a8173140448540b589f2242a059c351118502c60418087044502be0028b22814f08bc30f80a68123082404840a7894600c2048c621000a54445aa408f811e024406280c704e5027e1a082051ec647ac0188ee6801f0d8400740998c0e37a43054059a1a210c430440559dce17a404f40478af6177c1ac40218dde0d7200bc1a10d5e00848ca885d002e4bcc30a815680434e2c0d090fd17bd005e296852b221a2f02002c00509fa00142818021008e02e400284f901b2081400b809f047e034404c404780aa011c00284f90172036400b80a701a202644cd86b307be16bc4c584a51dce1bd431185e906bd01560238005015e13e405c80d9002e029c068809913361acc8c4820509da015405f80cf01a6531409791430a4a156c4c580b3003a141c37a819f1dce06bc2f4822f00b1029e00280b901b213e40668017800a0ed400b887904923daca604047800a081405c80d90d9613b45e5805500420b4405380470bd2178c05a80b104c23a0a05ac2051d0e3a5c77381ad04c630e41ef8cb6814f0b4416680b51eb2029c79285e307c20f7c8c483d91eaa3d3c6dd84831ea102d6a9481f302cd011e00286cb09da2f2c74e8eb5008e094c6638eab07c20f7c8c483d9076a3b747668d9f1da616c424140b387be30e406b40a79e4a339c1318f588133226c05980c080ab001404c800500aa0ed405380210d962d1c4d08a67168602d411e84ed164e2f2ca6d4055814e008400289a1168e2d042f480d5015e13e46c08b17168a01541158dad10421fcc06f84ed164d037e7658a1c81ab001494d80d500a9029e00280a701b2004a053c0d9014e008400283b5168e299c5a185e3047a0b347df40d98132001206bc00500421b2c1ef83750b5e08cc1e2914281ab001419d914b076a530496b40d18042001495b82d3057243ea066c021080902d62f185e9180102ce238952c81630b3404f40a780420b4202ac2f7002d00861cd8005017202bc19d83b5004222b43444021815e0bac00286cb09da0dfc9d8802106760cfc0f4827508c20bdc1da84fd040a015405c866d292625bc1f48f6510c246e43408cd90c4655ac1f18387014e102c21783e5083e35d473c80b5047e3b9c43580b31c69029e00286cb29260fa405782eb09da0dfc9d8896f2372) (q (ReplayFast.packedGroup 6 0x46007801f0036005c597801116521ac400782ff000a2ccc3618019165601a427e8b2d164e4d3c308862301cd00660088b290af6177c30f801880372c0400b8b2f00222ca4007801b00d22cb427c8015045e358a00fd3f114c5006e0088b29165615ec02b801116522c0430e8019800a2ccc1178308802f001459986ef00222ca42f486170cda1ac400781ff015a20743c38845082a08bcabd8267165a08dc00b4011801e13e40078013165e006459680051666189c30786f1002a004458084890e4a13f420a867b164d0046008800e80333814580800f0026286431d934b00320b4420a80268033003c0098b2f000a2ccc377822b0269003e598800505ae003c59681a10c2a0e7a007c0051666003c594803304561bbc3578587003600645718b01070e01c450c401b800a2ccc8ca885f001e2ca437786af0b0e00640378b008033003c6598b28801f03ec00792f0802f1dfc0868b2b0c4616346ad400f903608bc9698b2b002e206c6d68b2d00d2003c5974017800a2ccc37786b10bd22cbc0348b2d0c22205a008c013165e001459980150d66008498b8b2a801f21cc554400d89f20034007803101860014273800d07420ee498b8dc90dbe08c411980631a2a006411083852169003e27d84f3001e003427380050ab21f241a091eb040a3d82007c00509e60e8471984e7001e00dc8fa400f80224c5c01583a109e6003427384fb002e006c1a080cd001d006e01881a118422a2c9bf86e4802f0554024401189e60e8427d84e7002e462400883e3000a00a2008c4f30936139c23784250f6600140084017a3ea13cc1d08e3309f646c400681390266302caaa809e801b0e8427d801b08f611f41688051001a46c4719849b09f200141708139026609347f48205019a55541a48f59014e013a006d3f1003611ec23e800509ce156427d82050086014406680170d5e0214006885d1ec211d422d86170149003617b800c802f1564022400d85ea014427d801b08f6033423e800509ce156410282d108de0e8425f83e107aa1a9c00691c7084a007c73380d12aaa005c1a4400da96612fc353900300ba4c7400c809d2aaa003479a8f5904a63d0a028c3a1077201442678dc880a313ec27380768053126ca9587b308b2004200dc02900a20e8400d84f309f2126c71991b109f60b846e4813902660b4410280cd1fd2555479a8f631eb2037c7bf402980a2006c01483a109e613e424d8e33236213ec2739361000a0b8417c813301ba3fa40308d7325665554033918921ae4912033c3e3232e433c1e64061873a3552028c01b23ea0e842798e3309ce001401bd12b1b860b9200dc03700360e8421590d507c500de27d91891251006e27c801b074210ac4948037097e01440308133230101861d084bf231a13cc27d91890bfa032c17d92fd019a0bdc0504037897213ec49483a12966139c01b80530032085c040403792521a9c065801b0c0e127c97e81b309f617bc4949189003613cc10280cd000a139c1d094b308560fe407482fd005212b4205803701c2172c44d40458f9202d201bc559008602c40308c9d19de332c6768ce5008a019c1b68107042200da030c55900c235fc12f8ca31eae3d447748f450632111410881771e9902c67918f2d1e623ccc6708f2b1dc63c9414f836d01ca1c52050cf2719d2097c7a5401b81620e8425f849f085652cc49483f901d213ec273801b04f60ccc05c401b8d46007c10f80a1017a006a058c3a1085652cc49483f909f64624028918d016213e4279821d21a23e6483e81330432057406687b4816324a402883a1085652cc1fc80e909f6139c3518d15043e0144050912b003702c4002801a81d31aac45e8f6e81c30e8427383d520f102c633b80b102c1005e00b8f7481bf06741fb402d8b0e00b206cc0330fb237ca061c0e114d101f631d934b29e6188c2c3807d06a60014ad2804b069a03640618c6d22523e6c03c83a917b237bc63c86e520b2106458840d986ea1a241ee88c481af2a1c06f409980063d72016c099005a09e486d4043808613e40028b3f1436036402184fd09da140c06b40d9a7e2010a06bc0d7166a267c06c8b2481cf1bbc40b887f20d2368c70e4043967a010c07495a901ce021442e8005167e1bbc8828b3681cf00c407380e11519039e07380e99676001459f86b70dde186c71440e3a39a477c274404381d2038c005822b000a2cfc35b86af0dde023424e92f3006238a45f78b7b008628e2074c0e3000a2cfc377808d093a4bcc0c880e88087161c02140e9806217940738bec81c7038c30d812681cf039c63b40e381c62c2c073c587000a2cfc65984a101ce179459c40e7a32a217c35786ef00de2c0a071c61f16ed038617f803118ee1af435780e1165200145aa80e3002a4404247885d10b61e9c8468aaf09ae090c62140e385fe00c40028b5501c22ca455784d7061a16ec4d184f71681038607082ff006231dc07192011699038e17f8031000a081c5aa40e185fe00c400286bd16aa1bbc5a892071c51037ea99958c81b304a419840b389ce2cc427980051692289c0598b530d622d9c37a861f102e20449c0802881ab0a244098c328173439c84c9162814b1bcc40b403f847a0bd40004013a7e202941ed8013007e25bc3408005282251fc31d945d0746012a057cb6114da0d4455940a986c2) (ReplayFast.packedGroup 6 0x3e1178009006600c413882990f2e20bc1409014801300cc03786ef0012002c6a78015005200341c5822f000a011c1ab805d006d002600a806f006600a4006809b004a00b400686ef0d661be43d6886f0ee6205c3cf8049007e007c00481c3024604a4027804d06720cd401a800e8013007c016800d03e6012c02683390012003a037c005002d00fe17f803f0062348418a9557008a0ef401340338c4200a4019861f001500cead48e05006501ae0218d5f0b0e182c15f90db0b59019e98b800a807753540f24037804e00dc01d40639eba34dc04a8171244e396a030c6b3213d017e2f185df152901761f2955f0089010e1fd804280b7177c26b4059830a04fa02bc5df00b5002e0058b5280a3002c059404f801626aa025c00b23d50126005890c808b002c5ac404180162afa01fc00b287900de00593ba8067002c9c1403180162ada016c00b169100ae0058b628053002c587402780162d7a00fc00b14e1005e0058b66801b289c005c01f001a0e34013802b067200a402b801f0b0e003400595a518ea001400b84f304560214431872510ba1fb43cc80792a220102015c005004e007c00682d1010a217c357838d2a22034c0554017803e0034013800b010a217c00286af05a2005c01580d310a60bd4634402baa22005e00f80050056015c01495a5004e0034005858718ea021442f80790d5e1bdc045861b005a188400b8b90805b01bc5b94029803e0014053800d00c2009a00fc00d001600ac02b82f5003e56942c385a71d021c74016849900f9007e0538091160d0036013808510ba200402b8029003e13fc12284eb014e00340128043000a39fc1f28a910a4a4d4c0f8894f0a622ca200fc029000a029c8918b5500ae00a40138031000a448c2058079005600cc00f834d0cc6029c5948b4d11da01aa019c029000a448c0538b40806300a4006840b004e01e40028057014e448c0188b41014e00340029123010a219440a8ee70ad6394401b91548063029c5d88a4913d6012c03a4029804e021442f8079000a00a416880d3006231bc01f4031800a015c0188029011e0034013808510c61c9442e87ed0f3201e42c3803318ea08ac27f804181aa0142018c02900ae0014013808510be00c402186f31c0a00fe05386af19be3092018c00d0052009c0428865102a01e4002802b00ae029c06483790d4e2ec461280751d4a186c1c3807a8053015c002808f004e021442d908d10ba00ac05386af0dde00c440b802901b22422014c6ef005600c401386af010a21740068029102e010c01f80a71756280c0248a42807f381402b40298056003402b8005005100c602b8005001a00ac01f8029805201042c38033006208c41d180e28083010c16886b7004e01e400280a7009e023480f83390c3647bc4f3402980ae0b4423d8005011e009c042885b211a0b8401580c901b20fec01490e10d4e165402c842f27fe06c201fc6ef00ae00140478027010a216c846885d0d5e00fc06c8a7a807f4e8c021800d00ae029c01f858718060104522403f8086015c00680a7007e3814601804180922eb201fce0100ae00fc02093a3147d00fe9d18a30804f017c0228027005600fc02e86ef006608ac3578a2122a22d5c14d91950c362c2442e800d1c3e005202fc0270066015c00291230151011601f805d0dde009c019822b00ae161c002802b0d5e01142d39123070e28840388b08808b0b345ab403f804e00cc0158f7d007e0174700885b211a00ac02b8027006608c40028a9d00be448c022405fa74629ba02ec00514e600140138033045600ac02b8f7d0b0e2a7402e85e5047a3804431878904ce034c2d3912324a6319c6ec82910dc901765ad802b80ba009c170805d00be00ac053800500c32e2c042885d0d5e089c40b405f8686015a015c05f00ae163436d86ad091a021442e880100ba029c002802b0c82557c0798e3107ca0182015c00d000a015c02f858d0db61ab4042885b211a218c392807900ba029c033802b00ee188c0318073116d01de2c686071c622364255811b017101ce292806708f6017400280a700ae16340d4805f0db61ab404288630e4a01e403183a9069a53445e8853100860fec870851f074a366c27f9487016d019e02e8005014e017c042885b211a218c392807900ae163403388b50c46018c45b94d11cf5019e006800500ae017c2c686db0d5a1234042885d10020174053804311b211d428683e51ccd0186030804280c70a24612406188ea143202fc0570b1a49b402e8005014e0d5436d86ad091a017c03086b700f248042758a030dc9018602b800500f201740538c0701e6309430d931080bf015c2c68043000a0214128805d014e2d5202ec0570066028c06b925f00ba0bd416883df1189017602f8057a22a31dc042885d000a1abc02b912315f20d2c40b4057800a31dc042885d0d5e2be4585881680a329545f08bbd1d9627f2025c6e910ca20543af885d0fda029c38c81f3100a04a425a8ecb072e05d431f84b1087601cc0eb8493072214ec10587bc809321a4432881510ba20043f6824a808b5174025834d21ce0c9c38040378a4a30640214031846600ca015c47b07f20e52014c6a10dae032200fc08510b6423403c83a922264c0c311801e804f00c4061401f8582010a00dc12926a23b2a00cc2770085005e48d806b1705))) (q (ReplayFast.packedGroup 6 0x7400480030dde009400d86b100d20014006802d002e0044360848f001e00d4533401b805e007400ac017000e00345a0802d005e000c009c00f00210026006800900360084001802d1656005c5a1800f8032125a004c01b001e0024006801f002e00b400a80108013001c01280390012177c53440098012006c01c803b001a00cc0168029004a1bec009802b008e3a44704803702e23d9c0188f74806f009437d8e691cee00c601b8e1c80270024006801304aa00fc65680310b41004e016803d1d5605bc0098f42807b00a401280471d2239340b88f428077001c012805f007600f430f822f000e009401d805f001e1bec906806c807b1afc0078617007a3b6c4228847103620a4109900c807b096412f8ed08077001c0128a688073006c0168007001e005c0088497001a00ec5a04033804a561a017c007000a2d5200dc0050052009400b89ad14e628a40168011005e006a00fc02913410026003802d001a000c002802100661bbc00b80090022009400586c1091e125c5a08a67003e2d0c0348035968a15f44a28aad05ba46f46894033804200140068029005a0044013d527000a009453980170047006c51440218052007400289ac803f16c42ef823d1ace546c68d401d801a000c014802d002e00444d080150033009400540158d8214b417784011b460e1c22f888107c61fec5494009804e02ea003c0090007000c0028025005200ac03f8007002a0b44032400785a200a40038035004a00140159121000601fca98801507d6010c892821702ca057c00e80c6802b00a40038025005a04fa003c005000600a401280072a6601fc1b082d1002a462477a8ff0802b001c1688005004a0d84014800300fe0fac00a8053004a4b5c05f933d003e483a00ac025000a00a4001807f06c20b4401f801908423ac46968f4d1bca04140e4803901b606f489c400785a200a40018025000a01fc1b08065002a00340108007084240aa003c029007e015400340218066025a00ac005004a00a4001807f0052000c0128005135a26a44c284631349000e0208015002e04a401280051bc20034016802502d2000c0b2813f019e454c69d8064800700440028015004a005c01181450042000c01f8e8a804729cc0118a668043005401f8ceb02d605c40104023a32205ac7604015804e00940b48005005a0054008802314e6051476b87f50ec205cc017c00d2a4d008e01380230dde00b400882e30029008e012800506c2483416880190006008c018818b1e523d341308f668047394c7348e2f04c2011471f401987d600c400c8e52802f009c00a400b8c464d0c311800f002e1bec01686832b0e1a0415d8b2b07c20adc0058a6b001e0f2c2968b42802f188c34082bb07aa4dea007c00f0c4600b400b86810d064d0c07f8022802f0f54340400f804e18a401e862f0dde188c0078025153e29fca79863b1c0a1acc135822b005e005c84a400f801e00f431480251529008e31186830df60aec63682b50016008c37e8fde807b0bfc31786290b621bec01e8b5d047a0d840628ab51a421e7c40d804b1efa0122025c5b10c463f6c01185df16a200b4a958d5e80934b4c5a8403d8c5e00240248b4f0d6215ec11e82ff0df62acc05782dd0079012637d82ff0c4616c4ac39343005a002402482bb0dfa016c005823d1fd501262d886232b0e0aec34182b3056e1824a958022807b1afc377830b0f3e1ca44278885005a0044381848f0079000602c8000808f05ec0004045a40a0002021c2ed0001010601280c0807f00040cd800d040900f60068027162d00de2968944802700a410240098026002201acd93001100ce366800880630be4000402b804a0d82013c4f9001100969f880088043000c65d40199cd209946534001804203040048027004a093c2818001003200aa013c0c100520064013802b0012252cac38000804f00244a580268057412c11b825704b60a847cb90d7202d009e0168019000a003400590490052033c9808027006200ac00082b50842405a018c9dd13e614b4595402d89da0022015c23d130900a62818008804f006404c806280330064010ce9b001100660048503001200640098005001a251401084ed05a200945358f7d007a389c00b900f24a203f407c901a804b252c00440218012006400982d1118a252c7be401fa62e4b2c2f840198032007c00485030012001472f807f09f2311c0948de0803f00240028020803300240028de1001a251400c801f0043016c4a58a6a803f00347b1818f0409006600481f30a0601fa00bc2cd14dd003627e800980120144018400b819e443a004c00900560054006801f001200cc3598005002e1bbc0188041004201142c68019045608bc699800a80331acc42b90f5212a0064135849103460b6c28840198df21e747359095005209ac00c401f800a009c00b801f0052005435980090066189c0418845008219e42f185e900ce011200fc0150062009c0198009002e09c437886270d660104044400f8dde011a004c009000a00cc00a80170d661bbc007800b004a00b44378857100e20bc1d1925f008a1afc00f80270b0e04ac035401f810e09c4018400f800a0024019822f0062007c013800f04e2024c0138965006e0f949f6401f802a00240198031000a005c377800d003e011c022401faabe0f9402181a300c1) (q (ReplayFast.packedGroup 2 0x1fc45a18641106a50545a2401580524624004400f801e1594002802d002200a401389ac80270024910934f01ee2992007c003005a005c0098009000600b40078017002200a400c82ef23120e2c4cc800907be372a007c015000e00a44d14009800a00a4016800d004a002400b89ad14e60044a9380228013) (ReplayFast.packedGroup 1 0x1a00a40028009000e009400b8015001e26845a08b4b14ce00b40088001028a0f841ef80030026002c582861d07160c4c4a980571d9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36185 : (runProg 6 (evenMask 217) (s36185,get4 s36185 0) p36185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h46 h64 h84 h90 h94 h100 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7653,(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4953 u32 32) u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1919,Z5838,Z1919,Z1919⟩,⟨Z2761,Z7026,Z2761,Z2761⟩⟩,⟨⟨Z194,Z3883,(R Z7852 u116 116),Z194⟩,⟨(R (R Z1074 u86 86) u93 93),Z5471,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2070,Z6589,Z2070,Z2070⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7185,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4458 u32 32) u96 96),Z386,Z386⟩,⟨Z1352,(R (R Z5599 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u108 Z2287 108),Z6800,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3233 u64 64),Z7325,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z578,(R Z4749 u78 78),Z578,Z578⟩,⟨(R u65 Z1701 65),Z5734,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z6896,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,Z7498,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7696 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4986 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),Z5859,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7062,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4072 u32 32) u78 78) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1135 7),Z5506,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7216,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4554,Z436,Z436⟩,⟨Z1379,(R (R Z5615 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z6820,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z4831 u32 32) u96 96),Z599,Z599⟩,⟨(R u100 Z1749 100),Z5755,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7733 u28 28),(R u1 Z42 1)⟩,⟨Z943,(R Z5040 u78 78),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6041,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,Z7089,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4370 u32 32) u93 93) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5539 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z6758,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7259,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z499,Z4624,Z499,Z499⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5632 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2430,(R Z6847 u28 28),Z2430,Z2430⟩,⟨Z3384,Z7420,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4868,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1788 u36 36),Z5792,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z6939,Z2651,Z2651⟩,⟨Z3635,(R Z7588 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7776,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),(R (R Z5433 u32 32) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2032,(R Z6411 u28 28),Z2032,Z2032⟩,⟨Z2872,Z7137,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4435 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5565 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2233,Z6779,Z2233,Z2233⟩,⟨Z3071,(R Z7292 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z541,Z4700,Z541,Z541⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2452,(R Z6876 u116 116),Z2452,Z2452⟩,⟨Z3439,(R Z7450 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z740 71),Z4888,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5815,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R Z7665 u116 116),(R u1 Z9 1)⟩,⟨(R Z809 u96 96),(R (R Z4972 u78 78) u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1923,Z5845,Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),Z7042,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3975 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 Z1080 22),Z5479,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u100 Z2075 100),Z6715,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7192 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4462 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z5603 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,Z6805,Z2308,Z2308⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7333 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z582 108),Z4811,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1717,Z5739,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,Z7506,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7700,(R u65 Z28 65)⟩,⟨Z859,(R (R (R Z4990 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨Z1963,Z5863,Z1963,Z1963⟩,⟨Z2830,Z7070,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z302 7),(R Z4100 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z7224,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,Z4570,Z453,Z453⟩,⟨Z1386,(R (R Z5619 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2403,(R Z6827 u116 116),Z2403,Z2403⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩,⟨⟨Z623,(R (R Z4835 u32 32) u96 96),Z623,Z623⟩,⟨(R u100 Z1753 100),Z5772,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6922 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3594,(R Z7564 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7738 u28 28),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5046 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6079,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z7098,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z327 71),(R Z4400 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R Z5545 u93 93),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R Z2210 u44 44),Z6763,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3034 57),Z7266,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R Z5636 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,(R Z6854 u116 116),Z2437,Z2437⟩,⟨Z3390,Z7428,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4872,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1799 100),Z5798,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2657,Z6953,Z2657,Z2657⟩,⟨Z3645,(R Z7592 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z7785 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5437 u32 32) u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2053 u36 36),(R Z6495 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2876,(R Z7143 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4442 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5574 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2271 108),(R Z6783 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7296,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z546,Z4716,Z546,Z546⟩,⟨(R Z1605 u93 93),Z5711,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3446,Z7468,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4892,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1877,Z5820,Z1877,Z1877⟩,⟨(R u20 Z2679 20),(R Z6990 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3696,(R Z7625 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7676 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4977 u78 78) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z7050,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3999 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u22 Z1092 22),Z5494,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z7200 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4467 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R (R Z5607 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2320 u46 46),Z6809,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7351 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z586,(R Z4822 u93 93),Z586,Z586⟩,⟨(R Z1735 u36 36),Z5744,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),Z6905,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z7516,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7716 u116 116),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),(R Z5018 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5869,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2837,Z7075,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4318 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6750,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7239,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z469 90),Z4594,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1390,(R (R Z5623 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2413,Z6836,Z2413,Z2413⟩,⟨Z3355,Z7406,Z3355,Z3355⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4853,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1757,Z5778,Z1757,Z1757⟩,⟨Z2613,Z6927,Z2613,Z2613⟩,⟨Z3609,Z7575,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨Z969,(R Z5052 u78 78),Z969,Z969⟩,⟨(R u71 Z2013 71),Z6305,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2860,Z7112,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z331 71),(R Z4420 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5549 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2219 108),Z6768,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3048 121),Z7272,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,Z4668,Z518,Z518⟩,⟨Z1566,(R (R Z5640 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2441,Z6864,Z2441,Z2441⟩,⟨Z3417,Z7437,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),Z4876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5804,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2661 u116 116),(R Z6961 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3661,Z7597,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7817 u116 116),Z141⟩,⟨(R u22 Z1032 22),(R (R Z5441 u32 32) u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2058,(R Z6535 u28 28),Z2058,Z2058⟩,⟨Z2885,Z7158,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4447 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5578 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2278 108),Z6787,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7301,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z557,(R Z4740 u78 78),Z557,Z557⟩,⟨(R u1 Z1672 1),Z5719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2487 108),Z6888,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3454,Z7478,Z3454,Z3454⟩⟩,⟨⟨Z758,Z4896,Z758,Z758⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨Z2729,Z7001,Z2729,Z2729⟩,⟨Z3712,Z7634,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7691 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1940,Z5855,Z1940,Z1940⟩,⟨(R u62 Z2786 62),Z7056,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z265,Z4044,Z265,Z265⟩,⟨(R (R u22 Z1101 22) u30 30),Z5500,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u121 Z2112 121),Z6730,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2943 57),Z7206,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4540,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5611 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2339,Z6815,Z2339,Z2339⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4827 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1741 100),Z5749,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z6909,Z2560,Z2560⟩,⟨Z3528,(R Z7525 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7722,(R u1 Z37 1)⟩,⟨(R u20 Z921 20),(R Z5033 u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1984 7),Z5963,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z7080 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4348,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2166 108),(R Z6754 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3020 57),(R Z7251 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4604,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1423 90),(R (R Z5627 u32 32) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2426,(R Z6841 u28 28),Z2426,Z2426⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,Z4857,Z654,Z654⟩,⟨Z1776,Z5784,Z1776,Z1776⟩,⟨Z2632,Z6934,Z2632,Z2632⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7761 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),(R Z5425 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),Z6367,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2865,Z7127,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4430 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5560 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2224 108),Z6773,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3058 121),(R Z7281 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z529,Z4680,Z529,Z529⟩,⟨Z1579,(R (R Z5645 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2448,Z6869,Z2448,Z2448⟩,⟨Z3427,(R Z7442 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4881,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5810,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2665,(R Z6969 u116 116),Z2665,Z2665⟩,⟨Z3670,Z7602,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3879,(R Z7830 u116 116),(R u100 Z180 100)⟩,⟨Z1062,Z5462,Z1062,Z1062⟩,⟨Z2064,(R (R Z6563 u28 28) u116 116),Z2064,Z2064⟩,⟨(R Z2900 u64 64),Z7173,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4452 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),(R Z5583 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6795,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7318 u116 116),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z574,(R Z4745 u78 78),Z574,Z574⟩,⟨(R u65 Z1694 65),Z5728,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z780,Z4900,Z780,Z780⟩,⟨Z1903,Z5834,Z1903,Z1903⟩,⟨Z2743,Z7016,Z2743,Z2743⟩,⟨Z3718,(R Z7646 u28 28),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7654,(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R Z4960 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1920,Z5840,Z1920,Z1920⟩,⟨Z2764,(R Z7029 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u93 93),Z5475,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2071,(R Z6595 u116 116),Z2071,Z2071⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7188,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4459 u32 32) u96 96),Z387,Z387⟩,⟨Z1353,(R (R Z5600 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6801,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3234 u64 64),Z7326,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4750 u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u65 Z1703 65),Z5735,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),Z6898,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z7499 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,Z7697,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5860,Z1951,Z1951⟩,⟨Z2825,Z7063,Z2825,Z2825⟩⟩,⟨⟨(R Z295 u78 78),(R Z4084 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),Z5508,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6737,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4556,Z440,Z440⟩,⟨Z1381,(R (R Z5616 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z6822,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,Z7399,Z3333,Z3333⟩⟩,⟨⟨Z609,(R (R Z4832 u32 32) u96 96),Z609,Z609⟩,⟨(R u100 Z1750 100),Z5756,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2586,Z6919,Z2586,Z2586⟩,⟨Z3579,Z7534,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R Z7734 u28 28),(R u1 Z43 1)⟩,⟨Z954,(R Z5042 u78 78),Z954,Z954⟩,⟨(R u7 Z1993 7),Z6043,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,(R Z7093 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5540 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z6759,Z2204,Z2204⟩,⟨(R u57 Z3031 57),Z7260,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z500,Z4628,Z500,Z500⟩,⟨Z1461,(R (R Z5633 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2431,Z6849,Z2431,Z2431⟩,⟨Z3385,(R Z7421 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4869,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1790 u36 36),Z5793,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2652,Z6940,Z2652,Z2652⟩,⟨Z3641,(R Z7589 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R Z7780 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z5434 u32 32) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2038,Z6425,Z2038,Z2038⟩,⟨Z2873,Z7139,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4438 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5570 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2234,Z6780,Z2234,Z2234⟩,⟨(R (R Z3092 u44 44) u64 64),Z7293,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z543,Z4704,Z543,Z543⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2453,(R Z6881 u116 116),Z2453,Z2453⟩,⟨Z3441,(R (R Z7451 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),Z4889,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5816,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u20 Z2673 20),(R Z6980 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3690,Z7620,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z7667,(R u1 Z12 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4973 u78 78) u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7043 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3976 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u22 Z1082 22),Z5480,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2080,Z6716,Z2080,Z2080⟩,⟨(R u57 Z2935 57),Z7193,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4463 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R (R Z5604 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6806,Z2310,Z2310⟩,⟨(R (R Z3259 u125 125) u128 128),Z7337,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z583,(R (R (R Z4813 u32 32) u93 93) u96 96),Z583,Z583⟩,⟨Z1729,Z5740,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6902,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,(R Z7510 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7703 u116 116),(R u65 Z29 65)⟩,⟨Z864,(R Z5005 u78 78),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),Z5864,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2832,Z7071,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z304 7),(R Z4104 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5513 u32 32) u93 93) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6745,Z2131,Z2131⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z458,Z4580,Z458,Z458⟩,⟨Z1387,(R (R Z5620 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2404,(R Z6829 u28 28),Z2404,Z2404⟩,⟨Z3351,Z7403,Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R Z4836 u32 32) u96 96),Z625,Z625⟩,⟨(R u100 Z1754 100),Z5774,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6923,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3595,(R Z7566 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R (R Z7739 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z5048 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6095 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2857,Z7101,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z328 71),(R Z4408 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u22 (R u20 Z1194 20) 22),(R Z5546 u93 93),(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨(R Z2212 u44 44),Z6764,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3045 121),Z7267,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z514,Z4648,Z514,Z514⟩,⟨(R Z1472 u30 30),(R (R Z5637 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2438,Z6857,Z2438,Z2438⟩,⟨Z3412,(R Z7434 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z4873,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5799,Z1805,Z1805⟩,⟨Z2658,Z6954,Z2658,Z2658⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R Z7789 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5438 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z6509,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2877,Z7146,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4443 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5575 u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6784,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7297 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z547,Z4724,Z547,Z547⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3447,Z7474,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),Z4893,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R u20 Z2681 20),(R Z6992 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3707,(R Z7630 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7677,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z4978 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z5851,Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R Z7051 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,⟨(R (R u22 Z1098 22) u30 30),Z5495,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u57 Z2091 57),Z6725,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z7202,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4516,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5608 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2332,Z6811,Z2332,Z2332⟩,⟨Z3317,(R Z7356 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z587 108),(R Z4823 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1738 u36 36),Z5745,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2550 121),Z6906,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,(R Z7520 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7718,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z5019 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5871,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2838,Z7076,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4319 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5517 u32 32) u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z6751,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7242,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4596,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1391,(R (R Z5624 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2415,(R Z6837 u116 116),Z2415,Z2415⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4854,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1758,Z5779,Z1758,Z1758⟩,⟨Z2619,(R Z6930 u116 116),Z2619,Z2619⟩,⟨Z3610,(R Z7576 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z971 20),(R Z5054 u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2016 71),(R Z6309 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2862,Z7119,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4426 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5550 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u108 Z2220 108),(R Z6769 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3055 121),(R Z7276 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z519,Z4672,Z519,Z519⟩,⟨(R Z1574 u32 32),(R (R Z5641 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2443,Z6866,Z2443,Z2443⟩,⟨Z3422,Z7438,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z4877,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),Z5806,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2662 u116 116),Z6962,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3876,Z7818,(R u20 Z155 20)⟩,⟨Z1038,(R (R Z5442 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2059,(R Z6543 u28 28),Z2059,Z2059⟩,⟨Z2888,Z7160,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4448 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),(R Z5579 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6790,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7302,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4741 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z1674 1),Z5722,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,⟨Z3456,Z7482,Z3456,Z3456⟩⟩,⟨⟨Z771,Z4897,Z771,Z771⟩,⟨Z1898,Z5827,Z1898,Z1898⟩,⟨Z2735,Z7003,Z2735,Z2735⟩,⟨Z3713,Z7637,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7692 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4983 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),Z5856,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z7058 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4064 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5501,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u121 Z2115 121),Z6732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z7209,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4541,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5612 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6816 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3322,(R Z7368 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4828 u32 32) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1743,Z5750,Z1743,Z1743⟩,⟨Z2576,Z6911,Z2576,Z2576⟩,⟨Z3531,(R (R Z7529 u28 28) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R Z7725 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),(R Z5034 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1986 7),Z6005,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2849,Z7083,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5534 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6755,Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4612,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u90 Z1424 90),(R (R Z5629 u32 32) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2427,(R Z6842 u28 28),Z2427,Z2427⟩,⟨Z3376,Z7414,Z3376,Z3376⟩⟩,⟨⟨Z657,Z4858,Z657,Z657⟩,⟨Z1777,Z5786,Z1777,Z1777⟩,⟨Z2633,Z6935,Z2633,Z2633⟩,⟨Z3627,Z7583,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R (R Z7766 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z977 20),(R Z5429 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2022 71),(R Z6395 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2866,(R Z7128 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4431 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5562 u93 93),Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z6774,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3059 121),Z7282,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,Z4682,Z535,Z535⟩,⟨Z1597,(R (R Z5646 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2449,Z6871,Z2449,Z2449⟩,⟨Z3428,Z7443,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),Z4882,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5811,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2667,Z6971,Z2667,Z2667⟩,⟨Z3672,(R Z7603 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3880,Z7831,(R u100 Z182 100)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5467,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2067 100),(R Z6567 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2902 u64 64),Z7175,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4454 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5584 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6796 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3211,Z7320,Z3211,Z3211⟩⟩,⟨⟨Z575,(R Z4746 u78 78),Z575,Z575⟩,⟨(R u65 Z1695 65),Z5729,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7492,Z3472,Z3472⟩⟩,⟨⟨(R Z782 u32 32),Z4901,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1905,Z5835,Z1905,Z1905⟩,⟨Z2744,Z7022,Z2744,Z2744⟩,⟨Z3719,(R Z7649 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7655,(R u1 Z6 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4964 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1921,Z5841,Z1921,Z1921⟩,⟨(R (R Z2766 u118 118) u125 125),Z7037,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3886,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1077 22),Z5476,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u100 Z2073 100),Z6713,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7189,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4460 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5601 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u108 Z2291 108),Z6803,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3254,Z7329,Z3254,Z3254⟩⟩,⟨⟨Z580,(R (R Z4800 u32 32) u96 96),Z580,Z580⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6899 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z7698,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5861,Z1954,Z1954⟩,⟨Z2826,Z7068,Z2826,Z2826⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4088 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z6738 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7218,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z444,Z4564,Z444,Z444⟩,⟨Z1384,(R (R Z5617 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3335,Z7400,Z3335,Z3335⟩⟩,⟨⟨Z620,(R (R Z4833 u32 32) u96 96),Z620,Z620⟩,⟨(R u100 Z1751 100),Z5759,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2596,Z6920,Z2596,Z2596⟩,⟨Z3589,(R Z7537 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R Z7735 u28 28),(R u1 Z44 1)⟩,⟨Z958,(R Z5044 u78 78),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6057,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z7096,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4372 u32 32) u93 93) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5541 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6761,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z7262,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4632,Z503,Z503⟩,⟨Z1464,(R (R Z5634 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2433,Z6850,Z2433,Z2433⟩,⟨Z3386,Z7423,Z3386,Z3386⟩⟩,⟨⟨Z705,Z4870,Z705,Z705⟩,⟨Z1791,Z5794,Z1791,Z1791⟩,⟨Z2655,Z6941,Z2655,Z2655⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7782,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R (R Z5435 u32 32) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2044,Z6427,Z2044,Z2044⟩,⟨Z2874,Z7140,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4439 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5572 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2241,Z6781,Z2241,Z2241⟩,⟨(R (R Z3093 u28 28) u64 64),Z7294,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z544,Z4710,Z544,Z544⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2454,Z6882,Z2454,Z2454⟩,⟨Z3443,Z7455,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4890,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u20 Z2675 20),Z6983,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3691,(R Z7621 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z7673,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4975 u78 78) u93 93),Z811,Z811⟩,⟨Z1925,Z5848,Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z7047,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3990,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u22 Z1086 22),Z5482,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨(R u57 Z2936 57),Z7196,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4464 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),(R (R Z5605 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u46 46),Z6807,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7340,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z584,(R Z4815 u93 93),Z584,Z584⟩,⟨Z1730,Z5741,Z1730,Z1730⟩,⟨(R u121 Z2544 121),Z6903,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,Z7706,(R u65 Z30 65)⟩,⟨(R u22 (R u20 Z865 20) 22),(R Z5008 u78 78),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨(R Z1973 u118 118),Z5866,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2834,(R Z7072 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z305 7),(R Z4112 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6746 u116 116),Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7227,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),Z4584,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1388,(R (R Z5621 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2407,Z6830,Z2407,Z2407⟩,⟨Z3352,Z7404,Z3352,Z3352⟩⟩,⟨⟨Z638,(R (R Z4837 u32 32) u96 96),Z638,Z638⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),Z6925,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3596,(R Z7568 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R Z7748 u28 28),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z5049 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),Z6269,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2858,(R Z7105 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z329 71),(R Z4412 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5547 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u108 Z2216 108),Z6766,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3046 121),(R Z7270 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4652,Z515,Z515⟩,⟨Z1553,(R (R Z5638 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2439,Z6858,Z2439,Z2439⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4874,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨Z2659,(R Z6957 u116 116),Z2659,Z2659⟩,⟨Z3649,(R (R Z7595 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R Z7794 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1025 22),(R (R Z5439 u32 32) u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2056 u36 36),Z6511,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2878,Z7147,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4445 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),(R Z5576 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6785,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7298,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z548,Z4732,Z548,Z548⟩,⟨(R u1 Z1663 1),Z5714,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3449,Z7476,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),Z4894,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u20 Z2684 20),(R Z6995 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3708,Z7631,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7680 u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4980 u32 32) u78 78) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1934,Z5852,Z1934,Z1934⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7054,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u22 Z261 22),Z4032,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1099 22),Z5496,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u57 Z2095 57),Z6726,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z7203,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5609 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2334,Z6812,Z2334,Z2334⟩,⟨Z3318,(R (R Z7360 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z588 108),(R Z4824 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u100 Z1739 100),Z5747,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2551 121),(R Z6907 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7521,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7720,(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5026 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨Z2842,Z7077,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),Z4330,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6752,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3018,(R Z7246 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z480 90),Z4600,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1392,(R (R Z5625 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2423,Z6838,Z2423,Z2423⟩,⟨Z3372,(R Z7409 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z651 u93 93),Z4855,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1763,Z5780,Z1763,Z1763⟩,⟨Z2620,Z6932,Z2620,Z2620⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7756 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R Z5055 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2018 71),(R Z6341 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z7122,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4427 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5556 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2222 108),Z6770,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3056 121),Z7278,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨(R Z1577 u32 32),(R (R Z5642 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2444,(R Z6867 u116 116),Z2444,Z2444⟩,⟨Z3424,Z7439,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4879,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5808,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3877,Z7820,(R u20 Z158 20)⟩,⟨Z1041,Z5459,Z1041,Z1041⟩,⟨(R u100 Z2061 100),(R Z6545 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2897,Z7162,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4450 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5581 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2280 108),(R Z6791 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7304,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4742 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1680,Z5723,Z1680,Z1680⟩,⟨(R u108 Z2498 108),Z6890,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3469,(R Z7486 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z773,Z4898,Z773,Z773⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨Z2740,Z7006,Z2740,Z2740⟩,⟨Z3715,(R Z7641 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7694 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4984 u32 32) u78 78) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1948 u46 46),Z5857,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2789 62),Z7059,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R (R (R Z4070 u32 32) u78 78) u96 96),Z269,Z269⟩,⟨Z1129,Z5502,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z7213 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5613 u32 32) u96 96),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),Z6817,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,Z7385,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4829 u32 32) u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1744,Z5751,Z1744,Z1744⟩,⟨Z2581,Z6912,Z2581,Z2581⟩,⟨Z3534,Z7531,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7730 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z5036 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1987 7),Z6007,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z7084,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z320 71),Z4352,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5536 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2177 108),Z6756,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3022 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4616,Z493,Z493⟩,⟨Z1430,(R (R Z5630 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2428,(R Z6845 u28 28),Z2428,Z2428⟩,⟨Z3380,Z7417,Z3380,Z3380⟩⟩,⟨⟨Z663,Z4864,Z663,Z663⟩,⟨Z1779,Z5787,Z1779,Z1779⟩,⟨Z2634,(R Z6936 u28 28),Z2634,Z2634⟩,⟨Z3632,Z7585,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3859,(R (R Z7768 u28 28) u116 116),Z87⟩,⟨(R u20 Z980 20),(R Z5430 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2023 71),Z6405,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,(R Z7131 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4432 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5563 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6776,Z2226,Z2226⟩,⟨(R u121 Z3060 121),(R Z7285 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,Z4688,Z538,Z538⟩,⟨Z1598,(R (R Z5647 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2450,(R Z6872 u116 116),Z2450,Z2450⟩,⟨Z3430,(R Z7444 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),Z4884,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1857 100),Z5812,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,(R Z6972 u28 28),Z2668,Z2668⟩,⟨Z3675,Z7612,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3881,Z7834,(R u100 Z185 100)⟩,⟨(R Z1072 u86 86),Z5468,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2068 100),Z6577,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2904 u64 64),Z7179,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4455 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5586 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6797,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3231,(R Z7322 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z576 108),(R Z4747 u78 78),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3475,Z7495,Z3475,Z3475⟩⟩,⟨⟨(R Z783 u32 32),Z4902,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1909,Z5836,Z1909,Z1909⟩,⟨Z2757,Z7024,Z2757,Z2757⟩,⟨Z3722,(R (R Z7650 u28 28) u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7661,(R u1 Z7 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R (R Z4966 u32 32) u78 78) u93 93) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1922,Z5842,Z1922,Z1922⟩,⟨(R (R Z2767 u118 118) u125 125),Z7040,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3923 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1079 22),Z5478,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u100 Z2074 100),Z6714,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7191,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4461 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1360,(R (R Z5602 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2295,(R Z6804 u116 116),Z2295,Z2295⟩,⟨Z3257,Z7332,Z3257,Z3257⟩⟩,⟨⟨(R u108 Z581 108),Z4807,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6900,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3510,Z7503,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7699,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,⟨Z2827,Z7069,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4092 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1141 7),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6739,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7221,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z447,Z4568,Z447,Z447⟩,⟨Z1385,(R (R Z5618 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2402,Z6826,Z2402,Z2402⟩,⟨Z3337,(R Z7401 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4834 u32 32) u96 96),Z621,Z621⟩,⟨(R u100 Z1752 100),Z5766,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6921,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3591,(R Z7559 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R Z7736 u28 28),(R u1 Z45 1)⟩,⟨Z961,(R Z5045 u78 78),Z961,Z961⟩,⟨(R u7 Z1996 7),Z6067,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,(R Z7097 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),(R Z4388 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5543 u93 93),Z1182,Z1182⟩,⟨Z2209,(R Z6762 u116 116),Z2209,Z2209⟩,⟨(R u57 Z3033 57),(R Z7263 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,Z4640,Z509,Z509⟩,⟨(R Z1469 u30 30),(R (R Z5635 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,Z6853,Z2435,Z2435⟩,⟨Z3388,(R Z7424 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4871,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2656,Z6950,Z2656,Z2656⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,Z7784,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5436 u32 32) u96 96),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2052 u36 36),(R Z6443 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2875,Z7142,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4440 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5573 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6782,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7295,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z545,Z4712,Z545,Z545⟩,⟨(R Z1604 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2463,(R Z6883 u116 116),Z2463,Z2463⟩,⟨Z3445,(R Z7459 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4891,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,Z5819,Z1874,Z1874⟩,⟨Z2677,Z6986,Z2677,Z2677⟩,⟨Z3692,Z7622,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7675,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4976 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1927,Z5849,Z1927,Z1927⟩,⟨(R u62 Z2774 62),Z7048,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3998 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u22 Z1088 22),Z5486,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u57 Z2086 57),Z6722,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),Z7199,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4466 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5606 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2318 u46 46),(R Z6808 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7347,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4820 u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1734 u36 36),Z5742,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2547 121),Z6904,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7712,(R u65 Z31 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5010 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5868,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2836,Z7073,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R Z4116 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6748,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7232,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z462,Z4592,Z462,Z462⟩,⟨Z1389,(R (R Z5622 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2412,Z6833,Z2412,Z2412⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4850,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6926,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3608,Z7572,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R (R Z7752 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z5050 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),Z6271,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2859,Z7107,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5548 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2217 108),Z6767,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3047 121),Z7271,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z517,Z4664,Z517,Z517⟩,⟨Z1564,(R (R Z5639 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2440,Z6863,Z2440,Z2440⟩,⟨Z3415,Z7436,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4875,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z5802,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2660 u116 116),Z6959,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R Z7806 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1028 22),(R (R Z5440 u32 32) u96 96),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u100 Z2057 100),(R Z6527 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2884,Z7152,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4446 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5577 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6786,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7300,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R Z4736 u78 78),Z551,Z551⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2485 108),Z6887,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3451,(R Z7477 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z754,Z4895,Z754,Z754⟩,⟨Z1894,Z5825,Z1894,Z1894⟩,⟨Z2719,(R (R Z6999 u28 28) u116 116),Z2719,Z2719⟩,⟨Z3710,(R Z7633 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7688 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4981 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5854,Z1937,Z1937⟩,⟨(R u62 Z2783 62),Z7055,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z262,Z4040,Z262,Z262⟩,⟨(R (R u22 Z1100 22) u30 30),Z5498,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u57 Z2099 57),Z6728,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2942 57),Z7204,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4536,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5610 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2336,Z6813,Z2336,Z2336⟩,⟨Z3319,Z7364,Z3319,Z3319⟩⟩,⟨⟨Z589,(R Z4825 u93 93),Z589,Z589⟩,⟨(R u100 Z1740 100),Z5748,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2556,Z6908,Z2556,Z2556⟩,⟨Z3527,(R Z7522 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R Z7721 u116 116),(R u1 Z36 1)⟩,⟨Z917,(R Z5027 u78 78),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5961,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z7079,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2164 108),Z6753,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3019 57),(R Z7248 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u90 Z482 90),Z4602,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1393,(R (R Z5626 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2425,(R Z6839 u28 28),Z2425,Z2425⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4856,Z653,Z653⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨Z2623,Z6933,Z2623,Z2623⟩,⟨Z3613,Z7579,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R (R Z7757 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z974 20),(R Z5056 u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2019 71),(R Z6343 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R Z7126 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R Z4428 u32 32) u96 96),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5557 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2223 108),Z6772,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3057 121),Z7280,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z525,Z4678,Z525,Z525⟩,⟨(R Z1578 u32 32),(R (R Z5644 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2446,Z6868,Z2446,Z2446⟩,⟨Z3425,Z7441,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4880,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1851 100),Z5809,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2664 u116 116),Z6966,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3666,Z7600,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,Z7822,(R Z163 u36 36)⟩,⟨Z1049,Z5461,Z1049,Z1049⟩,⟨(R u100 Z2062 100),(R Z6547 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2899 u64 64),(R Z7170 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4451 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5582 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2281 108),Z6793,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 Z3181 62),Z7314,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z573,(R Z4744 u78 78),Z573,Z573⟩,⟨(R u65 Z1692 65),Z5726,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6891 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3470,Z7490,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u32 32),Z4899,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1902,Z5833,Z1902,Z1902⟩,⟨Z2741,(R Z7007 u116 116),Z2741,Z2741⟩,⟨Z3716,(R Z7643 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R Z7695 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),Z5858,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7061,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨Z286,(R (R (R Z4071 u32 32) u78 78) u96 96),Z286,Z286⟩,⟨(R u7 Z1132 7),Z5503,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6734,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z7215,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4552,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5614 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6819 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3326,(R Z7386 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z593,(R (R Z4830 u32 32) u96 96),Z593,Z593⟩,⟨Z1746,Z5752,Z1746,Z1746⟩,⟨Z2582,(R Z6915 u116 116),Z2582,Z2582⟩,⟨Z3574,Z7532,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7732 u116 116),(R u1 Z40 1)⟩,⟨Z932,(R Z5039 u78 78),Z932,Z932⟩,⟨(R u7 Z1990 7),Z6039,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,Z7086,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5538 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6757,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z7257,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z496,Z4619,Z496,Z496⟩,⟨(R u90 Z1436 90),(R (R Z5631 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2429,(R (R Z6846 u28 28) u116 116),Z2429,Z2429⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4866,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1787 u36 36),Z5790,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,Z6937,Z2635,Z2635⟩,⟨Z3633,(R Z7586 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7774 u116 116),Z88⟩,⟨(R u20 Z982 20),(R (R Z5432 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,(R Z6409 u28 28),Z2030,Z2030⟩,⟨Z2869,(R (R Z7135 u28 28) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4434 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z5564 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,Z6778,Z2228,Z2228⟩,⟨Z3069,(R Z7290 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z540,Z4696,Z540,Z540⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5648 u32 32) u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2451,Z6873,Z2451,Z2451⟩,⟨Z3437,(R Z7447 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),Z4887,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5813,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u20 Z2670 20),Z6973,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3677,Z7615,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3882,Z7841,(R Z188 u84 84)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5470,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z2069 100),Z6579,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2914,Z7182,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4456 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R (R Z5598 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6799,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3232 u64 64),Z7323,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z577,(R Z4748 u78 78),Z577,Z577⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7496,Z3500,Z3500⟩⟩,⟨⟨Z802,Z4903,Z802,Z802⟩,⟨Z1914,Z5837,Z1914,Z1914⟩,⟨Z2758,(R Z7025 u116 116),Z2758,Z2758⟩,⟨Z3733,Z7652,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36185 ok36185)
