import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 94564442964012) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 7010429357724455305228) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 221195) (lf 98960341893131) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 8043618185729653817398) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490512009) (lf 1130491477735243802) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056518695862450) (lf 909804097522712588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1450129) (lf 128652189450304) (lf 1450129) (lf 1450129)) (node (lf 3691405347) (lf 8634058113476532584506) (lf 3691405347) (lf 3691405347)) (node (lf 113263389507728) (lf 138001863524420) (lf 113263389507728) (lf 113263389507728)) (node (lf 3195139) (lf 7305676349792728727578) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 1117021359777448042) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 9371909869724328706120) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 6125057697579801018376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 7010591503803715354666) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 9150611975841031946284) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126029664987136202) (lf 6272586616372495335436) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 95118293082253) (lf 900819990360948790) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 1116992771199598646) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206375243971) (lf 1130507970812559392) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130791) (lf 7010501419716539875348) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1117004867103031372) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112869908) (lf 1053952271081603136) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 46734814781461) (lf 6051162634893771505672) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 7231916398394055458848) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635348) (lf 7822239228152575868956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227824150620029098) (lf 1117004865827766348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 747672312316477448) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506491) (lf 7453340390867895566392) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 981883680853590068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1103486371706159116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833871) (lf 7453223273088327909388) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385035) (lf 102263910301754) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 13758980293) (lf 134701315325990) (lf 13758980293) (lf 13758980293)) (node (lf 2089211) (lf 999880488116797460) (lf 2089211) (lf 2089211))) (node (node (lf 10256632915856606773254) (lf 1144031962425442390) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 1117009263874179136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038103) (lf 7231790284410349322248) (lf 14967038103) (lf 14967038103)) (node (lf 3162395) (lf 7453250307880231714852) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 9150503880653881835548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823350956087) (lf 9150621005030519259220) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7231952413996934955016) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 909831585313407038) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 9150566944242804670516) (lf 101166882259080) (lf 101166882259080)) (node (lf 127008023109831) (lf 1103489670777962516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1666396739890462770) (lf 7010591487311040937996) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 117656804573248) (lf 1187857) (lf 1187857)) (node (lf 855780697969082534) (lf 963872580610555962) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6375989319) (lf 138000521297968) (lf 6375989319) (lf 6375989319)) (node (lf 8523735103) (lf 828744801788035094) (lf 8523735103) (lf 8523735103))) (node (node (lf 12416376969) (lf 136348502524000) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 1035953265466703936) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 675614717875765256) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7231979452087373643814) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 139650796044462) (lf 9150612001129799385178) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 882780301137838088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1116987273641459756) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 9372063010803357253738) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 8191020978444014092300) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 98962489376779) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8633913996089433210934) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829174317131) (lf 1130500273828397082) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007221) (lf 5682272796012252938260) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 136348770959424) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1116994970223116346) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 138001997692998) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7305739400187512029210) (lf 3293443) (lf 3293443))) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 1026930672914923592) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 7231862342004387381256) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 855777394668585002) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9371999926323713490988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 1130525561388253192) (lf 125907840311491) (lf 125907840311491)) (node (lf 1126029114627145898) (lf 7305604284502109274124) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 112710479093893) (lf 1026920779927552054) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059277) (lf 9150503894947532996662) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314768067) (lf 1130496975964553252) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783959) (lf 765693307493105684) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 1053958868151468043) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 112156629106752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681532436) (lf 6789032397843495747592) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260687) (lf 7305766425083811184672) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 837755296893321244) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 9150621000632472748108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943790294) (lf 7231889363602151653384) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277119) (lf 7453367412465659838520) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 819740903148535836) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 1053941275965259828) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 1130514566540247052) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503516619794991923246) (lf 8191102043237306908684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 1053944576715079738) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1116992771199860790) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 1130507971483648042) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 7305604289999667413014) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 1035947770391609434) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1035945568885194816) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 666607518621007880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375389) (lf 792723701350400036) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 8634031075386093895708) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 9371927891819419615318) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 828737105206640648) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 7453376426261984362564) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 94567328645164) (lf 1630343) (lf 1630343)) (node (lf 32438747488291) (lf 1116991671688233012) (lf 32438747488291) (lf 32438747488291)) (node (lf 8486466157489772093574) (lf 137998642298900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007251) (lf 7305766414088694906892) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 119852807749643) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1035930175722225722) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695943) (lf 1103490772705525816) (lf 1695943) (lf 1695943)) (node (lf 140204511772894) (lf 882787997316579350) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1319061) (lf 139646433230859) (lf 1319061) (lf 1319061)) (node (lf 1405189058732695606) (lf 1053968763756265536) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 810742495222071340) (lf 10805813393) (lf 10805813393)) (node (lf 35738356228129) (lf 9371981937213971415130) (lf 35738356228129) (lf 35738356228129)) (node (lf 61029942616135) (lf 891787500392595464) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 9371864818334892130348) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 1130488177992351752) (lf 15235342531) (lf 15235342531)) (node (lf 1621361843598295112) (lf 6051207673089068548108) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 24740152582149) (lf 1144013270459334708) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131661) (lf 918834384642506806) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 1130512368456482842) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 109957605818379) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8634112156672061128762) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 138002266177610) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 7453376403172240179226) (lf 3211529) (lf 3211529))) (node (node (lf 981886983818403978) (lf 810733699129049116) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105016045559963) (lf 9150611991234194735176) (lf 105016045559963) (lf 105016045559963)) (node (lf 995415378645057692) (lf 738665113061720072) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3424567) (lf 891806191687614506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8043600170231632674868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1130484879725854732) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 6272613637970259607564) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046280383705464964) (lf 1144014369366392843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 9371900852629469298742) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058123378647646346) (lf 137999716040740) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577650871) (lf 7305793440084505690132) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 981902372551442443) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 1117004865827602496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 8190984947447971807240) (lf 14295802005) (lf 14295802005)) (node (lf 3195157) (lf 8191246169420499304480) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 954848888547180572) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 9150548947436481200212) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 765686710423339016) (lf 6510338081) (lf 6510338081)) (node (lf 3162439) (lf 891813888671662136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 85770967449628) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 7822338320538517733428) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 1130485979774369812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941681) (lf 7305676342096147333132) (lf 1941681) (lf 1941681))) (node (node (lf 1433745) (lf 1144016569262653498) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8634112154473037873206) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 1130525563669954602) (lf 13758931085) (lf 13758931085)) (node (lf 2007261) (lf 6272631657866327261206) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 1144034161180262490) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1026940568519524416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868617) (lf 6124994647185017716744) (lf 16711868617) (lf 16711868617)) (node (lf 3211553) (lf 891802893555384356) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 8634058096983858167836) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 9150611998930776129622) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 909835983359918150) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 1035922481624170540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 8634112153373526245428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 1130500273559961622) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7305793435686459179020) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 6442975243) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 9371846811632964010042) (lf 1450159) (lf 1450159)) (node (lf 14966972615) (lf 1130512370872401982) (lf 14966972615) (lf 14966972615)) (node (lf 1040505) (lf 6272613645666841002010) (lf 1040505) (lf 1040505))) (node (node (lf 1515681) (lf 1117018061242564708) (lf 1515681) (lf 1515681)) (node (lf 1515703) (lf 1144042956669141056) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 7453178234893030866952) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440941) (lf 891803992664358950) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 8633895976193365557292) (lf 2885984291) (lf 2885984291)) (node (lf 4362592289) (lf 1053967664244621408) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 5534689831825006821388) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8486484153190006341676) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1103483072902791176) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 7305586270103599759372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 837769595577647158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 100062001102902) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 137999044952090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 6272613642368306118676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9372062984415078187066) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 5460866824533992112136) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 747685506053357600) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 9150395794262824747036) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 9150548943038434689100) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 7231871349203642138632) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 882802290967740464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 9150422829054728552500) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1103473177566429196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676941) (lf 7305631306099873546252) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 900822189384204346) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 9150548930943806783542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 182524098199620) (lf 1130507971215212582) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121032761) (lf 8191246162823429537812) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136348821) (lf 117657073090646) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 116554675683392) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 5682263782215928414216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 6494019616045590200356) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 1053928081825726492) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1053958868151566420) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7453277314084833198088) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 882809987549134910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1035913685262712860) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 9150539922645040398388) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007083520195) (lf 1130494775867523092) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 765688909849247756) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 112159514787904) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 9371999931821271629878) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1130507971886301232) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 6494019608349008805910) (lf 1810621) (lf 1810621))) (node (node (lf 1237141) (lf 125351037239307) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651826838) (lf 126450683084864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745097) (lf 7231799291609604079624) (lf 1745097) (lf 1745097)) (node (lf 3162407) (lf 7010591501604692099110) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 1144000075715575836) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 1026940568519573594) (lf 140200551866543) (lf 140200551866543)) (node (lf 1603338648727093284) (lf 7305793433487435923464) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391829))) (node (node (node (lf 1187977) (lf 1116987274916986924) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 7379535399074901999670) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 1130512368188047382) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 126452897726528) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 9150548933142830039098) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 138001460871230) (lf 1679561) (lf 1679561)) (node (lf 991297) (lf 720660609754202138) (lf 991297) (lf 991297))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 7231844327605877866504) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 999890383721447462) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 8633913990591875072044) (lf 12013838499) (lf 12013838499)) (node (lf 4362477601) (lf 1144040757645852768) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1026915279751872556) (lf 12013887651) (lf 12013887651)) (node (lf 6644392003) (lf 9150639028225121796196) (lf 6644392003) (lf 6644392003)) (node (lf 135255433986214) (lf 7231790286609372577804) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 352267) (lf 954862082686615563) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 837769592691966006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646789) (lf 1130493676758532122) (lf 1646789) (lf 1646789)) (node (lf 2040053) (lf 909804097925365772) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 136347495432199) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 9150566947541339553850) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1130514570432561222) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 1144042957541720170) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 981894676372734024) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 6272631650169745866760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 828755796904312874) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 9371972904725949218860) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1130512367248523272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1126029664987136170) (lf 6789095450437302304780) (lf 1126029664987136170) (lf 1126029664987136170))) (node (node (lf 112710479126669) (lf 981884780365135883) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1144014369366474806) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 1130514567882424352) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130775) (lf 8191093040436098662420) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 981901276059746388) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 1117002666804314176) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647172) (lf 6124949611188743929864) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635340) (lf 8633895967397272535068) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224227824150620029082) (lf 1144026463994642508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612367) (lf 6494019600652427411464) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 8191210153817619808312) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 9060483083) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 98962489475124) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167501956) (lf 1130507969470382092) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833839) (lf 738667311682322444) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647179) (lf 1026922978950807610) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 9371927874227233570870) (lf 3288719399) (lf 3288719399)) (node (lf 14832738507) (lf 137999850209318) (lf 14832738507) (lf 14832738507)) (node (lf 2056427) (lf 81371243282452) (lf 2056427) (lf 2056427))) (node (node (lf 10256777031044682629126) (lf 119855827910746) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091763) (lf 1144030862041055296) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430036119) (lf 7305577260705321746440) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 765702103586127908) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939724) (lf 9371864809538799108124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956063) (lf 9150639019429028773972) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 7305739390291907379208) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 999903577860980798) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 837764098019508268) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9371927873127721943092) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 1103490770289606676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023669) (lf 7305739392490930634764) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 117653516058635) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 981886979388473402) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 138000521347120) (lf 7449731143) (lf 7449731143)) (node (lf 8523604031) (lf 8191210135125922136086) (lf 8523604031) (lf 8523604031))) (node (node (lf 1237129) (lf 136347495694347) (lf 1237129) (lf 1237129)) (node (lf 66524816023607) (lf 1053967664244621376) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 9150638988642703196188) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139650796011694) (lf 9371972930014716657754) (lf 139650796011694) (lf 139650796011694)) (node (lf 1099008066820014244) (lf 7453376393276635529224) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1144008871808335916) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1103463281693196296) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 666609717644263436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 98965375418420) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 9150422830154240180278) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50032947060803) (lf 1130504671874973722) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 139647037456448) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1144016568389992506) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 138001997742150) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 7305766421785276301338) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 8633850931400998748188) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 1053952271081799752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 7305649318299359805448) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 7305793452179133595690) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9372062976718496792620) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 134699302060040) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941739) (lf 7453178237092054122508) (lf 1941739) (lf 1941739))) (node (node (lf 112711552966797) (lf 1035927979182309430) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 9371864823832450269238) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1130507971080994852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783927) (lf 7305739396888977145876) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147990677) (lf 1117009264881107028) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 1026932871938015296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 7231754255613330292744) (lf 14295916741) (lf 14295916741)) (node (lf 3293455) (lf 855771897110446112) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638235) (lf 8043618171436002656284) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 9150639015030982262860) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790286) (lf 7305676339897124077576) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309887) (lf 882806689014251576) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 85770967187484) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 1116991671687970868) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 1130525561656688652) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538449985582) (lf 747674510937079820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1144014369366736950) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1130511270018580522) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056413) (lf 8191048005539336503318) (lf 2056413) (lf 2056413))) (node (node (lf 12282159251) (lf 1053962168901124186) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 1117010363385823296) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150857) (lf 666607519023661064) (lf 14430150857) (lf 14430150857)) (node (lf 3440925) (lf 7305766427282834440228) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 1035945568885276758) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442787) (lf 828737105609293832) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 891820485741428804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 918828887084204043) (lf 1122313) (lf 1122313)) (node (lf 58827026554915) (lf 1144013269855109172) (lf 58827026554915) (lf 58827026554915)) (node (lf 8486466157489704943750) (lf 1130488178931875862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 7453340366678639755276) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 119856096297024) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430800) (lf 1053944574500143162) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1827023) (lf 1130514569493037112) (lf 1827023) (lf 1827023)) (node (lf 140204511772862) (lf 8191246163922941165590) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1220745) (lf 1035953267681312868) (lf 1220745) (lf 1220745)) (node (lf 12416639157) (lf 1117019159478976576) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 6789095448238279049224) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260715) (lf 882796793409601574) (lf 3260715) (lf 3260715))) (node (node (lf 10805805200) (lf 8633886968994110799916) (lf 10805805200) (lf 10805805200)) (node (lf 4362592313) (lf 9371999951612480929882) (lf 4362592313) (lf 4362592313)) (node (lf 61029942616103) (lf 8191264170624869285896) (lf 61029942616103) (lf 61029942616103)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 954857685445673004) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 6272568601973985820684) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 1144013269854748683) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 954863182198341686) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1130514567479771162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1053952271081603083) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 9150620990736868098106) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 138003608305758) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 7305649331493499338784) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 7822230220953321111580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 8634112164368642523208) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 891806192090267690) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 819754094670823476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 1103464381473275916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941733) (lf 6493974566855176880140) (lf 1941733) (lf 1941733))) (node (node (lf 7527046286980976582794) (lf 1144014370239397942) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 8043744286519220420662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478159274122) (lf 1130496976098770982) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372063017957162926262) (lf 8191237155624174780436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295670933) (lf 981902375839809622) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 1144026463994478656) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 630578721601978376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 891800694129475616) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 963856087936139292) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 9150566961834990714964) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 6789194527430081380360) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 909828286778523704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 85768349646859) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 8633995059783214399540) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 1130488178797658132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1933488) (lf 7453250294686092181516) (lf 1933488) (lf 1933488))) (node (node (lf 1695889) (lf 109960491499584) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 9150620988537844842550) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 134701583761450) (lf 14832738445) (lf 14832738445)) (node (lf 2007229) (lf 6493992586751244533782) (lf 2007229) (lf 2007229))) (node (node (lf 963870385950048390) (lf 1144034160575987723) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1117012562409111616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761481) (lf 6272568599774962565128) (lf 1761481) (lf 1761481)) (node (lf 3244321) (lf 7010528451209908797478) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 1026906483659112476) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 9150621006130030886998) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727339076) (lf 8191210127429340741640) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490125) (lf 909835983762571334) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188989884648439812) (lf 1053936877918584843) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 102816082665643) (lf 9150620987438333214772) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 1130507970141470742) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 7453367388276404027404) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 9328918592) (lf 11879456909) (lf 11879456909)) (node (lf 1450157) (lf 9150503897146556252218) (lf 1450157) (lf 1450157)) (node (lf 13893214409) (lf 1130514569895690302) (lf 13893214409) (lf 13893214409)) (node (lf 1040481) (lf 7010483408616565243930) (lf 1040481) (lf 1040481))) (node (node (lf 828750302433935496) (lf 1144039658134208523) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 1144050653250650176) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 8191047997842755108872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 891803993067012134) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 35737953509409) (lf 1117018059967332448) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1053936877919010860) (lf 15369347237) (lf 15369347237)) (node (lf 42336097181763) (lf 1130504670667014152) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545428901930) (lf 675616916899020812) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 100064618348598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 1026920777310011446) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 1130494776672829472) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 7010483405318030360596) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1035940073810214988) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 954873077803057216) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 5534653800828964536328) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 7305676353091263610912) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 9371756723147742019612) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9150566957436944203852) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 7305658325498614562824) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 7453376415266868084784) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 918833285130879028) (lf 12282355879) (lf 12282355879)) (node (lf 7822338331541218279556) (lf 1130494775330652172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 963872580610506763) (lf 385041) (lf 385041)) (node (lf 8707709974640019669132) (lf 9371909859828724056118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 182524098199564) (lf 1130512369261789222) (lf 182524098199564) (lf 182524098199564)) (node (lf 1693419988264484920) (lf 891794097059708948) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 117110136283269) (lf 1035945568885194763) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 1026937269984591936) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 5903624711100845686792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 7010528450110397169700) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 1116978477548437532) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 1117009263874277460) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 792708308187611144) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 8191246185913173721150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 1035913685531148316) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 8486466143189543338036) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486189767) (lf 1130496974890811412) (lf 127007486189767) (lf 127007486189767)) (node (lf 811091) (lf 7305703363693911605260) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 116557292929088) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 9372062982216054931510) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1130512369932877872) (lf 5302214727) (lf 5302214727)) (node (lf 1126034063100707004) (lf 7010528442413815775254) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10805764233) (lf 126452897726560) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 128649974775872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 7305586267904576503816) (lf 2040021) (lf 2040021)) (node (lf 3211559) (lf 7305739406784581795878) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 8634103132980131954716) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 1035947767908532314) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469)) (lf 3424597))) (node (node (node (lf 1646729) (lf 1144008871808172043) (lf 1646729) (lf 1646729)) (node (lf 102816082649251) (lf 7527109351664846848054) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 1130514567211335702) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 891789699013197836) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 126450682822667) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 9371909862027747311674) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 1103490773510832196) (lf 13758963857) (lf 13758963857)) (node (lf 794689) (lf 7305649328194964455450) (lf 794689) (lf 794689))) (node (node (lf 50031738740763) (lf 1144040757645852683) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9371900862525073948744) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 7305631303900850290696) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211569) (lf 7305703380186586021930) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 900814488306450476) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1117021358502264928) (lf 1597507) (lf 1597507)) (node (lf 135255434215622) (lf 6272559594774731063308) (lf 135255434215622) (lf 135255434215622)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1035922479140831276) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 9371999957110039068772) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 7305577262904345001996) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 981883683873701940) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 8412553067204515938358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646729) (lf 1130494776270176282) (lf 1646729) (lf 1646729)) (node (lf 2007269) (lf 999876090070286348) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 136348502523968) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 9371927876426256826426) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 1130525565549002822) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 765696606027989018) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 1144050654123114616) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 8486484168583169130568) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 6493992579054663139336) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 7305766430581369323562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 1103492968507588616) (lf 125907571876035) (lf 125907571876035)) (node (lf 1126029664986939562) (lf 7010456379322219577356) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 112711552868493) (lf 100062001020939) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 9371846809433940754486) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416439491) (lf 137999447605280) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 116557293027412) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112755220) (lf 1144024264971190336) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922681647124) (lf 6272523563778688778248) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211535) (lf 792721502327144480) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 9150404801462079504412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150619963546) (lf 9150611993433217990732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579599) (lf 6789167505832317108232) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162431) (lf 855785091249979448) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 1026919677798383668) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 1103490769752735756) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 7305658327697637818380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385055) (lf 1035930178205564986) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1026920777310273590) (lf 4228259887) (lf 4228259887)) (node (lf 15906480331) (lf 137999850258470) (lf 15906480331) (lf 15906480331)) (node (lf 2056411) (lf 5903651740395191353366) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044238822162438) (lf 119853210615819) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 117654187327552) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 7453151213295266594824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 7010555471708161441828) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 8412670146501176623132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638576148527) (lf 8486484176279750525014) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 7453313342881852227592) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 999903578263633982) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 94562295316487) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 1026919677798645812) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 1130514567077117972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 7453313345080875483148) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 117657073008704) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 102261024358458) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1130507972423172152) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 855766399552307222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1515671) (lf 136348770959456) (lf 1515671) (lf 1515671)) (node (lf 66524816023605) (lf 1117018059967332416) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275530) (lf 6125012661583527231496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 8191210143922015158310) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884652048) (lf 9371999917527620468764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196298414) (lf 8634112174264247173210) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (lf 3408215)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 918828888426643500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 1103464381204840456) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 666609718046916620) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 1116991672695062580) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1130507970409906202) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 675621314945531924) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 139646432968715) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9150611983537613340730) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130525565817438282) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 8191210137324945391642) (lf 3514795) (lf 3514795))) (node (node (lf 837755303000948874) (lf 9150359765465805717532) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105016045559987) (lf 1117002666804510792) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832803997) (lf 7453223270889304653832) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 882798992432857130) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 819754092523339828) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377215173) (lf 137997836992520) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726117) (lf 8191048000041778364428) (lf 15906726117) (lf 15906726117))) (node (node (lf 6346382602072256233604) (lf 1053942377691824182) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 954863183003811894) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 1130514568150859812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781975) (lf 828743702276407316) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 1117009265149542484) (lf 14295474325) (lf 14295474325)) (node (lf 9002839869819446395028) (lf 1035940071326974016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804037) (lf 7305541231908302716936) (lf 14832804037) (lf 14832804037)) (node (lf 3326223) (lf 7305793446681575456800) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 9371783744745506291740) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 9371999943915899535436) (lf 12685107373) (lf 12685107373)) (node (lf 139652943757518) (lf 7453250292487068925960) (lf 139652943757518) (lf 139652943757518)) (node (lf 3350935) (lf 7453376419664914595896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 85766202163211) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1144013269854847028) (lf 12416508041) (lf 12416508041)) (node (lf 56630151028807) (lf 134699570495500) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503584176538181550126) (lf 6789167508031340363788) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 1144016568994218042) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 1130512369530224682) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056381) (lf 7305631311597431685142) (lf 2056381) (lf 2056381))) (node (node (lf 14429642899) (lf 1117012563415990362) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322663) (lf 1144031961552699456) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868629) (lf 5682272789415183171592) (lf 16711868629) (lf 16711868629)) (node (lf 3490077) (lf 855774096133701668) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 9150548916650155622428) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 1117010363385905238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8634112179769926238370) (lf 7231979435594699227144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375437) (lf 909834883848290372) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188959098322862084) (lf 981879286095626284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8634103146174271488052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 8191210129628363997196) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 6442975239) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1116994970222854202) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 134702523285560) (lf 13893198023) (lf 13893198023)) (node (lf 1148555360443547838) (lf 891795196571336726) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1515669) (lf 1053967664244621323) (lf 1515669) (lf 1515669)) (node (lf 12416639157) (lf 1144040757645852736) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 7010456377123196321800) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 7453376409769309945894) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 9372063002007264231514) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 909801898499457032) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1130494775062216712) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217707533) (lf 1144013270727770164) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 963870381587300406) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1130525562596212762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 7231817312605183361044) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9371981919621785370682) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 138003608354910) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 738678306798600224) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 810733701276532764) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 9150539935839179931724) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 6789149491433807593480) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227961) (lf 8191264189316566958122) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 837768491032854580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 1130488178260787212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941709) (lf 7010483400919983849484) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980775231620) (lf 102258876825611) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 963870382258569270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1130500274633703462) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 882786897804951572) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 117656804655190) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 963886874261880896) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 630578722004631560) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 7010510435711887654948) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 85768349941788) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9371927890719907987540) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 7231916385199915925512) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 101162452582456) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 1026906486007955484) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 9150503893848021368884) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768226848774) (lf 1130491477332590612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 8191120057635816423436) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 112159246352448) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 9371981917422762115126) (lf 11879702699) (lf 11879702699)) (node (lf 15906480269) (lf 138000118644778) (lf 15906480269) (lf 15906480269)) (node (lf 1941725) (lf 7305658333195195957270) (lf 1941725) (lf 1941725))) (node (node (lf 10805764245) (lf 1144034161448697946) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925142) (lf 1144034160575987776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040023) (lf 6789077433839769534472) (lf 2040023) (lf 2040023)) (node (lf 3277089) (lf 7305676356389798494246) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 1053928081825988636) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 9371981935014948159574) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339044) (lf 855758702970912776) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539277) (lf 108859033976902) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1188989885118226438) (lf 1053936880133685292) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129204361732267) (lf 9150639001836842729524) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 1103489670912180246) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 882782499758440460) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 125353386082368) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 9150539925943575281722) (lf 11879686289) (lf 11879686289)) (node (lf 1695949) (lf 1130525565012131902) (lf 1695949) (lf 1695949)) (node (lf 1040449) (lf 7231844337501482516506) (lf 1040449) (lf 1040449))) (node (node (lf 1269787) (lf 1053968765970890854) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 918844281589432392) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 6125039683181291503624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506477) (lf 909818391173873702) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 9371765739143089799212) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 1144039658134208608) (lf 4362543153) (lf 4362543153)) (node (lf 108203214755541699262988326) (lf 5903624713299868942348) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1116987273641721900) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1103486371437723656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 675616917301673996) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 100059853537291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 1035927976698970166) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 1130496975696117792) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986667575) (lf 7231844334202947633172) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 1053954470104891403) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 109957605818432) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7453250305681208459296) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1026932871938179148) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 7453232278088559411208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 891809490625151024) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 954862082686713908) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 1130496974353940492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 720652913172807692) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 981886979388424203) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 8486484158687564480566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495237412451287052) (lf 1130514568285077542) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130745) (lf 891794097462362132) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822230220957683957892) (lf 1117010364661170262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 1035944469373550656) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 6124985639985762959368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 7231889378995314442276) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 1144000075715313692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244527) (lf 1144030862041153620) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772459235) (lf 792708308590264328) (lf 15772459235) (lf 15772459235)) (node (lf 3457353) (lf 891817186803892286) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 1116978478555529244) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 8634040095779488186420) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 1103486372243030036) (lf 127008023060679) (lf 127008023060679)) (node (lf 811059) (lf 7453277316283856453644) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 116553870213131) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 900822184887844922) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1130514568956166192) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 7010591492808599076886) (lf 2089087) (lf 2089087))) (node (node (lf 12416458903) (lf 126450683084811) (lf 12416458903) (lf 12416458903)) (node (lf 1515577) (lf 136347495694400) (lf 1515577) (lf 1515577)) (node (lf 2040009) (lf 7453160220494521352200) (lf 2040009) (lf 2040009)) (node (lf 3227943) (lf 828753597881057318) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 1117012562409160794) (lf 105015844192430) (lf 105015844192430)) (node (lf 1099008066820260036) (lf 8191237149027105013768) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473749))) (node (node (node (lf 1138699) (lf 1144008872681259052) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 7822257256844736544822) (lf 129204361715875) (lf 129204361715875)) (node (lf 1646791) (lf 1130525562327777302) (lf 1646791) (lf 1646791)) (node (lf 1859763) (lf 891789699415851020) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 126453166161984) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8412697184591615311930) (lf 3959857203) (lf 3959857203)) (node (lf 1679505) (lf 1130525565414785092) (lf 1679505) (lf 1679505)) (node (lf 3162371) (lf 7010510430214329516058) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1144040758518464614) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2039993) (lf 8043744296414825070664) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675162) (lf 8191075019440519381000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244337) (lf 7453277332776530870314) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 918828887084367916) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1144042956669141088) (lf 4765294659) (lf 4765294659)) (node (lf 135255434215590) (lf 6493920523659648335884) (lf 135255434215590) (lf 135255434215590)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1053936877918748716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 9150639029324633423974) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 981883680853491723) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 8486340043499488362550) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 999876090472939532) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 136347495432203) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1053944574500405306) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 134703462809670) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 765696606430642202) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 774704902110019612) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 9371927884122838220872) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 6789140484234552836104) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 7453340383171314171946) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 9150638997438796218412) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 1130514566271811592) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224435015574619766954) (lf 7231817308207136849932) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 95118293049477) (lf 100064887046198) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 918834385984782390) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 1130494776941264932) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114783975) (lf 747678908983590932) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626131) (lf 116554675683339) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 954875276826345536) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 6493884492663606050824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 7305739403486046912544) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 9371765730346996776988) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224218816401005428890) (lf 9371972922318135263308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610177982670) (lf 7010528434717234380808) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244351) (lf 7305793459875714990136) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 810733698323546123) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1035926877187342388) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 1130512367516958732) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503584176538450182190) (lf 7453232280287582666764) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 647199) (lf 1053944576446644282) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1053942375477149750) (lf 7449485359) (lf 7449485359)) (node (lf 13758980237) (lf 1130500274902138922) (lf 13758980237) (lf 13758980237)) (node (lf 2056379) (lf 7010456384819777716246) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044239291965446) (lf 1035947770123173978) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 1026938369496236096) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8191020976244990836744) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277083) (lf 7453277329477995986980) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 8486457122796149047324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148511) (lf 9150566962934502342742) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 8191183105831576469512) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 104460987465790) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 94562295316491) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 1053941275965521972) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 1103503964429336596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007267) (lf 828739304229896204) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 119855827861568) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 1026922976333267002) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695947) (lf 1103489673193881656) (lf 1695947) (lf 1695947)) (node (lf 140204310257855) (lf 7305793441184017317910) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458901) (lf 139647037456480) (lf 12416458901) (lf 12416458901)) (node (lf 1405158271937331252) (lf 1144039658134208576) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1558297154224275482) (lf 6272586614173472079880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 855775195645329446) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 9372062967922403770396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356228145) (lf 9150621008329054142554) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731273482311) (lf 891787499989942280) (lf 57731273482311) (lf 57731273482311)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 9150503889449974857772) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 1130485978969063432) (lf 14161600707) (lf 14161600707)) (node (lf 1621361843598311496) (lf 5682272791614206427148) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1155085) (lf 1116991672963498036) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 900819985864589366) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1130511268944838682) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 139647305891904) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 9371972912422530613306) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 138002266128458) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 7305793443383040573466) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 9371720694350722990108) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105016045559979) (lf 1144024264971386952) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 738665112659066888) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 7453376411968333201450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 7527091336166825705524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 1103463281961631756) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 693631315811188748) (lf 15906726093) (lf 15906726093))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 9150539923744552026166) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226456714) (lf 134701181108260) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16577781943) (lf 7231979442191768993812) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 1144030862041055243) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 1053954470104891456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 7453115184498247565320) (lf 14832803989) (lf 14832803989)) (node (lf 3178773) (lf 882793494874718240) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 918820090991345692) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 9372062994310682837068) (lf 12685107357) (lf 12685107357)) (node (lf 1144036915530088654) (lf 8191120055436793167880) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 891813888269008952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 85771235622940) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 8633977045384704884788) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 137998105427980) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 7010528436916257636364) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187975) (lf 1144016568389681163) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 9371972910223507357750) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 1130514568553513002) (lf 14832738501) (lf 14832738501)) (node (lf 2007277) (lf 720658410730946582) (lf 2007277) (lf 2007277))) (node (node (lf 14429905047) (lf 1117012563684425818) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 119853210615872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761493) (lf 5903633718300100444168) (lf 1761493) (lf 1761493)) (node (lf 3522845) (lf 8191237164420267802660) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 8486484144393913319452) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 1144031961552781398) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 7305766411889671651336) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 107759522349124) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9740205138888510980100) (lf 94564442800139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 9150611980239078457396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 1130496975025029142) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023651) (lf 855760901994168332) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 9060483136) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1144016568389730362) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 1130511271360757822) (lf 14966972619) (lf 14966972619)) (node (lf 140204511576254) (lf 6125039693076896153626) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1319049) (lf 1117018060974129252) (lf 1319049) (lf 1319049)) (node (lf 136901614297269) (lf 1117021358502264896) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439179) (lf 7305604282303086018568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375405) (lf 8191246172719034187814) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 819749694476828716) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 1035953265466703968) (lf 4362592305) (lf 4362592305)) (node (lf 56631493189671) (lf 74774173515784) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 9150548925446248644652) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 1130496974085505032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 7010438364923710062604) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 837769590141796359) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 981884780365217846) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 137999044902938) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800631) (lf 7305604288900155785236) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 112156629106699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 9371999934020294885434) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 16845226088) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 7305658338692754096160) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 8633886960198017777692) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 963882476886474828) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 7010510420318724866056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 7305793455477668479024) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 837768493180338228) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 1130491476795719692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941677) (lf 7231844329804901122060) (lf 1941677) (lf 1941677))) (node (node (lf 139275) (lf 102263910039610) (lf 139275) (lf 139275)) (node (lf 8707655931444491223180) (lf 8486466144289054965814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1130504672680280102) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147449) (lf 7453376399873705295892) (lf 8121147449) (lf 8121147449))) (node (node (lf 117108525670533) (lf 117654187327499) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930775) (lf 981901273039798336) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 5534689829625983565832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7305658340891777351716) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 1026906483658850332) (lf 103914654638221) (lf 103914654638221)) (node (lf 851282596235411612) (lf 1026937269984690260) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 7181475939) (lf 7305703361494888349704) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7305793463174249873470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 1026906486276390940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 954862083492184116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 1103473178103300116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 765688909446594572) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 112155286831115) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150639002936354357302) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 138000118693930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941693) (lf 747680008495218710) (lf 1941693) (lf 1941693))) (node (node (lf 10134659209) (lf 125353386082400) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 125351037239360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852233) (lf 7010438362724686807048) (lf 16711852233) (lf 16711852233)) (node (lf 3195173) (lf 765703203500408870) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1116978477548699676) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 9150639020528540401750) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603336999258325028) (lf 855758703373565960) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 111058057232458) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122437) (lf 1116987274648551468) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 9371999930721760002100) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477237857281687620) (lf 1103490770423824406) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2056403) (lf 7453376395475658784780) (lf 2056403) (lf 2056403))) (node (node (lf 10805715081) (lf 125351036977163) (lf 10805715081) (lf 10805715081)) (node (lf 1450129) (lf 9371900854828492554298) (lf 1450129) (lf 1450129)) (node (lf 1695945) (lf 138001460822078) (lf 1695945) (lf 1695945)) (node (lf 991329) (lf 7305631313796454940698) (lf 991329) (lf 991329))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515701) (lf 9150503904843137646664) (lf 1515701) (lf 1515701)) (node (lf 122610245001371) (lf 6789122469836043321352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 909818391576526886) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 837764092986343468) (lf 11476967587) (lf 11476967587)) (node (lf 4362543137) (lf 1117019159478976608) (lf 4362543137) (lf 4362543137)) (node (lf 127008828350631) (lf 6051198665889813790732) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1144008871808598060) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1130507969201946632) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 6125012663782550487052) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136398098442) (lf 100064886784054) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1053942375476887606) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1130500274231050272) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114800375) (lf 7305631310497920057364) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981046450943836164) (lf 1117004865827602439) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869924) (lf 1026930672914726976) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 5903588682303826657288) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 765699904562872352) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 819740898383806492) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 1053954470105055308) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658223678075989245982) (lf 747672311913824264) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473723) (lf 7305766438277950718008) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 963869282075672628) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 1130500272888872972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 6272631652368769122316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 981886982677020730) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 8634058111277509328950) (lf 1433647) (lf 1433647)) (node (lf 182524098150412) (lf 1130525563401519142) (lf 182524098150412) (lf 182524098150412)) (node (lf 136905708437688) (lf 909808495569223700) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1144031961552699403) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1053958868151468096) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 6789068426640514777096) (lf 14967038151) (lf 14967038151)) (node (lf 3326231) (lf 7305676355290286866468) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 8633995046589074866204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 7010591485112017682440) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 891817187206545470) (lf 3490121) (lf 3490121)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 9150548929844295155764) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023044291) (lf 1130507970007253012) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 792710507210866700) (lf 679987) (lf 679987))) (node (node (lf 927837190414745734) (lf 116557561364544) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226791) (lf 954865381221597242) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1130525564072607792) (lf 7449731147) (lf 7449731147)) (node (lf 8523735135) (lf 7305739397988488773654) (lf 8523735135) (lf 8523735135))) (node (node (lf 1319063) (lf 128649974775819) (lf 1319063) (lf 1319063)) (node (lf 35737953558581) (lf 139646433230912) (lf 35737953558581) (lf 35737953558581)) (node (lf 136353804878024) (lf 8191029983444245594120) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260711) (lf 828753598283710502) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 8634112140179386712092) (lf 53328528777233) (lf 53328528777233)) (node (lf 139650796044470) (lf 1144034160576036954) (lf 139650796044470) (lf 139650796044470)) (node (lf 1099008066820260004) (lf 882780300735184904) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133))) (node (node (node (lf 106507) (lf 98965106720820) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 7896044233139708969014) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 137998776516630) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 128651921014848) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 8486484160886587736122) (lf 3959873587) (lf 3959873587)) (node (lf 1646737) (lf 134703328591940) (lf 1646737) (lf 1646737)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1117021358502264843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 963880277863219272) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 720650714149552136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260721) (lf 792726999885283370) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 954857684640202796) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 1144050653250650208) (lf 5033730115) (lf 5033730115)) (node (lf 127008761233574) (lf 6789068428839538032652) (lf 127008761233574) (lf 127008761233574)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p32274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d436086c90d862b648a18c83228e0dac8a251478d9a199433c86750d821b243618329228b29dc2ef820b1809450e1dc86790cda1b04361837106a6322c1218c8907ce2dc28a0c6c10d8644fa89cc6c10d8644e489fc3c907762dc289cd071077244dc1df9138a27b41c433c866d0d8644ea89cd0710cf219b4361913922770d5454f5139a0e244dc3618a9f0d860dcc3788b6ea26f19e433686c10d862b641aa837316e2302637c8c08860b0e1c1c4830505fe0bf41328045a26e4294022472f84aa094c644828f190501161468c8d183e44e4621907118e603bc87981a91942072c0d68c5f00ba050439a873b10762074397875f226a41d40228cb9048e32aa89cc293052232ac1288cd8a26f42946469139194242bc62180e3226d44e60749137a266016c036870f0e2220ec41e87590e6241d465c913518860a4c1488cab0486336289ac0890d8a1b1c0d68c5f023a065c0c841ad81121b1436381aca267022436286c7006e00e46218c5f035b042c0d68192a2630b6484f4ffb8e6220f43884c81990e18546494c559ff63042629c6c50d823fca61bcc3718a630c40cc8c3498a7067c0cd8c52986f3154640819d186d444e0bc82fd222544be41d8764a25b1be4505512b8d8a1b0c66790191999311e36286c3095e311c25a8037013544a60f985f10469449e02f9075046617c4666512590621d72891c14118dd44863a9911f90621c4a88ec05f2215446e02e80cb2192052288cc6c50d8214d429b85af197d1bfe37f91178ef20baa88ac2c705d5444e18f904f070d444642087989a1317ac2f88d08988f1b14361808d203212bc2638c46a21f2dbc3788b70a21b09bc3b390d105cd442e01c806ca21328a437a8a06a20f03b486c5105997a17c46815103907a1c72880c6c50d86321464985f12032324287fc5e91985421633090850ff12fae36f8beaa1fb20f43b350c7a18e1d7287dc05f21c9437627890dca1f307240cd90f78196026c87ac72310761c6a879c087009202b2878c6cd0d96056c0ab81c0a103139c84050ef89be138c681470b8eb21d8437f870b0e1e1ee486047058e0a43b639380caa1d7032c39187270dfe1c1438787b52183430403850e990621ed2873c1ed051543960f98230a103021c36286c32101438e200853708ad33862f58ce0a1bb1b1436090dca1c31b1c36090b2a1bf00b41454c9fa15e327a86ec5470b5d436e33a866d0bf9336e66e901919b541c60449070a1b3032c39186ff0ef20b9a86bd0191a09435602e80eb01961c8c39386ff0e0a1c3c39c90d380da000c0a050d1907a1dea867c08d219b139c06f50c5a18a032a865c8310e71432639c90c790621c9a862c729201e0502861c70b0f0143060038452a17f02040418c868f27017418e836702821e4c85ec83b0e6942ee02e803b01d242e603680cb20db41b43874747903a1d1a85bc6c70d8607f414550b588f210f2859c2dd07c142268448758a16307440a050af8352426a856c83b0eb142ae41e87428f6320ec3d850a98196429e3a1883d0e49429684f90a38d8e1b04850c2d907c1427e3648652a13b0b7c1f0509b8d8e1b1484cc0890321425e36386c107bd425637f870f00d9424e36390918d820f82847c73b103a1d7a846c14100da422e39a908990761c3a843c83d0e6142164208824a1071b1c3619079811641e2840c4c7095d40260469008a0ff1cf40f9822f20fb1c2c3b0480f907e203a83dc76101961c2c39550718d8e1b14838507985ba0a1a83bc08920e141d60f9822ea0e715042d75071821a0652837c2e501961de4836c83b0e4541ae36286c309c21374834cd0b20323442833c0d107c141961288652a0c71b1c362906181120652827d04f0f31417e0ff82010d01417603d825ea0b7053c1ab4785907e1e1282ac68920a9416607f81eaa0af1a642278538a0ab0c1c195505383f200ca828c3af025641423c7c8410f1d4146341830906f60caa827c8410f054136343830902660caa825c5070a4941262c386da905320a433050478e961f6e41b87da8fd31fa44208748a08b1b0434f86eaa0871a7c820c6830d7d40fe3f787f70f4140f63eb903b90821fa281cc567206f19843f58837105140d629c90338fae1f8e42087e2a063046c292502f8d8e0e8c1d28315050940b6190870d8f161c343ef8524a05740a43404787906e1e1a814c02d005e1732813c2dd0505409616d8284a04714142915021803600bc21d501f8746405404581f705ba0a1280ec1f7054a0a0a80dc5470a8a045a80cc08d09da1034259501785ce1d6441d8778874f1b1c1d683a6a02b1b1c1d347a590761e92809c06908ca1ab423150118f6e403e40e873aa01b0eac184832883f7035c06d803283f307e40fd8680a01701a42768462a01313bc25950078d3e1a8c2d4500589d6169a801cbff0d522f32800c0cf03d53ffe50583ad15dd3ff636086c30d8e2c5a7fdcc270ac630a27fcc689043e178a7f8c08d080e3fc27fbc4e91feb01a423c840508c93fce27585aa9fe3130427384aa9fdf13a423f8462842b089c10a80329fdb18f433b86691fd7163c1da86da9fd3163c36d4fe783fa0a0a7f2c8350ff720fc3fd4fe3891a15a27f0c115031d3f7e288851300653f7617f83bb07093f167e28fbb0be23d927edc1fd05b609027ecc5950a12159223bc44f08ed) (ReplayFast.packedGroup 6 0x45ce16583810022004c0c1849104e145c623990eb80b643aa8b7d0191a1943be8778d0b09b634428b6c723019545ae8408cf2a2d30fb41c089f6a2cf45141628cc8a2cb07cc83d5163a03233c289ed13d05a20b4c65c513d998a0b3c67c4ae3a27a2b8a86bd0d71a19458614682e6907f1c3c41f515f8bfa11a28aec6c50d82332466786e50ac62fa2869c5f121a5456e372838107e20f3a8acc615160141ee83d823097d718545f551578c2a332241fc46508da01c2413c83f104e19828aac2f3050d1cc64188730a27b1b1436086c7227a0eec1e08b0495c71b1436086c7152e2d541e48ae2a29f016c8a7515380b601d28a8c16d0381453e01d806ca29b335c85b8cb0a297020c03f8085187a45268408ccea28f016c84a514585960b0466c51438c2a34328a0c2d319ad44fe1f682eaa1a711c4229508d80b6434c3fa8761045e003c002908ca1a7016c38b873d21a541ae272906aa18f431c119513d8d8a1b043638ac3077e2a0289dc81d0f51425684a872295d7336419f8c7086070c0c575476d8fea1db285bc1f7216d44e616a8cb28f771eb43dd5137810e1b0c36382a3050d43d687a80caa26b1c9406550a78702032c853817ca267041c0828c8520e231b2890c08b0f31441e2128214a16f1b0c363808b053e0a2284bd12103c541b602d80e3013201bc7fed11f0e3d3fee0848140953f0e041364a298dee2e3a4fcc5090b2a159a4f8c08304d9278e33a866d09d217ea4c1c2d5051521d637a8a488f331b0c36387988f3720fc3cd475380b603a40e581e30282432c3a947d993721be44f1479983fa0b6c14547098fea1c223c8c0cb20da01ba3b2c6fb17f91c7639580ca867732348388c72860b20fc3ec426f85fa0c820c8c2fd070d01160228265214a260c838830518e609bc65081cb00ba33643c886cd0d961b1436186c7032a0644016802f0216071c19d8cc919f21c7426c84df096633ca38ec2c10106441a19dd07118e6072c076805d0d8a1b0c363872f051602ac06e82bf095e33e4679808509be4362137c791060a41c466c86c50d861b1c0ca8191215e00b408581971886317c03f80e7007e026438e871b107a20ec3bd876504de0a2c15f82e684df310c03f8cd90d9a199433c866d0d921b0c66482b9058209bc50381f303e232e4655824506aa339419589f106be27aa182d071060a1e643c886cd0cf219b4364835b06aa08ec85b8245056a21d2182c7910d9a19e433686c910ea0c0c1ad8355047642dc19d43038d861b1c18283031ff91e6636186c70f31260e13290a5191a326464486c50d821b0c1f78b710dca3fcc64a48758d821b0c36389f914520efc5034799860a2baa3c8c6cd0d921b0c0458087057221d23acc37106a51cc63ae822e8677091415a4265808a0992182c6c10d8644fc36086c315b20efc54f426584ca1b0436186f505e628a2132c6c305e6281a022c04504c90c0e1e08a8884cb3ff436186c70dea2baa022d0a5008906b617e831e808b0cec1828c8d20e244dc0228cd9035a093c65586f5228d06b6182833b191a41c489b86f52279011619d8305191a41c4639828d0e5e332413283030f3221043c1828f0522310c0d68c5f020a011417e831f06ba44f41f990af19410cee18283030f3a20dc3c8879910821e0c146833305fe1d64838909718e61cbc6648265130632e47fd8ce506761cc27fdc245049232ac1478cd893070ccc84b828d0e5e3324041907118e60ce46728983051e0a4c66c8c4304aa307c8388c7301121b1436186c7032a42bc0178ca1039642ec26c84b3164333cc26f8cf88e5f022436186c70e5d260e6728089051a1b0c3638cab063e094c1278c1f19b2260c6218291199207dc144498381d644cc8388c73035a317c082911d1ff644d2398d0710666425c639805d01120a34332866d0d861b1c65c834106ba260c655824703ea090c60f82890d7e33648998cc901d60a440368c430e2206b441e8c5f0e62041489a835f06c22dba4c1d0630cf21b34332835d04120ca419990970cda1b0c0858c5f063a29241b186bf14e91d6619983050d821b1c1ef8c8c860b1b04361913f06091cbe14486ff805a418a182c6ff077219e433686c313060efc182872f20e244ea397c28d0d861b1c643872f01161d624c1c6ff07720a3436086c30d8e260c89b9071190e1cbc3acc1ed05110c1636086c322920dcc88743038cf219b4361830507721bfc1c5830305fe0bf43979071226e0efc3ac913d048a0d6c54f47598d9a199433c86c314922a7c1b583288e5f0a3436286c30d8e321c0458289050e007401881f703fa034406e82bf05aa12cc6418c8519123264649829500be08bc04284df186a1d8405887f5096a1f2424a83ff09a2323a37fc3b904ca44e48a09143077e4514590872f048a093c6088c851912016c07590750dfe1d62590d1450cf219b4361914b051a45148a6831b0cca19e433a866d0d921b0c6448291153e30d41a9804d046e08fc1148b690d7e325c2ee8b6f0c16120c590514d8cca19e433686c314922a7c10f835316c608fc5b486bf192e181c5b7514b84860d4c54f51458d9a199433c86750cda1b243618c83228e0ca48a48353047e1afc64b85df228a29b4538860714e945163619144a2931b0c54f51478cca19d436486c30bbe2a7c1b58a49228b082c5b151438cca)) (q (ReplayFast.packedGroup 6 0x122a3b4c5f120f50f4e3b4808103a60f4a3b4c0e323350f4e68a82cd0d861b1480c8d0509c6023402d80cb0e4620ec38d876919be420427383d318951da636186c520321da468a8d0509c60b3402d80cb0e4620ec387872710621ed46658cef85ae1caa665cd151a0a138c02d8cbf0be24302658c00700dd231e04f8d150d861b140bb90191a0a138c046808119a21e6465f82d10be232c48708cf503a6231a658c09f19a205dc0758cb105aa337a463c7690d861b1480c90eb1a091da636186c5203234142388ff119f905de04f8d15010219d433686c30d8e34340bb80e101d6038c66f8c4b2146021c67a883f19a218541c088c70ed20b5c06f84e91a0a17ec68985e916211da60758cdf01c6312c41f8cd10176345465f81f304e21da4418875d199617ac6894ccb8176016c8724c47997e345433a866d0d861b1c6828605186f17c4588483f85aa44da0bbc09f1a1a05dc245d0a519e905de04f8d1502ee44848ba8cd082ef027c68a84df0102074c02d82d301961c9441e8767197e05dc6688615070207cc1384177813e345426f808103a6016c16980cb02ee337c16991a482ef022c392883d0e021c8c41d871b013e020402d86c30d8e0b5489b82870516312c14681ed006e1cc404c848b02ee00521e9c291186d027e1e9809f107e0b5c84f4c37a3021cc204fc09f07a6311c6658cef01c645ac16c8c3699df0f4c04f8c471996023436286c301ba12cc20383fb057e41ac0ea808100b6032c39388310f6a44c4382805b231232e48698cee9997098c1dc82f105c1311e1e9883f89ce468a395c6c30d8a02342738101234212ca1f7c5ed1a2d027e36086c7013e0fbc890909d19910fbe04f870507a6023483581d501021b1436183ef0e56037415f82dd05aa12cc8c48cb919b2101c2f880eb234e33ba395c3ef07a61b14361808d0d8e20fa382d0a519f10fbe04f86c30d8a0f4c80c906b03aa020402d8cd719663324168872b19621c141f7472b99ae32cc16883d3011a1b1436180dd0966101c8d443ef8eba0b4436086c707ca0ccc893409f87a6023483581d50102016c36286c307de037415f84b3080e027c89082d7230e332c663803d08e203ac3c8409f87a6023436286c307de03742598031057e1b1c39582d50512027c61bd081187d027e146866d0d861b141e99019011a12cc203906b03aa02040ba805b0d9a1b2c36086c70cee032c391883b0e1e34043729081013e2c2c2ca8afb0a92057c0ac81c3186e26b204fc08100b6032c391883b0e361b0c04686c5095e12d40bc809f188e30ec2f889e29a03016c68591771a011cae66b872b01c645221f7c3d320d60754040805b0d8a32c41f79121230e45040658ff122f2332a658c08d0d861b1c07080e322920a2c01190cc87df0ee489e86c30d8a0f4c046906b03aa020402d86c701961c8c41d871b07de1cac41fc28b00621ea627384b28e6300dc04e472b8dca41ac04081d5077244f402d80cb0e561fd440f9187196617c432643ef811a020436286c30d8e335c143828b051a00c40fb84b1196212d4263803b013a313a1e9c563107e46cc2b19169199e20fc15f8d1120d60754040805b07021b941e982d719ba03ac0658729103a1ea41f783ce87a7158c68886e522d2333c1c0883f057e41ac0ea808100b632f40f9915b019603a465183d3067e0cd48d743d380b60f4c39887a6a2b7158c65e86e507020754394881d0f520f4c8ad833f066a46bc6515169a0d602040ea883f057e016c2b182d519ba03ac06a8799197a344416e8cf30dca278c2f58d0e93c7032c39587f5103e193241fc5631a2220fc4f191b5119b333c36086c707021b9446888cd01be04048b449e38ac6344441f8ccf059a41ac0ea808100b646c406580eb19ba428c67983810dca13a468186c10d8e278c68785e9162946c62b1883f199e46c48dad0a519e546c639587f5103e3444166906b0dca13a46818d110c9a17a468750959a2219d433686c10d8e46c241fc5631a2241ac0ea8081236a425441f51b581d6038c66e9137189146ce8988cf2a36318148828b14907f016c36186c701161e641458cbd004600c40f681f705a232b4065803b0e4641ec41d85e5107e44128d7d18d02ba33aa84ac0d70ac6344483581d50102016c36186c70f320a2c65e81f705a232b4065803b212946b688f8768a35703ac26d9170987f03ac0718c3ea353158c0ea808100b645248958ccb01c600dc27084710f21469e23890eaa34b032c391883b0ef20fbc17551a38d8a1b0c04684b3004a468a8b4ccdd199e1b3436486c701fe03d46518c4905720a448b451a38d8a1b0c046919f095d1e063fa878105d5468601280dea33f13f406f519d9a2a14dc63f519ba102312a8b5ccf51886158c8b5514999a230f42b19148a3332fac67951978dca16748cac6fb16a9464e392883d0f8633348958493096a11f428051918dca450a8c7c6c50d82332464e8cd119ae1b942ce81e116a91cb639680caa2eb0e0436086c30d8e45d28c6cc7d0ac631ea8c5cd150ac641a28c2d141230941a636286c320d1462636286c319e233d480c856319e5461e895856319a1461666482cd19f1460e37283d2a30312d4257517f80b6050a8bec045190232628bdc615093145061659140a2f31c8c41d870f00b645de01e847100e145d630a86e1162d) (ReplayFast.packedGroup 6 0x43248914d1783ae31fc63d8cfd8c2a31ba67bc33f0281338e65290af189d338666b85f11965337e3608cd7196631bc66ac6e5067e2b5263ec2f7226d30ee33c866d048209241aa4be5859e32ca57ec08921360654010810b15fa037a5c2c53702852bf607980fd038d1e663d8870e8c8b027c36286c30d8e323466480890c891d6604f86c50d861b1c6498ccf0c8b437c0ca43d383ae076c63e90711929027e84f90a307a603ac04f87990eb2314c3228cde8eb31e6404f86c50cea19b4361875900ce0b5c3958afd0e0a33f467984e922ae185467b85fb0bd22f9257ec09f07a61d6416b872b0f32038436286c30d8e0e0458088bf226e13ac57e8b0522852bf604f83d301c21d6436386c5117e44dc27486650cea19b436482430492177c68b85fb0d7e2bf457f860716051d663cc809f07a6038c36286c10d861d646298c430e0a33d4840919892ab32e438286c50cea19b4361860519e217c45f243ef998a0fbc6854799813e0f4c07586c50d82255461f8c5319b2338c663808719be1e643728cb5170a33845f44b8587a603ac4aa8c3f010e331c3cc90da92ab027c1e980e30cea19b48938c5322d62554033912105ae3344395915f09d2456466a85fb0bd245724aac3d301c630ec6299127013e038436286c1170a251c8d1806921fe1b944aa8d1385e2037a4a3c6c50cea19b436084450be218144a391a117d12e1604f86c50cea19b436084e90c0a45542f88be9170a1b942398d12970b1b1427b8b84a1af42ac3d943d387a6427a3acc09f15c619e43368758a1a71b1436190d69a0b1b1436085ab1a29336e36286c319b533be37285f117d1254666f853718e1191666c8b0519c50f4e04f86c50d821b0c4a8806722420b5c1e984d919de3414382810101be2554322894a9a0b41ac04f90e11a0933be16b84450e5643ba1e9c3d32146314c87343d392a20b5c36086c707c20f4c4a882d72242019c04f915919fa33bc869915e99fb1c14080872b19fa037a869c6c50d8e434a8afc6c50d82335c66486e50202255406f515989d61f0c6259157160a34128abc4e919e12c1636286c10d8e0e043728b04989713a468547c389d233321e9c95105ae424c4a882d72242027c040805b230a032c392883d0f8645648ab808100b6254489082d707a646140658067013e1b143638c4b21a70e0445f810101bd0f4e4a891210102016c869918501960f4c2758cf487a71c9441e87c312a2448427583d2a1a7254416b9121013e020402d918501961c9441e87c321a6456666487050e5644e467950d38102016c065809f0d8a1b0436391af18971ca440e87f3013e1b143609197189533f650c8cf299df448404f86c50d821b0c3638d050b5e434c677915907022c0430a8cfd1a05456629f8ccc9a0b1b1436186c71a0a334468a90190702456468651578e4a20f43e189512242314c1e9c09f0102345466883d31a1a44e6200917aa1cf074c0ea8cf480eb016c387807492a3428c4a850c7a18e032a5f5c2c920e9254604f86c50d8625440808beb09b22c844a4916297d725445f5906998a633d25f5c9510202027c36286c10d8607548348705129233c4034901919e6286406f82d517d5286636286c30116455c4a549498e0a32e436286750cda1b0c36384450be218144a3894917ca2bfc06f82d519920bbc1338a18a0d3254465c808100b6139c2748cf319e244f438284010be2032c39388310f6a114c2398cf692a3027c4a890e109b21b14361906b1a2a138c26f916f23452546629809f0d8a1b0436390e720d232fc66286e502022c144a8895501be0e0489c506983a6020402d90e7227a032c394881d0fe6027c36286c10d861b1c8d88445203241a48af838116024644582515f80d2457c87f5173820246928afc06903a6027c33a866d0dca460429a917308da457a8b9c09f0d8a1b0423e8b86a0d3074c040805b01961c9441e87c30ece1d0c04f86c50d8e312c8348101070207cc8b98493117e060413684b5012e065c14680b3189d46c604f86c50cea19b436086c70c0a468c8d885f1128e2bfc5f4838123431b9487fd1a119a1439e89e90e709d24552873c09f0d8a19d433686c1088a18148738cbf198a1b9487f8be8a1cf074c040805b01961c9c418875d01ba035c04f86c50d821b0c36391b30be22bfc5f4838107921b9466890e7046946ce0e9808100b6032c8d8c09f0d8a1b043638d15189646be1c086e3160946a63d991a7907a1f0a8d2c08b05aa037a257c08d095d468e36286c10d8e341468586e5160a25441c08ccd23430b548d0407180b6032c391883b0e1e01c4002907aa3431b0c363808b23370a1c17ac2f501bd2fae5f58cc8a3031b942cf515581ba035c04f86c50d821b0c3638d051a161b94582838122aa333261dccb3107e30ea8bcc3ef198945ae621883f199145a606590c9028532c606587230e4e20ec418870f0f6a32c422851658d8a1b0c8a6c08d0965452619f8615151144de03382d701bd449e66b883f189d439629f8d02a1c31b1436084d90b55434e36286c1218216bc29f8d0a82ef074c0408176a18313c4685509d80b632c2680d10522c933f636286c119f313c4665c53f0b5d1da602d8768813f314c04f4c4b8e4620ec387914f2299231e19f908c89170b141678cb482ef042419f911a813f027c0bb88c707a6))) (q (q (ReplayFast.packedGroup 6 0x27c19d8c8d0d8a1b1c04481950216317c4bd911d0e1e20ec39a872305860214081805b0d82032c0a184d909ba14d42d78cf487a712cc04f87590916448432283d30d861b1480c808d013e1b1c1fd87a919210fee36186c5011a1b1c3b487a9013e016c36286c1191231ac85f8c9901d6138c065872710621ed4273916507f6101c647847108a214d429b85af19291da604f805b20e2322485f8c9901d6138c065872310761c3c2739165080e45dc647448b8eb2027c24583d387a613bc57e448b8966122c36186c50eb24064243809f0ed2336c6488cbb01d641c4628476989661d6436186c5011a1b1c3b487a9832a00bc3d447698916121c04f805b19323224642910109c603ac2739165080e323c23880710e16002c1184759813e01143ac9121187641c468b8759224230ec36286c70112065408584b312f645043b4805b0d8220fc6818c65199e00e40419147019613648358ccb1a1920fe3ac912118761b143638089032a042c259897b2282016c3608085107e032c26c90ef09ba137c6658d14907f027c022912100b61c8c41d870f107e18548858c5a907f1c8c41d870f00b6442c63447598ed212cc04f86c50d8244f441f90710eb2075c1e98cf918f11d662598769227a20fc4bd9071187e44f42598769107e0224838897b0d8a1b1c0ca802d02061d644a8897909ba137c68249798e5e021436286c701120654081897b20e2016c065872710621ce44fa808512f127d602d8c7119ee32d24a8c6c50d8e02240ca810320e2312c640483f813e326461d8c891926324404284df107e075c1e990dd18d520fe075805b01961c8c41d870f0ef203ac04586c30d8e20fc0169161051120fe034808b013e016c8a7806d190600d401e81f70066101464747698966027c0228769224230ec838897b1a2e1b148a086c11fe630ec36286c7011206540819071088a43bc04f804500b620fc04280cb0e4e20c439c893b12a218548ce814292a3016c5c28cd0927733f463f483f80b6333c63d8d0d010614dc8b44769813e1da41e984eb15f91da6259913d0ed21b143638089032a040c016907112f61b043ac85ab227a12cc3b4808920e225ec36286c7032a00b40818759088a43bc02d893b01961c9c418873913ea12cc89e876920e224ec36286c70112065408186790cda0d6c4bd844521de20fc4a8872f12f30a344bc493b8cee19b422285490cea18140428d1118f634348828537127525e602d90d892a333745758c7112a2021488d483f8ed20224838897b0d8a1b1c0ca802d02061d6422290ef00b625e441f8c35010634023acc6c30d8e037414587588ed31114877809f0d8a1b0464c8c93190a1da42f88085013e32240759171192d31464638c78987f32f44638c7a95fb027c36286c10b560f4a4bdc0e901d6327c61f49798802136c042848b0d8a1b1c0448195020641c402d80cb0e461c94393883b107a20c438787010e721d744bc897b13eb31b488c814292f71b143638089032a042c081907100b607cc00a803918a20cfc83a49798d8a1b1c04481950216316c88e8cb28ed33fcc1e94645a28a459c66344b3813e011436286c30d8e12cc64687050112065401786450c2a1cae3d48cf28c8b12cc32282d5199112ce3b484b322420b5c57e872a89671da404f86c50d861b1c4bc897b011a40642598c91005e06524bdc979227a1da404f80450d8a19e433686c10d8e25ec0449071032a2bf41ad810305aa27d42d78c8119be18548724cdfa0e2333c63781d71895320602d8c7f19ae33140eb833f20fe428a4fac2d50d8e41c404f80450d820f4c61a8c4b2256434c65e8c7b0dca0cfc546826705de27d2625c6c50d8e02240ca810320e2027c022805b010a137c30a8cb318de0cfc0a0873b103a1ca406580e901c632748578c3c986b027c1e986c50d8e02240ca810320e2016c66b8d152146020c835873b103a1ca462580ca92f7027c36186c7192230ec034808b05aa466a4bcc7690d8a1b042d5866d0cea1114302913d0ed2027c02d86c50d821b0c1e98979090e0234259802f07f6101c8318c8f19323254880847109c61b94229897b0f6a20c439380cb01c6420461a49798cda19d42228605227a1da404f80450cf21b0433b90ef12f241c457e835b0a920b5441f8083190218548828d0d18f61b9466f4c818d8a1b1c0448195020641c404f83d318fe4674662833f2236312e07480e319c525e63368675088a181404f86c11932321464a8c3b02021b942f8808b05aa25e406f4afd8d9a1b2c36286c715f930ee04f917c8ed3027c02280dd0ed2448461d90db189530ee06e80db22421cac83886c50d8e035c0ca802d187619d433684450bf51cae04f804519321cac6404769813e13ac06e80d7008a1b1436186c70ed2312c8648195005a0a2c86dc7c30c2a1cac2748d02a19313a4648476981ba1cac3b44cdf8a6e2f523b4c09f07a644f406e80d7008a1b1433c866d0d861b1c3b49071032a0d6c016810305161d6407480e3107e338c30a8ca3215e312241fc66d0cea11143028cd119c2337a3b4c4d901ba035c04f80450d861b1c64c8c8519263204042883f051630d40f680e30ed11d6626c809f008a016c3ac808301961c9c41887392146185465e8cf718f5428e02d8c7f19ee33123acc4d901ba035c02d8759196631bc042833f0196) (ReplayFast.packedGroup 6 0x65641d87408083010484f4091802a1c243b04045820a0502020c04102ea0114132824b008a448411840458082024404486c50d8e0654016831d02ea01140b78230863b1b0c36389828463027c6138c170c2a30b2048c04102ea01140488cf30462122a048c041012208c6179872e8123199402090710cf219b41ad823104aa1afc33a85fd0d9a0944194913d02d601ec0488cbd194634446758cad18ca343c1f4831d0bd6291a048d071092205d402286cd0d96199433b893b0122075c25986c92136071c26885330abe14d40a3873b103a1d7c83a864481232b8c49d848d01220cfc659861519891b2625981d71936316465b8ca722660fa43c944b3866e0cfc65b409181222a42248c05d00be31b2118c175008a022404f86c30d8e309c6168615182e0b5437f828a8083027c36686c10d9201048908231191a30446438491191209341238c531916320c15a8c9507ce0a3c3718a0a892308c4020809f04963042247c03108810fee5ef86f5169d08c6118909e84db052c08b42318082027c1368041013e08c4020824b2242027c6169175182d09b61258c1e8463092c61340918d8202441df8aaa8083010484f417780be08c207cc6f31379032e39480ca81231b1436186c715122a042468a7a80831b0c363809101160b54145802307a6024404586c70d860b541458023013e010460880f901be32646428c8d0cf219d433686c10c0a32442f8817706b631ac19f8ad50dca13ac64a4177808209b464640418d8e0244361808b05aa0a2c01183d30122098c0bb916b216e32ac0208cb900be2c843828cf301021b1c361808b05aa0a2c0f68cf1080217c41fd8c7302120054380883d0f66438c83443fb813e058c60f41778d8e0244361808b05aa0a2c011817707a7040419dc4e901bd05de36380910d86022c16a828b00460c0c33c866d04da0d6c33a86050d8205dc65e8c7b1a22441466a8d0c82ef19b4136867906b605dc33686750c0a1b1419d8cc5197632fc66185630bd22af219dc6770cda1524362833b157a2acc684919d1a150cee36085631a2a34241e9426d8d8e0244361808b05aa0a2c011826d06070404176c4eb01bd09b60b1866d0cea181404f86c50d8230546168c2318aa33bc614415ba1ea0272048c6750cda1b0c363809122fa074c0e890e719e632e4664870518e6437430a860519e225542f8817b1621024619d90bf013e19e4336815b06b645f41fd83030122307c6798cb90e0a31cc30a82ed0212017c22286c50d821b0c55f918909e216bc29a907f0291024633c866d06b60cec36286c10d861b1c1c08091197a31ec688805f03e6042419f8a8d15121b9431f8d0d046a13c42d787610a6a1fd439e8148812319e4336835b067611141c084b301f20244370833f22ea31fa0bbcae30ac6463419f8cbe81230e0436286c10d861b1c44b889915022a242478563127618542488109198a345486081f30b5e14d40bb81490e761ce440e88310e0e1dac3a2801504da05f401a8091051a065c0568c4e86070fec33c866d02b60d6c04f86750d8618141818c1f19e632e4678870518e617c430a82ed15a10c0e33686750c0a0fec8be867902b60d6c3638381060632f463d8d11220a0cfc543430387f645f433c866d02b60d6c18143ef933a0f044d4430387020fbc33686750c0a1b0c3638723198a185418147238d861b1c19f8c7918fe24ec61b46e1a2ea33121f7c66d0cea181436186c715122a1c30a83ee8967027c36186c7182a303c8a48c2c87f745f433c866d02b60d6c19d809f0d8a1b0460b8cc9196631bc66b805f02120cfc1fd8445096613c42d7853502921cec40e875f04a2191665481ef045d12ce36286c119a2461c3728ac287f7335c33a866d0d8233343028ce107a71b8456a42ed86720954672415b87a645f4259815b07a645f41fd864521ba111425980f900ca0cec36286c30e4633cc65091890e0a286430a80df21e20bb44e8819b18851c8e86e844522fa42fc3919175197a328c869805f20d62c148ad88cd01960bb40728c488e470e0486e844501f2019436286c7194a462c45f80df21e20bb44d5819b189d191625980f90d8a1b043228cf319e225242b1907319e9191633686750c0a03e403286c70702191465e8d031a2217c44628d128c8b1b14360907307021b0436186c70c8a185458b86e5188d191633686750c0a342c68a85630c890fee1e984eb09d20fec6798d0d1a220e04372909487f70fec67a8d150702185462343fb8cda19d4302856322b219141fd89548c8b1b143638381160a45e457f44b3813e1b1433a866d0d861b1c60a8c1f184e30b41c086151602315486e8605186e308a1e9c3d3013e056c60b43d3999e335c26f8cb300be027c60b80f9190e019419d90bf193a0f4c25980cb01ca30f404380df05db03e487882ed21e512ce66b84df1966017c36286c10e4e20c43da84b321ba16bc66685350802338422b44b38e5220743f98725107a1d0c66b84df013e305c07c8cb3199233442b1918f02fe251c008919287a7335c33a866d0f8613ac2748ce119a218148ae433b86760b2c1648cb886772f94664409f813e44c43639091013f027c36286c30d8e0f4c6468089032a00bc395809f07a6011419d8cb92242122e66483fb8c2a1c1219dc09f07a60cec1fd81d920d10fee25983d319b2)) (q (ReplayFast.packedGroup 6 0x1ac42a44cd58d620d52668c7db0a51102633d85df0bba0154204843a999f0c1c196476f8f961dba666c4310bc1332e827826e99931ac40a78354998f16f43104cc58b0e128c2bd4cc38b1232f265fc7cb0f9932f60c4857c997717040194cb98102021464785070fd61f6c2924137826e14ca65bc5c10b7e00ca65ac50f0af50bd617782f499670eb436d4cad82720cba655c11b034932a61c886da994f0e2c652d1110e91328e13c8622994344441c54c9f85fa0e2a64ec1f70509326e042808312b9325e0f081a2992b1e843f78c8e92bb16dc30e48fb92ba1bec47d4c8f8a0e15a2646c2dd073a0f92645c6a90dd9322602f87b921d241f4641d0ed1903002c0bb4c7f810a137c3fb4c7b810e03c406f4c798b0e1602639c40508f6118a638c04f015d31be63881d118dd31c66388ec703b23c32638c1d703a6076c7654c6f83aa074c7714c6d880211cc62c4c6b81fe0bb2634c05d0a6e204c808814898cb0b141f683cc98bf00f4075847500dd316e2e1862098b3114c62ac79900dd314e086818c98a318f426b4c4f8d521baa625c33702811c4e1f681cd0e25311e0eb833f0281310e2a08152957b18b455e4c3f831a426408a857a8e0b172c3824c3b8b1a1b6a61bc6ab0dd11046208840f0d0130d604182cb214d30b61d98328985342240bb4645867e1914847822e984f13a42324c2388fa11a260fc80518371fac2b24c178be2192260ac66f208130461838328981f13c42354beb8c5e189a5f2c62b0db52e162de85dc964318ac3124b1780ca037a588c6510db52c1606e8500960315840c14aff876a18dc15d4afd85b20c0a575c6350db51d460f2809b22061d42571c837087d2b4616185eb0c912afe278854708d12af62de86268e671ccc38f4ab3a11e08ca54fc53f09e2118a546c2fd07092a262748462950313a42804a7b8a7e118a50cc031087927d634186da93a30b0c2f5901702ed26ae29b81488cc31e8c330499d8f56192a4c1c33307b925ee80a83dc92f3162c36d495583f208a23b9d0890ee525463838782856f1aa437442b3856e1b5c159494986721dcc84787688fcf1f9c3d349478212072438f871b219606540a0817d066624ee1bf83dc919b1b840364897a23e01b2420c0f509a202c241fd1ad00d920f61fc8712907718c415c41b9a11601b20dbc1b703721b6a41bc40b08121a02418c78f0f051c8e160828f03e21c8a1acc0ff0a010d461a8867306b1056e03f815a905f017c83d482d80be431a415c0e521f120a604291aa8e1701843854825839642ea411c083153d2086162913e903f02148bd481d810a44e240bc0612251204e26e90e2901b01fc836480b8d8e407a022c1cb00890f4e03483d29013072c8bf473180fe1cc2036c05b00d901ce02d807280df016c037417d810205f2117c05f045d027603f809c82ff02040bf41838102060a229c06108a5026603f8098892b021424a445180c2114222bc06108ad11560308454830302040c0423580be08d2119c05f0465052602e8148828701740a1414580ba05120a3c05d028d050602e8140892702142494497810a125a04dc07f013509c604182708933021424c4805906e20a23fec8370ff91c0e41887028f2b20c43ca473390621cca3fbc83b22d91bf641d86fc8f8320ec40b47af90761f023d1c7af0f451e363d7878c8eef1ebc3bb474f8f5e1d3a3f7c7f70fdd1f9e3fb87e68fbf1fdc3ef47d38fee1f4a3dfc7f70f7d1d363fb874c8fff208c40947f5904620223e8c8230fa11ef641187bc8fe7208c3ff470790821c1a3e5c84110191f0e42088048f5b1eb441047b58f5a202a3d5c7f5103d1ea640e87f28f2f20743cb4755903a1d52380c83d0e011d5e41e87568cc320bc33047a7905a19823c9c82b0cc11c1e4128660802b1c1c00a47038e060052380c70100291bf637e80148e2703a402d87128ee7017c5f5476982120174858470983921c223b3c3ab20991d8604590248ebb022c8134759811640723a2c0691fdd12ae04684aa816b021c05a40b1810e02c22efc6850bbd0cb6344832c865f1a2419744ad811a12b2258c08d0961188e36186228483019c120428b81160a2a141c08b05050a160458284850f022c143474381163f9a144c08b05111bbe36086ee8dd71b0437543a38d8e0e8a374c6c10dd11bb636086ec8afb1b142be46278d86189a2bfc6c50afd160636285808af71b142bd446580d211920a9c06502a502be04380ae815b021c05640b3810e02ca2eec6850bb9178e34285e28bc31a142f045338d0e14ca312c6c30c4918a636186288c431b0c310432b8d120caa198c68906610ca6344832887531b1c1d443a58d8e0e921d0c6c707411d060448fe0831f02240c7418d811206320c9c0890325160e362858288cf01a4233446980d211a2231c06908c51cee344900c8e731034805473580ce3f6a397c09f18511cae04f8c268e53027c6114727813e306a392c09f181d1c8e041910c8e27425c03647098102041c0cc817c8e0b172401946e18e2620c43be82ea8d9718bc36d46c98f121afe41187728cef03ac88e41bf8c721b6a0dec1bf0db206f2174c2c501da0ba2332d0d10ecd19160e9805f067e3fea174c3ed05d111ae034846a8967432c3d344918b5616b428a858089171fd43d5431d81d64232132c75d10621e9a118c7ad0f95) (ReplayFast.packedGroup 6 0x18344ad916312ad34ee35d87071065210e0318d3f108605c469d484380c6351c4b7846d01b645dc42189350b5a169c2af844f0a1e161429986dd00ca018c69b81cb00ce34f406d80cf00b2140426084d11a96351468c82d101ca278a8d6c7b721d2403c8768009028546ae6f7846f1bc146a62dd85de92d7182c306896a9fd31a247f451a3a34e1d6a463c2cf118d464620084db01b617948b785ad0b5614d42b0919108ad3a2e04280691d76019474580671d4a016416885eb09be180c0b888f91d3e07840e590f68c07180c33785fea34300dc85c510ba21611d42388faea2173e9c2398faa9dbf003422b472f8a6a1cbc06d80cf00d2019476f8f270a0203a48858f0902122024807871500da00dc01e8e6309a23e9a885d17901b6033c280806919d206bc2b3806919d241220d7c021002e06bc88583ab0279467601b8ffd01351cce0cf87329def467477b819d1c7146760cf81991c5114e632f86590a71466e3428e90a2c71ab48b15199894618828cbc1ef22ad464e01280170c6a18cc21e516f8d4e45ba8c8d1a9092541b60e8906c8acf00840c7913120c10ef628385230fae40ec888856703321c240f183bd07091cbe06d80630d821b142d5872e92df45dc8c7487790ee2234105896ea31f1bdc37d8904a31b0cfc862518b9ac634ec68c819b1a71358e8c58d1f033a358a8c5c19f033234728c4c20b0bb11cce04d8733023d461e7f3806ea30b0dcc67e4c598026001462c5175875e45d28c1c6330bb946062da85d2a2ff254418f517d99d634128bdc235211e0522824c6c501b6033c280904922f3036c06786350a0145de8b4917712ce1bec48551778de61bd44774d09876a34228bac589031207028b7c06900ce180a8b6c3ab0db53fa61d98fe8a2d7162436d516986fa410a8b3c63b0bc5458e034806722bf16ec300515d92b6456e37d88f88fcf1a643f3905698cb07346325159858632228abc2c3105d1c2e3858176a2ab19ec33f8206a2930eb41d1514783de45161688176a287170c3145141880e12aa89fc6ab0dd544f62ba9060a273125432487ab0f9144ce05680b122630ebc7f4512b8ac6060a894c1db05a6460a893c1d102120522891c05d03b21c7288ec4150d0144661648234a22f075c0a4510d886e01442f0510b835e33da882c7cb0f0540e617f817920711fa63f481a2a2031a9c37450ff8a1a1ac434050f9884243d62db85d2a05b053c358855321e1195e32b8659205943ce1b68d10a1e314542bd8cbf0a9143be20f860d0ba5439e25184d6a1cb16ec2ee50e38c1216d42e990e18972437e3e9880099e3177c2ee805519e1338e3c387fd19c60c8286ec3b50c7a02ac15c442f884a10bc01950db8b6e1754675cceb1005434e043808b0c76088c15d50d180f60982864c08d011619bc3144fa38d4e1baa4a0c3b90dd524e63519040926724cc49c859712813d9635090409dc73e8c77183391ec9431e06b808d011219c434f85ad0b05430608c85269de718ac77950bf8f4e3a6e3ef85229d2318cc36d4e0f9d223a6c1c08e0ea177175485bc7f30f1142c617d832093c7137c4f150af98fe445a84bce6f05263d32707c0870112383c74d4e998b6e1752748c08b1d22425c0cd819d1d31425e7488087011637ec0cc8e30a12b12342b24e89811a02242c28e889de316dc133848d0c393b163c687e09d1f021c0458ef09d13143c2c04e0f9d1e0cfc7448ec5033e383a777c9650de62612453c8a7004e054c2aa90a29d1f021c0448eef1d1e067c70f4ef18c6e0ae2749c7f30ba53a46043808b01123884778819f1d21229e84a8e930dee229a848d09111660efc44f50918776422e1e4890e98db136c6364ef3811a022c3124e93a12e42bc06a83dd212e42540138153011a022474990b10a2a15042c14e9b810e022471ace3521213a4e0bc80870112389406681eb1de6067c0ac8e929c6b422c74d819d1c6942c637c88eaa123424477950af8df2213a853c6f711e5229e47983bb114d428e484909b8df6259284bc087011205640af81bca12b009c0a985551183232c37b88c0a1233a4c0cf8e24a11706640cd8e00a103013c058507f84060814340507b8d02081480a507599e60ed4057507389b6100422b91a909311bf602f81ef0df941c626f84010be2115a836c1091fc1137604284dd0fed41ae16781db21d941a607380ed1a3d41360978330a04f0e740c6502585aa0a7c80fc1f70505407628a8cbca02f16dc2eb50119ff6037c044901498ab3154228500d83a204240be4ffd912e1c7a04ccffd0131402e30a864a9ff7022c16e80de9fdf044c8304fe78e021c427f0c05d22d13f6e14881f313e13c3602a80329d9707c414989f09d8f171435786808ccb029415c42e585820b9433289f09a2f138c2f484529a2b04340a94cbf89da32fa688c30707660caa687c39d05ba0f72686c39d0eb90abe1578d0b81e602c2684c58f0156071a1bdc37b065534162da85d49a0714142924d0182560caa67ec6a5208133e628a857c99ef042c0c64cf585ba0f8a65fc40d08c9110e65f84bc887310e400f844299e703d40584cf1880e10ea677c66f0bbd33ae3c6831e99cb1fb43e884bc99c719742e94ce18612405232dc3050ff6174c32d852299bf143c2994389877e0e2266ec223065d336e0c481c499b3087c1964cd7829e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c067846d22f2140403484d109a646c467d84751a0d0ac606d80cf08da140400a8069034e019c1588e4509a23da423a8f708563019403480671daa041406d80cf0a0212d40748039023a1ccc38f851f2196202429a91770abd0a8e151846d01b6033c28084b5002a069c074803900d20ac423a833d1cf50ac6151846d01b6033c28084b5002a069c074803900d2019c1588e45067b3ff408e42b1854611b406d80cf0a0212d400a81a701d200e4034806d0e1e1c440ca9103023a0cf473884c105610cf6034833d06fe0e5c3848e28867b0364033806300460a0c3ac82a104b50ac6074803900d2019402c806d0e1e1c4485e90ad2206047470c8e771ca2041440480450592351487d833d09ba142c20187e685471b4c06d80cf08da45e42808015034e03a401c806900c61ca406c806700ca016400b802309a2131c151806d0e1e1c4485e8195215a421c4a682b1015a44cc1d981b3050608a488585dd049e16cc6848ee71ed23c3c7cb8fc91f16041440482c3201a0e0c26e90fb023e14143f34d09807201a4033806500b211d47b88eed1fa23e440828d08929b1b4c074806900c61ca406c80cf00b2005c0118d4105e644cc141894d1a92356c63f8fc908ea3f426adcfcb08ea3f526a4c2d105923e4a6a0c06700c6096a4a6c06900ce019476a8f6d1eaa3cdc7b98085059a137c41242a3819e065c00b80ad033203a401c806900ce019402c802105520ac41d6818d1e223bec7808f0f1dfe3b241ff914f020a3514388401580c601a40328d5b034e370c4a681711af6072c08281430e7a430c807873708da018c0348d7b01b6033c2809179002a0a8c01f80471a5a13446ec42a3896a440c031806900ca356c08280671b36016408e8d2d09a2376426382a31bc636ac684c3ff1a890a8e0678017015a0a34033806900c6366c1518db7058603b4173411d833e350200ac4b5210e440c031806900ca356c6bd810500ce366c08c80d900b2005c01181971a12350c69684d1098e37646f1804707fe04746a28085002a0c6c6d581ef050a362c5c282289a8b020c0f987009a8700fc6a0c0e5013534fe01081ab072206323a8c19f0ea1255e33d8532929b018c0348dc3129a0df48c7494d834e018c0348dc3023225344ab8de70c1a46ca4a6c46d22f2036c06785010a6a0df42af87318b1610c4299867b0bb9069e39881a700d2018c4a68dc11b852536398806900c625340b68d42929b069c398894c9a73356469bc46f1ac125364a6806308de05b46a0494d80c605b46a44731929a11d43988d3702da01a475d4d37834e01a4885494d80d2069c3988fa702da3ac24a1c63321c9248e0328ee88e6311cc23881a700d2442c0b68eb4834f069c397c46d035f036c0678500834f069c0b68063035e1cbc03287310a6e34dc2398e8c8e631cbc0d781a7124611cc49184b509c2019c0328ea71d1a130426881d91d7e382c200873120e23b0a398c0e3010a019c75380d900b2008c3d990e9234e440c87684950e620b24309828d050a3aa2491c063096a1384033806500b2008469b8d3d099e13042688d45080235242f688130f66469c24985610ac634e4298818f02e2071a442c2671fb914c60109061075e063a0d7c46d232601a40318729034e210c397859301b6033c28084cf098205b475b81af0a5615ec442853112852216236872f0b26069c03480db019e14040b684c11d6e06bc4219193099e14ac2bd855b110a1bdc4a6488580d2018c39485318ac6159c74b41af80d2036c067850102da134470284c11d6e009400b843f06fa018c0348d4301c600dc0338ea501b6033c28084b50abe458c75d8ebd0bd63a2c4ad41a788da210c20c872f00d2018c01280170e4e46dc8c98531087610fc26081a71d5622140d786da910b018c0348fad0b26019c784857f0ac6248c12e8209043e14a444287e10f1a0c920d3c46d0a6246dc031872f1d5a34fc0318025002e10ec2608dc509a212d44218dc90802018c0328d5503b2019c6ca84e10e4e016401085ed10261ecc8d384930ac2158c6b581af031e2c440d38db320d24562756c72f09c211b401280170a6210ec268806508e63b8473381d90a6e038c0338f5d00ca3b840128017087613047d980591f6a0b448d690708a63018c03485311a7e3aac2398eaca36f11b401280170a5a133c21d51b581d60b0c3fb8fe10e1e000c03651b386fa25828d8c06900c61ca436d5093a12601028d7c1f3105d3b0610583251a9742dc2ec4935859243ea492c3ad0319210e01280170d0e1a1421f472f92de45dc4b0872f1a96256c227860b0d1a24d435d8835060a210c238854f1249210e4b78d4b12b645dc4b0860b1086018c0b68dc8924b14a44924d4b908625bc3978ec122ee018c6a5816d1b8337242378dc09a972584236806302da14c46e48d4b0abd3b068bb846d00d2009400b816d221614c42af9163087d1cbe76088430e5e01a40b6910aa3231be44b04ec1908601a4031816d1b85352e3058d4a8e5f45dc421846d00d2018c760816d0abe05a43978dc29d8314c44214eb98f0a42c2421c96f108601a475c80db1d7645dc4b0860b0c1a256c4ab916f22c616b2421c96f08da036c0678067108611c42398eb51d4e3b0428084b509823afc8c8895b0be23b0a421d1771086018c0338d3d12de25846a485ed1a97) (ReplayFast.packedGroup 6 0x140425a84c7070636646da8d2b058603b40cf8d43220603121c1c46d01b6033c28084c7096a072c082806300b20ff4023846f0706032405e80c522060474699438381b6033c28084c700c634cc06d80cf0a0212d4033806300b208b46cf409f802a01141568091013a05c40d3810500ce018c02c809f0706136c1de8d991af236d46e682c3039603b48c643bd80c611bc6bf846f00c636ec237806700c6367c07681cb020a018c02c82c3218a0cfc6ea438380c6376c2378dec83730e3c3ac409f813a0ac406c809f070606e436986d7019e005c1d6913287071b6436b846d01b6033c26b85008603072c0768fe0813f005404e82b1008a05c40d3846d01b6033c031809f0a0245e426b86d10b1e161c2b38d6309b9027e23680db019e14048bc84d300c6027c36d42b181b2424a156c0db00c6009404282ad22ca1caa156c2b1055a0214031872f09a6131c26a8c250db50ac603f80631a5611bc69942ad810201fc04180d900c6008401182ad1a3a34941cb8283076a0632156c081010a033c0318017056241d42638d70818b1cdc062913484d70ccc68741b986e20f72062c44b02850246022809d002a069c03191ab00ce01a4301865106fa018c082806700b20bcc12783770bc603146cf8ddf1b1e17c41fe804703de21140489146818b018c237896b10ee362204fcc2b08de308204dc0631af211bc6bf4045813a05c400a846d08e211cc022809b0a3e3cba04dc045002a11cc04e817100ce3c640228015034e00e404e8105013611cc0b880591c7a038c062824f1e29026e022809d02e200540d3809b01c603ac719409b88da06bc25a8171013611cc792409b88e619dc161871721860b9c71e828d020a19dc38790bd188e1c4488184730072008c04d8291033a3be47958d0d1e3d011600a847308e2069c23680db019e011428084b5099e134c0dc4045802a11cc23881a7013e11b406d80d9019e0164011826b089214048bc84b5008a147c263830119fe3f347e786db09b610042f882d122720ab43098615050a3e32180c46d0a3e3e62022c46d01b6033c28084b508e611c402281b981d239d40cf919c808b03a401c81b908da036c06785010982210c25a917900b211cc04f8105023e01144048c4722ee0ccc29a84470896157c116852b1d0a169c2c086db070639ba135c01508e611c40d3846d039603a401c810501b6033c03380590a0212d428586fd09821c047258f75023a1ccc26d84010e3e1c6c39090cb0e0606543d787f70eaa047c0228301092a124c13583bc8e0301fc0428e468dfb019c7b5450b81b6033c280806709a23daa224c1cb01d2041433b82c30e1e447c85e90ad1012113c2258c82818b01fc0f780c5229e111c7f340c583de01fc071914f0e1e42f485686fd028611240628176813b0054031809d0a16370204ec1a700c601942858d55020a019c6ca8c190e4e005423680590a3e34a401f872f096a13042678dc509b610041168d77013a1cdc62387e71b7e07446b58d3f1622097a04ec07f00ce018c6ca80d900b2008c8d391030e02351424a81ef1b4a184c6c38285051a0a7c04e80e71b651f9e285806300b2069c0338d9500ca35542368c190a3e34a439784b5002a13046e284db080208b46bb8105188e050c6df85350a6e371c8bb90050abe143c63c8d3f209108b601f807f020a072c08e80e50e3e1c6c86587030fee08b40a0451f81b6033c28f450b802a11b406d80cf00d211cc28580e32216399c28fc4d10a01142e0d3803900da005423981a7007211b406d80d9019e01a4033806500b2008c38787110f5e440c8858f5d1dc2041428084b5098213447d98e6709b6100424a809d1a8a184c14682851f05047e0ec85370285005603480150a16442c00a81a700d2142c08f803908da036c0678501096a134473180e300da1c44881809b032e4002285c171023d106e37c82ea8547093c2ef411f802a069c03482a31e4e1f9c791811f0e5e01a44288f32823f01a40328ecd020a019c78b803908da016401280171c7201fc071883f0a161c7c04d84b5049e3c4c8a781ef0e221c04843841b023e3cb428f843a8a1701a471c80e30a1520fe0348e3901c6019476680671e2e00e40cb8ef7107e3ca442ac1d7118d20fe010818d06fe01a48138f1b107e0a4c1278f12907f019c0348f1703e60b24071883f13e11f9e0d3806900ca0a8c766810500ce3c5c00a80210cee0b0c387912f217a311c79487e7032e215471c8ef7204e063478d837f1fb521560d38015054601a43f3819700ce3c5c33b871721860b0c07580cf002e4584056485188ea134479647e780d20194766810500ce3c5c33b8711210e440c075803908da047c28f87e71e5a11d479947e780d2009400b843b096a134404d8e388e1303a403644dd92de2142201d19111dd0e0e06c839107b90ac60678021002e06cc49280ac85470a8c0e58015034e019403480e9007211b406d80cf0a0212d477684751dce01b426887111c32440c08e42a3802a069c074803908da036c0678069004214048bc84b505460ac41c184032362163c2c384cf031e3bdc26e84750e121c7c08e8e7a8e1303a4285c039112d137606c806900ca39c47738f0f023a04144a3871f1f6e432c6234403823211b403480650d0a1b444218c7719f631140e38105033e1ccc21088548707)) (q (ReplayFast.packedGroup 6 0x194031880d10923074609833f1819244e53486f114d523e613980de912f259c378896091130b74813802101bd21ee292835d0cbe0c8243bc2fd194e0692439c1d3186921ae20f90e290b3017c835485183b231a2322c2cf0c890c76161831c908b075489548438b0e439a41fc68721fd20f60eb8c4a90470b2c411482181da208240fc4df103d207626d881c902f0b3440b481380c2204a406c03710191b462c286d090570ecc68047e78d46431a3bac58920391cae04086c30d8a021464990191922020c6439121190a326433a866d0e551d862f888fa8e8718b466341b985ba06e2380c3b121a519de09590f28bff0b6c3a1429b8c6e18ac31a81e50536034c05980b10e4a007c258429b8c6e18ac31a81e5095e12b4392801f016907962ff8721016102de31580b681ef013411440b7816e079403f8083010a394c31b81af0e0218cc07b8e7f0ace0a6c33b84bb1d063a043e685eb0f9623ec64d86df220225ca3acc4af095a143c20385328e6712bc2568031082632f414441e58c6602dc2b380f7053619dc25a808500fe020c0f28e5509ce12ec72c8e57095a1f3420687cb1ca2326c36f85e912e6440447d4721803a007c2d8c28501ba12b20f2c56701ee18dc0d7829b0cee12d42d880dd05ba12b4377840d03c916c60d78677096a0a141438031096212b4276870b03cb18cc04280830c0623ec2d881e48e171b5437486ef0ce20e742be45b1902a1ddc38586f50e4107962dc861c835317c422440b78ace03dc3ac80f50c6e19dc25a80b1009202cc0cb80b7000202fc040808501061ccc7ca8f031b5a06a478e806d0e2a1d542d881e48e6712d4058804d009200740d787328eb3159c07a8677096a18dc0588751803e1cbe27384ac8e4b1b5c36a86fd8312155e2be867f20290a6e33b808500fe020c392863312da082c14d87750fa612f4211841f1252244c37e85570dee25fa38fc0810106327a2ffc0d101a60a1401884ac81ef159c39780f70ca2020c042807f1ca619dc31b84b51efa03d403f8083010a394c0408f03000202fc05980b1032e06a40248f1d107a36b207bc72f0ace18dc0d785ff01a20a1414381f705ee18cc040808500fe1d447158e41073a1c7c07b825a8ea303bc12d45ff8ace19dc31b81af0e5e18cc25a800b0182021403f87510e0217fc72e875903ee08a4740804b00aa34bc7398e8318be17ac61445ff80fe02140d7870105aa3a0474182850bd6008c10288fb234a13c42ff475980fe02143808e8104b63a0c2f584eb11f6180c23f85008e3f021403f8e6b1cba38ec1f6871f10cd1d460d78677096a02c400e8049009a1cce14282d504b51cbe2b386770c6e12d436b808100fe020c27784ad095e00c400f8415081a15dc3978cf31c411cbe040807f035e0a2414280d105ba02c41d18e2f1c52387c339872b8be2181447d472789e214fc63947258c6e21ca390c07f0106219c38188f68e3f082c47b471b8ce60e82385c07f010621ec4b9870384160a6a37ec677010a01fc041895f0c6218b4437895904160a6c3ba87d3097a107c21189110ab2249a368c189055919de31986770c6a246233bc6350c6e01fc041886b0c56082c48e829b0ede326a2ecc30f06a5159e44485318df6220228fc3b9227d142e6588001001a315226ec5bd0c5a177a26ac233211201b224ac30907560e8a224cc590e15111e0f99118877b168467c43978846405a04cce751bbe00dc04c433d822a44f2158d08f028d0ab6287857c85531a0441b822d8b8e00ca0eec405151106be0fe8760834f0b3c19a882c8133038c04c806c832b04542bc906082fb0f8461b83dc823b13bc2bb85aa813b18bc2e484a10c4101160fa8240807f17c48a2401580ca018c022809d002a00fc08e81711a9d0476239806502e23b3a01fc03f008a0054236811d08e211cc116872f02fa0194031872522f21b6a0bec065099e3ba208ec46d01b6033c28081a7008a0194031811d1a36067c0ee803f023213742c781c6823b011400a806300ca11b428f8d38807f011400a806500c600fc2388d36807f02740b8806500c6011400a81a708da036c06c80cf00ce016401182a91aa2353c0d78d590a02147c25a84c11a36357401f819f09b6100408e871b032a1ebc24984950ac2184c2988d4d020e0724415817d05920dfc1458d52855311cc032817112463b3c23680650a3e036c0678501096a11cc01c80e9067a386a116c065108631d20d7c0d900ca018c011808300fe02046a98d1b1a9a0aa41cb8282818b162c299409b8a0e148a048c2090bb1011600a81a7013a0114048809b018a11b40b8806900ce018c02c81af096a180c156822d1afe17b48ae42ad80ce01a430184b5007e018c6ba8d9f1b42072c07285e922b61d42116c03f00fe04140e580e5045a0472062c2b102e2041423680db00ce018c02c851f035e34bc68f8d23096a021426d840103960ab469380ed05860c0406285350a6e469c6988493070715842d342ad8802136c23681af099e12d403180670a3e348c0b88d1f1086036403480231a662c442f68d350c06256c168913911f20784309861510b234941d7828a81370244236809a845b1c7c88190cb018a050c06484470459027e2bb818e813713040d74091808a02740b881a7020a005423680db019e019c031805901220ab404f809b0396) (ReplayFast.packedGroup 6 0x226c43d89d90dea26d243dc48704c625b44ae88110fb61e1c08d8a490d4221ec8204a498236121c131896d12ba20443fe878704ee23d45248735188e2a6459490b118a60e5a623c6f5102a2b2a524c273061e292247ac4150b99226e37d86f3137a2ccc08d84230a5108965d7889b002e09dc11284cd090e098c30d8c3718521cd462389e70236319c37d8bf7159216e417d835f11ea1872633cb6b154216e417d861d10221e1c858832318a70d7410482f304b1311e37b86f916b226d454c85b902360a94882861c9137098c00b84cd090e186c8808c2911362ebe62389198dee246244dcc3711362384424811b13cf275c37d89ba909321245ae8ac917e60bec1af895d11eb441419048498df62122470cb310df62e8244dc6f90dee30dc5ab89b515322d64594895d0846046c1b0860719c6204243fc9e70dea26ea424c84916c9212e59886f5175d21264ae842319a22042332c5eb06810a7e329829f0bbe10543974225844a00bc39742258b76177c2ee8225080e07ec25645798a3a062c2be4549881a13b425644cd8b1206244244017875a161c00b86fd00cb005c1d684cd002e019406d85490af20eb46294579875a02341ec84f50cc915261d683a10cd63164266c4cd18cd01961d686c70b0e27d430d80170b0e316434283ad0cd60e8433185570af205d436389f5093602341ec83d70cca0194034918f18ce1524047887f232223d4482884b11fe226c46d88e10b6e32ac17d86910a0a1d343d3487f90fe1be4446471b8e361bb2634cb551fb22d32633c2f30571199617a866501bd318e37d86f3121931866558ca50e3d317608d8cb898b31b1c6594c578d821aa43404c558d5a18125fec4e722991326017914c826f162c2198136802f005c2648bfd076a163c36386db0cc61ba42c783b518a71b1c36d8c4b8d06186a622cc450dea1bc45a94c4596aa1be45f64c09a07e0e2a264cbfd09922ffe47c897f128f0a8449344c984c631144a384c89623443c37a8c0889932034264861b8c362bbe37b86f90de22d7a30dc61b0dea1bec5ff461b96e61bcc5ae44c9875a1b1c24389f50992155430d86f50df62f7c4ec8507023614943ee87ff12ba18744b685b30bb9186e48e850515de2d7c4da8b4f0c3640c2577c6f3137a2d5408d8aee8c371f743eb87ff2076186c36f8564928f098c243897f22021ba434586a90d562c4437b86f915322d145ad8b5905f614142dc89469623311c58886fb17ba2fdc56485070b720bec4a34b1196a62dac5ae8b4b1542141c5884c4796de1bec5fd4c45922631064bf8c37986e30e637b86f9148530de53486fb149530d6016802f051603748a64c3382320c8227dc4fb01bd036e01280db229930a61eb8c20984b03fc0e14c218d561bb25fec65305aa139c5fe4c1d8fbe2002609c6a70c09303620a84070bb9302e16a865297fb0a2c018914c979710642ee4b8b86aa04340c74b119fb20bec2dc9036960f20d43c283050642197c2924aef9fb240f46814a678b76299a53bc21b0bc5299e35085fa94931a0c363868122921a941f14a378f0e0c924f8c033062e275628c868092ff1a7c37449738a0e323c81e852292df010c374495f8b362f2a4adc6f1137925362cd8ee281b3130c4fa40438cc61b6a00bc0170086161c4a64043811a127c24d895b01560ed40c3895f0516036416a804292db25b437a86fb17e925b65b386f316ad25ae57786f315c9259e64f904f0359257e01181f705ea0af24adc587031225367f6857c91f323e437a86fb177923e659c86f31685005e00b85870afa19a447c4947900a204430e48f98d8a161c47c491d969a1bcc5a24913923a29ac37a8a42912f1084811480d901a1d9637a876481b30a2c06c8032901b20345ad487590ea29da444ca490df6299a424c57d0cd21b14659481586be42c2406c6f316e10a961b090b080b310d411285e0802f005c2c386c500b2203434286db054a13042f1480d811a126c4068889090e244c4a384c104c605d462981fd112e21240ad84f9129a20545fa86f117e520562db861d102a1e8c64f8b0b0de22c224a6cbb913aa2ff45f88b0717162d6c08d8421077e3aba4a3c08d0936203444489130dda24ae354892989f2157a493cbbb0df22ce2491cb8d0df22c7248cc6f916b5244e36285871231225e51b8a6514ce16dc30e88150f460e2c17c82ff14660d6c35586a5122501662c386c5075a0e7436d86630dda09dc0c583ad002e131c24d849f011a016434188969123108480b41a1823614a482381a085431bec37b8b40802f005c0fe85870d8a13e444886630db60a8415289230abe1aa437d86f30dee2dca492c6f116cd248e35e8258923b1bec3798a4c9123314c36289191122157c36286db0cce07f42fe90f092331a0c47cc6db11230a8432941fd83fa0b6c145485d88fa180a424c01b03192036068828b005a06321cfc69f0dd9056e085813c802f131c2c3849b093e1b14046828d075a062c1cf839d04ee1b6c33186ed002e016647c80330202010e10c82bc802f198c34184b5002e0194033813d06b61304448891900d2019c03180590d062474021811b10ba212440683610029010e6338c5d18c2315c6318c0b03b6010c16784e101c6056a48ec06700ca31046178c331872046c19f884891232244378888c92331bdc495480d80ce))) (q (q (ReplayFast.packedGroup 6 0x155430d891d230a14146818aa30fc21f7c17d869d0f1a1e9c425c3230b6608242ef470d8c36244c2aa86f50df6046c5e791850a0a1c34623429f804a161c14f89b101f3212c07c89b490971bd442549b99592265450e49b18d8e0ebc0c48c90935f028c612429f901a005c01289130b0e2bbc4b6898b13120a7c105811b0c36268419182fb15461bcc54c429f8d8e0dfc14f89f5175a3ffa4c4c6f50df6287c10586fb0dea046c62387890fe6405c210898893431e243f990170842268437984f916390fc61f8832493431e243c587f30fbe405c6818421123a1544592498ba30a186a4c4c4f9171d1ae635c85d4911b0bdc68947938c1a43e225dc29312b906861b99040804b005c0d09101185222342528025097626244e489c7134226c44e28993041616e44d187890fe61754303897f139512ee00b81a1094a009425d879292df082c04b8c99134512ee614848712de2cec4ff8b271526082c04b82fb09761e2418f835d06c2410c5a0496f9852121c37c896f13161bec509820b012e12ec3c48aad13470bec1af831e932b0bec1af820b063d262e4bf8b9492df1bec5db4793894a009451e86fb14ad009600b81a1111a30a4880802512de1e4c4df898b13be268c4ed89b90846082c2da82fb06be33ac2eb4793911a30a44ca879312fe26ea3c9c487185222344ca86fb13a616dc4d7842313ca1ba4345869f0d5226944e682fb0a0a1e4a4e9c88d13a526be4bf89c0932b1be44db89870c7f26bc31f899e92df22344c886fb132922363638589075e25ba012c1a12202005c243888d004a27645978a0716c62da4211820b012e16d44f5c4bd21be175a4ecc4871852046c37d8bf1173e108c50d8097097a1f3c56387871029266e21180971421009600b81a1111a046c614899b004a121c4ec842313ca1f7429449e58fa212e24ecc97f11c1009600b81a1185222344cd802512fe2d92012c1a1220230a400b888d0236266c4ec89e5012e065c0468c7717fe139c1cf84ad07b200c4012802f003e037c11480b5027a37dc6fd828f13d30bdc6fe49e592fe28824ecc97f1749270e1ae90429337440463a42a5965a2a444fe8607054a082c85d473382362a6c5018b2b16c20bec34882a5012e16e43c1878b0e0e1d34399488da202121c446898f94a627ac5368a710846025c2da84bd0f9e1ff43ed85d30c0e182453a8a4f0aa2408c52e488da202023424386fd0dde1ba432983d90d3e139c080888d01bd1bf637c8a3b148a27a452380970846181c36fc4bd0ae3437c87a41a191f2302c1c881a10ae21a5e4f286f5137115c6252801718160e440d085710d2e121c37e898f0dea26dc2db820b0846139c1cb84ad0ff200c400f84070f9608a47a786df0c2d263e4de884b8df6276237ec9c30dea26ba34bc98f0dea261a31fc20b05f60d8467583968ae3266c37a8990872316241d786fc834306844064341882644720d0c4a503410a7e51586f314390686489811b1816152400b84870c7e068464986f307221b642b883a5202a0ee417c86730cfa0c3c4258097053e2fcc562869707e20c843c487830ffe1e3c101834117de08ac300484b8de62e845d38aa7141a16dc10586970f121e0c38387f30a0a405c5cb84210aa22dd21c8c0171226324c0d084870c7e046c0cb8a230dea2cac1058579002e1b1c42584e713ea12b4018801f082604f4114857d1d460e443718ea099331e2425dc7d10975324e0d0848712261c84511c097053e25b2390cb330df62e8a0d0c487002e302c489863f02361c840d086d90ae2405417c867314461bd45d6c6f31401288e5158a23084613341f8c35d2081068600b8913090e18fc390811b032e068437a8a0308460fc2266c4cd06410fc637a8579002e1b1c50484e713ea12b400f8413080e04f42be8eb307221b8c75741a18af2005c390811b032e1b1c5158a2313ea108c50584e7095a007c2098407027a15f40ba83911d5e0fc40d04a11823612f43e787d50fb61d3c29387339956140c0ba857c8e43284437a89fc8c7f1be4378863f1666025c5b3829f8416108c14f463f8de244b2266c56f0f151296606872e840716e431f861683cb133439081e5035e023439983af0312070c06e84a503f615f40e2902f040619c40aa8167175932462be86698cd21b6a5d6c35707c52aae5cf86f31759283655586f3154e32445064aab94222aac648c20b05f60c8a5d3cb9d0de62e9a221c9ed14de110c52a4c678d5e1762221c0970846110c4ae4c0b802e2ffe27384ad006216c66058284899b00b401785b0844b01340574017875a1b1c00b84cd044a319c4fa8571074a4054187897f17fe0f8a633c947002e08945d783ad099a186c6148c3718ce321e4f38c858dee1be44da4c67a202046c63a88e118ee2a8417d8c6714922d92418c341106242c2633cc67072e320e85b832298ef046c36e86fb17ee2b242dc869b05f60d7c85887830e0e141480186e898eb046c37b86f915322d6417d8691054a16e43c187070a0a0adc5a2487f90fe256e37c895a91372004401878d0fbe226c1914c678412314e17982b497ff034406e82ef095a0ae400f80ae94930bcc10d82b49137197c293487b81ea02ba2b7c7df0a510a7e1cb90df097908965ff8017099a0eb4363822513ea25fc2b78571053e20341318487122625b44ae88110fb6) (ReplayFast.packedGroup 6 0x26c45fb44bd8df22d3c37c8b2915320bec1b086f9175e1234190841d16390c861d7809b12e61f743f081750fa21e3452c84bd06420c7c04781190412071436a85de965f272c15089cb124d2cb641a86ba958f141c5634617883a185a563c41d091a185a55ac7d10fb907065d08a5717ba3f8c5fd40f18382071407880b0955b0074018843a9557186c553c3d7227d29ce52c880b0bbd29c611085e294df2e8c20e8b8e940f17042df8a068eeb16843ba4a6d88521782519ca4306c628ca52ec5c104261782132c2650799296633e85c112dd295e5ee85071775149e2938bba94a713bc2d64a4f936e279251bca03074109ee011820704f6037a515c089005225ba513c4af144713bc4bf4a1b843e0cba509c3a3074a022c5014a118112022c1d24a0d8a1a315a503c3af140600cc0c2896e94070c5418b803293fb022404381c493cb2b241af8b5c93bf0b5414249db8d1e1a4455a435b861e0f5c355898906b5276606e85a693a7101c25649cb8b1a27261d786850d8e3a4232fc5030cbe30cc29949b98c6627d2386c5dd0e1a178a4dbc36106ca2a624d0c6850c72199206dc6a5061e0ebc1d081af01b5266e18783d70745019620384b0802f019400b855b175d080e31b8c5880cb005c2ad806483471bd41018b5881b70dd42ec406580ca036c0d1499793722d724c9cbdd0df62d4a06dc06501b6186a4c7c6af0b8e1a024c4c1af074125be80a83a305ba0a1248ec58d025a14ca477d03b18d1226e33e83a085371e1c3fe83230536175a43acfe50d7518fe31982090bc50fc62e082130bbd01960328633002e16141f845579666025c5054065802e01942c2863507e3247430d4065802e1b441f889e7002e155c2db806507e230dc243863f1662282404b820b13d6107c2ac8b228c7f005c2ab85b700ca0fc461b84870df628745d0820b012e27ac20f85591719155e1f8872488871ab4340441586e218fa14fc29f202d0fc60328c370df21bf430d86f7220230a45008b590aae2a6214dc419023214ca032c637002e16143438c58804b1614287805500a214ca00bc065002e009459f40d98c66303200bc29b07e2019400b86830d8e139c8a68413082a23e434f80d9073d0fc603280170886186c43a8b4107e201946148a9305f6440459e85b906c2005c59d86070d222cdc37486a9166a142469d487580ca1be437d8bba90930f8c1d04815861e0ea2221c06508851f6617d917e8fab141c3c7474f8e9e43d23e6c5050f1f108487c874f9d362002399c505178d0fc631983f0871b10744b940d98d020e3431a80d88e4b2fcc385c6fb16c9019600b80650536036e27a80db011a23bc37746fd8dee1be45ab406580ca005c31a81a289771f443ff8397097612f207cd19517bd019630d868300ca0a6c33280f88d2f141c21085228ccb1b1c898465b80aa10fa328c4230cb518fe11f8c668c2f27943ee852280cb203400b806507e330345fe406585360194489811b0c2e1bd4379896d0c36280410589a106460fc417d86a51531185e14d8065122613e44b686171316082c4c4889b08422c9230bc9d3141501960cb801700ca068a14dc0170347139c2574017890e005c31b86330c6a068c14d9101185225fc1fc863f1326185c4e5463fa202110c30b8aaf172a28545df896f1681185e37c89ff16762cf454985578416181c17d836122f9110e52c86f914790a6e47c81a3802e18d431986370daa121c34b910112fe0fe40d1829b0fb224645d58c031336289a14dc98f132d068e00b86350d2e0fe44bf8c290c66068c620829b088627744e089a51376082c1cb90b71345110e37c863f136d0fe63858724853730a431a8633053618dc36b86d5090e0fe4507898d0e4a06240e28263023221221fcc637054b1be437b8a0083471a5c00b86d50dde0ee431a897f185244042a48633053618dc24381a307f20a94221899b11c1110e63b8b64854b046c37c87330b6e266c15243f9823631d45108a0f13e6289450485b708460bec40a869b06be1e243c187f30ffe1e3c87a86650c2d068e88086350c6618dc36b86d510ea1bf452a8a6f149629cc2218097084616dc13184bd0aae1f3c3e687d502ea1ff43e5874f034643d430b83f90bd2194472d48758dfa27b2390c26312b91a5e00b86350c6e121c4e487210d2e18d436a887513b2276c4cd8aaa93b718cc60286f317e1276631b91088e43121c48989d90e42276c105842321c20e5a4edc0170c6625b2390c0170e421bd4379863516511c8631a87209137046c44d901693b3005c4ec86f30dea18dc50049d9802e18dc505863713a71bec50f456f8ade20024e4c6d503ca1c924e3c23f0c05009637d8bb8802f005c0128587123927162828b4a936316e44d849bf85f626c634d8706923b1b1c37786e90ce2198c654857c91df0f648cf4017802e23e2425c5e30bbe10d465d439185f60c7a14fd0b70649005e0128017053e03e41d78587093606241c8857d0cfe0e8c16e8285135e008c7fd470d8cfa202a151c2a320810e563578356853f023436380250b0e15e414f8685093e121c489861b101a1b6c08d870d13621bcc477884b0a2a1a8c67c9041072a0d7434085c10b7600cc5ac84350406178c4088209146d212e379861b123a461428286951532149417d87d70fc21c1c3c6884a93631c3430d89130236)) (q (ReplayFast.packedGroup 6 0x1ff425d44958612295c5fd90151016098c197861d023220443ed852685431bdc1508c4f04f50a8606d872101b609ec3ba82a1092a264c37d850714962dbc10587650f1e23ba3b2c9050eca2cc2482c905121218d43e88b6b0c1223be2a98b228fa3440457e8652892b1bdc24a47218df6282224ac3090d121dd406d83af092909ee06d802304f62ebc4938c370b6e2a9c52787210df2276c5008b451532082c28287d88e432f3428284fb95922f1c4cb427b8046036c150918f175e1bdc37d8c370b6e2d2c282827b16a62a9c55082fb175a270c3f5848d13f223840ba84fa84f714141d7818904f6266c5988aa108460bec34e90be89f70fe4335858f075e40541d189af09ea3fea150c0db054109ee1fc866b0312162427d83af1456202c80a896f035e08144d7827a8047036c1d786890612008c3e88baf07f2239c49388ef0df21c845ee490b86ee20aa477cbb916b514963fd83051d3229cc29247d180460c2434480db075e0a8437b84958df60fe45a98b6f0e422cc21fcc6350cc9008e1d78189061225bc011801d092a0f642c48a2b0d121b1c36d8635173e0fe20e1c48712b9055624689c281b7156c0aa81c303461b1c1d78b5716c62e744b680db158a2fc45db87d117b2289c246890b14ca0d7c2ae8b8908721074477490b82aa068c47f896c8387155437d815503462d1c2ad81a30df6055436383af16c62cec0e18b510aba242a0e1c1a302aa1bec59d86c7075e2d8c59581890b1215740e18b1f011e10748118ab5097d05562aa815491df0df47d4476588460e5c4c48800838342dc80b41558ab61d945b088ef075e45a40aa880d11f207041fd8507091a29ac187872094d716dc48983fb14d61bd45a28a990b362ef2535ca6b16bd26263ef809a8ecb0c241d78b1b131229bc47f876494df262437a830916c223bc1d78a6f11fe2e8a4c4c309075e2c6c4778b6116b60c241d7898917dd2cce60e9016963704e41bd4a6f875e26260c4898891df156c47749c38d3a14245b848ef8df61bcc5b089c30fa229bc8b48b55166629344068a0b158e108c24685b704162c942eb855111de1fe2537c7d116c21bec37983af061223fc53747d196c20ebc0c485890fa205524e1cb610df623e459f8b2713fe036c5498bcf147a082c17d8bdf166e2c6c4e1831e963712343c487830fe640ec80b8fd9083e2cd42a88b1a97bf23e41d781890b121f425e7c8ff11f12d861d786c716c52626184837916c105562aa81548bb30c3c4c485d8977b2eb460d4ba397be2e8c3908bbc94d72f7c50f85b715962f3c4a88a6a97df2ee459c495184160bec284869d12a2268a5e3c69d05f625425dccb4f0e422ca20e1c1c502d2070a5d6c2fb0d3a20125d3c7bf10012dc681b8fd896c7163c5294a73823208241974a6f96662d545b887211685294e31a89f483cb16dc30c41558b1206241d78a070ce219fc4b79015003a06bc07881e50b5a26c4069837501620d5c0aa81c294371b1c83d896e83cb16240c481e50afd281e2c481891986294c2c049e58cbe209a4e5c20b21b513ee2d1849b0afd13ce27984fa9373182468244b9891a12e24b9c20b0721242e5958b1f158e2d8a47fc37920851c862468423013625cc3ee81750ffe1c8480a4317a0761fe20d8c4230e9d068e0d8861b03620c5c4d089cb075e1b1c40688f9137216241fd8507038212342ae88ff02ea3f8c3f687ff12e610645378943034523fe1d78a730ce627220e0cb290dea2e8a0d8c3af22d2070418486c7233629cc0d88a1a91cf238446dc6f916511f463e89042862f272c46d88f9062e268446d89e503821bec379880d01f22ccc563855d1649236e18b91690381235634c84098a0a42fa18bc9cb081223e42048ba70df61bcc4d0880d01f2242c5998ac7062e2c92204c6fb0dee26844e588d516821a7c46d840891ab23545d386fb0dee26848c78baf132623845638317164523561d789cb13420c245d38a7302ea2cbc51586fb0d3e102447f88e7140e23525d3c3af061206245394b9f99e631ac0e14409875e0c24539818514561b1c18b8408940f12343198973083217748bb8a0694e718cc5394b758a2e315a18bc3af061228ac5978a070c660c5c8c18b750bbd2e5e27784ae96eb06148834b698a2e1a025b0c80b06512cbe09a8227065d102634289b90c6606c4204832f0d0216fc10a4a5981e2013c0e249e58d8e0ebc0e08589137127261be9040936f19cc82049b1a02a33d41d147d182e2454206dc3d701b507060e0858913911c3627784ac8c7f107481141c1986e070425ec99306431bdc37c8b4e8383268425e83210c362a9c0e086fb13960ebc15088e1175e463c55089090a0e0c5c24682fb02ea18fc20c89728c7f18cc4a187d10d362daa0e0c61b154e2b2417d896112ca272c1d789e50c660c5c0ba818503821fac3c3831f041218fc2ef85c1085d0c5e3198a730e1a0c5418b842e8643186c5d78aa7134226c428386f90dee0ebc54c89b7165218cc17d8691091a0c824d8c6f90dee272c59c43218fa2106419047d18e1a17740ba85b3206e3f8a30bc6332351159631985e2897b30dc4d08b2f097a1bdc4c985650a0e1bec37b8baf091a185c59145658dee238225ecb2f13422aac4e584bd15922e845c68a5717ba2fec17d841d0c36026c5d0848d0fae40ec2b285932202) (q (ReplayFast.packedGroup 6 0x3eda689cf350ba23d82688c4ed081a11aa684cc8908a6341e0068d01802620ba67fc4070e1932963168ca4947713943274a2f894631e21b1c36315220d94517436386c60d8451d4cfb823642c2247c055091e08a222fc45f158a29ca67cc0550451325e1bc821f136e0ca436b8c9699d70ddc6754cf5963e00cc091832a99df11fc12f4601843e16ec19486d70bbd117e2e2845f0c0133ae319821f07e23fe42ef832d0816014c091803299c704e46884cd78d8a16244fa4cd18d521ba42d08ccd89de12aa5efc68917bd331e2e185fc9987139c3104c9799de41023a4c2ff192e0eec3a49111070d32f602a8b629637168458d4bc784c60a4c5e34cbb8be217ac7d74cb984fe09cc0114cb3811203fc866479180b61e42658c0fb00c60bb2654c08b05b6037a102c2870506081431049ab83b226aa653c48501f62ad2057c0f509ce131c057801f095532962de8622855b16141564ca381d601ba216c42d2305248e33e866f06ad1c1e17e8706880745dc201456b8ad6188244dc92304f2226a18ec3390639270e05589c294d70ecc53541898b120622201d18f08052cbe1d98b2e993f1b048cd40598c7a016253bc63b14ed326e31c8ccc908718bc42149898b1226225b8c3ab16e1278e04289e299330174862410583960412649c75f0e2a01b4002817699230204836404b8096414a641c5c508c531de1d88217065131d631987d11f4531a62ee83f1085d319e1d886da98af126c2bd4a97810e023426b4a41811202342c049d5958a2752518ca31152e2902628c14b06ad2a5e1b08a9694630d941b18a30988f19c43398116988318cc21a8a709867099c7c740ef81de02c260ec5bf085617720e3c16f038d306e1338a8c9467293c519443b8bc6177c2df843a981718cc21b8a70980b19f4337835497ff05c40b7825c97fb05b40b5825e97e3139c2804b7383fa17f258ccb1916e52fbe2e08bbc830b00cc0c28a1296d3053408b4a938d622da2136c12104d9089e1138a9297bf0c1c763429784ce0a5a5ecc42b0a2214ca5e7c089011640525e3ce411e8e0a447a04bbd8c66177a5b1c08d16c52ee627585ac9313061c4c44bb7892215fa5d6c0d909592e8e16a8622973f0b541414b9d84ce0e125c4c0550bb92dde0fb828896e30c241954b63880e00ca082c10502852d4616e828a968f45940204413882612aa549c3b315252c6658c83bb15b52cee2c4851d030e2cec59fc70d0b012cee2c489b10afa12b40c381fa8e67036c3998bb29527085458f8b3a940f281c5494b3b824e0caa53cc3bf14f12b661dd826715b12cde6218172966b04443404a759472099c53a49d58d622752599c5df0cfa16fc2e0832f1657049c0194b1f86160c340194ac586222b12420c04f10812c6e28a89b0958b0c4c0194ab589d61402555c05f23692a4e57683c9154129fe358851906261a02539c6b120b529be0a7835094d704ac1984a5799ae157a515c3bf078229fa285c0610a15289e56f83c91525281e1e083bf1515276e31886c30db507a60f480de9387163c62849b18b1215ea4d7c2fd05f62a0a4c4c51d0af925862de89238c62328a262c4c50db523be6a5831e91cf16dc877477584c61dd20c4c1890b011dd6243861c8ecb1014233474f85b20f8a2a5c2fb1395149e25d83288543108c15044fb9666026a0d1c5050345132e06985ae854310845bb41c187b21baa0d1c4210c121d3a06dc5070a122ec2011c0230346070406d86fd17e5070637b82a10047036c5d780db0046186a0aac1c1063d008e27d86f90eea132c01185b702aa149c187866b05f2036c5278a0107f2082c473831f0eca1e243f990ef0a96248a27dc0db0c36055406d84cb0a4e0c2453484fb0045132e265802282ab055406d8bae8eb3082c641901682ab1bdc011854f02a91b4620f88e082ab008c2db8527061e19ac17c80db0df6186c5a58aa107f2238426581551325132e293867f0b1a0ebc36881890b02168c096858d0a66071426587588eeb149c18489608a4f036c5d7802311de149c3ba80db0b6e262437c8a010416153c3b2c6f9169e2aac5a285090ec9262601188ef0a4e1dd406d84fb8a9e2f742db8bcd1556142427d422d8b8a08b2477c6d111de16844c4498f931e00ca4c4c687075e143c0c488ef14361ac44c445278046036c2938c36932f109c29947758dee1dd24c4c3af031226c23bac0230a9e1dd23ecc5930dd11dd606d8aab01b61dd43ec8baf12c2008c34380db0b6e1bec1fc8b4b1542238417d815492c3036c61b492787ae1aac2ec490596a60d7c56047d98046163406d861b132606241de87d891df06243ecc3af07461a1c28786d1140e1b9c50d47758046149e1d7813906ee0caa25dc211043a00ca22cc6af047e171422c8600892b0b7c301435b8d620dc482d402381b6186c01181a30dfa008c150c1a301b61c9213dd0851a09008e24a82a10a4e0a8401184bb092a09ec3ba80db075e2ebc37c8c370b6e2d3c10585070eca0d6c2a08c288ecb2a6452786910fb1149e37c8a0089770a8406d8926892b09ec35486eb0542036c5fd85b7177609ec3ba8a57143a25944b083d715921254534820b132e0bec3c487830e0e1fcc34d839717ee2e8431a87d0892b0a8406d8bfb0b6e2eec13d877517ba28741d7868907f2239c2468423092a05d464787eb0fda) (ReplayFast.packedGroup 6 0x3b6c19c8f528f9318cc2ef867d0cde1f2440ad04101aa0f740148241115e242444788cb12ee0d7c1dd8d608f930354045808907520f8c82190a28edb3bdc6a147299a5a17b469145d181aa457c35383e28aa334942a88d21051e349a2a8c291052636120cfc19f077617b46cb4493812611063198652812b03540148241012a366a072c0931cb6039404a8974833f022c0448dab1a7235ba04ac5ed0129024e0498441033d124606a83dc833f12444b880d5011602240cf89770926154435385fb0c0619f412586530dae25ea2a8c0d507c5124e7d18eee89230354043802b0032022c014808922d20df403d904102de19cc350816302d6156c0de83e30752090421f8491092609442a885d110b625f44628d411155174630485d1114222e41dd88d28aa3021c04481bd1152215c70788c28927035c06680190052096432982290c7a1402248c37d02d64104339837b065a1b5c83244418126461422089c712ed11064b8819f8c1201ec48a4181811602241eb88148127024c083d1852145024e0498441033e02542f6897d0dea23f204ac0d5005209040468d9d09b6021c69180891aca022c6c98061030236842f489750c4a18c4317887112360f8c0838097012a21cc6cb419f81aa00a4120808d0116067c6ce81811b4217a45908974833f17b48b48976820f02246b28107021234f40ac8d5082cf0234045862881cb229c06a80290482022c0728167030217b4455897d079223120c0cd930c2a36820b3cda70c2a375a072c0d5005209040468dd11aba36740cf833f1155024e049872901aa0f8c8c28eee81271ca42208061011a021c03e802b0032022c0448d911eca05942a8849118de03946a68d1b1aa6357c6ae856309c210040498493096a12dc6ac84830879024e165856307021f243e382310eda1d1c39688450302024c007882281cb3d940b2855103ae1794030808d010e01f40458089126637ac6988d731b5e136c1c082cb15b21ecc87490ab21da4034072819d1afa059c6a34ad9811a37ac20084db00560064229846d08de37742ad843e9267075c2f2808d00560064045808909c214dc56c8d711b5a0e041658b4708ae11541fe846d1bb610fc744854d12652d1e046808b1b5a021c69784e100c201f43d990e921fa43b476580e71b1a093c6dc4ad98bca021c04488130f6642ac5a38ad91a3a0e040848844968f204c3db87a9201e14dc27081d7011602246b381090ac6449c69a83c90b3d2b662f2881321d213840eb806100fa02241658ad921da039c6b482490c0515462f2808d011237446b684911aae2b646e94491811a035c0158b47019a022424885ab0b5a161c2a8850095b30744084853710261edc807814290fb2b6443e4d918e523bba4b2c3c106be36fa394c7291f450e960458089075a0e92394c0d512ca410c394888f19c2271c1ee472992ca410c39489c7115d1ca6394896520860d7c48447298e5225948218981011a022c6d28dc50c2a372a670c08b01120eac670496586fa259269ac08b0112359c6a98daf178f204c86b884492cb1ca44c080870116180c1228249056621e44b28bc70c2a34966928d83052a368a5e3cd351b7a0a546c84965811a021c0458d2f178e36b2394c6a70b8617ea220c729125a110435389649a730e046e74965811636ac0468de31bd217ec30a85c3130124b635089c88e5339c4851837d1ce511064c289710e52035c046802b003202244b28d39092216ac2c38e891242110449684231bb134e60448d6f011a379469c8599129e24f473ac5150b0539ce82080d500521a941208d9b9bd217ac6cd4e7192ee03540149185048222ac6cd837d01aa410c6e183e3066a373a737ce5b011636ac0468de31bd218544c08a6712e9212e31c884a863300c401783189ccf18e42ee49f58c6e27d24abc58b0862255c64d4e63805e146c0c68c789cbb0eb472e8277146d3976019818b1425396e045808d157939461d8821705690ade2d082b69c971bdc5a24e478dee2a62722c42321e9390604480de9c7b38e45e64e3b8aee169a71cc6fb169538de3798ada9c67197418f4c718f3201ca268c4d118e1389e2d286e89c371bec5fb4e199592379e37d8aa09bbf0bc411d825e84cb0b3c19f82650465372617e8dc784ce0e2a077c62b01dd370631980ef81de194a6ddcf5d1dc20cfc7d24db78b86188a6dac0a1057936ce34383b51875367e29f87389433007450c4d99843618ec2ef49d593aa00ca62dc4ef18b5363e35385fc9b131a1c36285850db503be4bf8afd2089012602480ee9b0f408c28290349aef0f2417f83849aeb142484a4d6b8c6209e41d283a10cfa044c04f86269ac716342994c1186d630426b0cf9f0bda3d626adc68906561b343404d55859e08ca574c08301023c1254ecb6d15d20f2454e41a989c606a26a7c0e300dd352e27484689a93107c2e94d45833e3dd47e885f11fad067e0cf8f6d0bd23dda0cfc5ed0bd63f4a0ccc19f033a066471b419f9c4e067c77a4d439c0a3a7c0cd8e969a830f2471a4d3f92e221e4105888e974716f43168ba3060534ee83f82829a7337942b18de29a6f102c21e4d33a0fe1d724e9c4e713a534ae0c68d29803634a21c3c2ff070d0b9604180811c4107c60f8828f05c934a6017843c9a3f020c160828f20dd344e16082ea8ba3344c2f68f4b0ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2a56cc2531bfd050e00880130286423c0bb47b98f6e1ee4807907d0286003c0bb4ad5832e06320e6c1cd058a1fda3ccc79922a50b2e04182cb21d903260b18d19017a032426c814f09aa2b3e4ba8e0489ab0ccc6188c2f08fa31cc6a584631c0617943578411007a0d2426a8df885930b0c1648dfd22e637ea41bc8371e192aee0338c31185e453c0368df7006a07d401e8033106e380a558c1cb153b058c6f84a878bda382a542c03b18d92a0e0b78d1894f30a3c173497d87ce344a3e2c5e90802185440e90730f8a14dc8748df11a2e11cc4be4a67810646ba525cd0f1be5281e04180851bf6381c2738ffa93a70b442f884e30456111430188fb04a637fc0b781631bea37c407681cb067220b23dac4c113a5191e0498e0a883713047014145817217ac49a87630f5a106c30986151c0e051480c460f8bd6024c16181ed001600140f98dfb05ba0a14145828d073a0b9c6f9877d223e01bc68c860f1c1213940ea81b88c1f0b74658441b8bd60b0c32386dd083607cc6fd82dd140e08cc19983e2883717ac16181770ec644943da877d0836183a503c7630f6a1bc4307494d8bd60b0c0dc80830102002c6fd8df313a205dc1ce82dd051a1d8c14387ad0a93184c32441b98586017c417871d232e43640f681f30f5637dc1468dfb0c9206e4686875d0c260e644b74145818e012c07f8df50392073c503404b881a13b403485eb01260b0c6188c2f1ff637ec0f9893513a21d7c3b190ad051e403c3d6870f1bee192430985490982380c62f8d1908fe1d14129894d202614d428a8dff1be2012c19c81030289281e70485771be527f63dc8717213a345a4c2c97b12fb058c68c497b88e6382a4bac4e31c19259601f8e04929b150c3a2494b8be20ff4271845690830aac420494381be24ce27586e892370bdc07d8260921f0f5c37549018c6e0bcc72847258dfa1c92390c721143923f654e8b1507762b52475cacf16ce0eec58748e591ca2a6c1e48ae691cb0f041df8a8491b32a741e083bf150d234e022826091a3281c58c48c995320f2457248c5918a0a4c1478e14918b38441488ed291872d044dd811b149522fe45f8f39058a3cea45fc2c105963d1245cc053027922de1bc82ba91670b3480548ab81ea134c55a48a9877e0f04541487d8b56039406f40ef939203bc43e48a1878229e244fcab115ee0eec5a1489595f62aec1dd8b4c90fb1a8c5dc487390e62c9437d8b8e90e71bd43798b1c8b5315542d4450d99e210e2077cef322ee03ba084c5bb22021a9c08485fa88871434221487186ba097a434c13910d121b611f825e90d30ecc2c689fc90c70db466748618cf619c42fd44938c72124a427c869109e240447588d9116e216e133808d010e022c04480971ca63884246817911911f2637c8ef31201024e04987298df2429a249c58b08622a5a1d3c08701162bfa1bcc01900520bcc11441098e4e250a049c0932145039636280d7011a02245db409381ae00ac049855d0aaa118a04ac63d1fd5024e0498095230a242204ac093230a426a049c7290212338404988cb118a325c46186090aba22e2049c1090e52024c03580e51212025447e40e58e520424049806b0f92426c04ac0d519c20f74014824101ae0234045808906f2410c12e8493042e0e9c82086a321921f9c2d78d45012a3f142b180e510d91f2606a810919c20f7439480290482024c035897711560de41dd825d0f92085c438826712ea215e86490408e530424394882386f23d92249c4932116227a249c493077622ca3e4c08701161f22394c5e50212338404980870116232c4e388af0c0618443948879092224241dd88151302099c3e4c7c91c9d2056046808b22851f2601b80e3011a022c7c38c6d1f091ca6043808b042e31dc12482b28c2319cc33e85fa8ba300dc3088d4f0f6a1c62151c37104c109a604b84be833f099c8888fdc8213024c851837d230a410c1348f6501aa461482183e3033e04240358019011600a4044824104be097415182f30452396c04a83a7092621f44684493877e0f0444c43a79e1617b477e42a38dea25f2084d16906fa04248c28269921e067c45b80d507c2035c01488a7113e41041e486a10d461f9c12085af11ca253447541098dea45a41be819f021222520cfc0d50116022467e83e3136e0ea2084c37d22d203541f0918511a2016c046808700fa022c45388b307760d7c7d08f9f1dba3e04730847309b610040e8810901c600dc8c382690f21041e364829681cb22fc133894a812b02542f585e91ea902567c985ed1ead024e08380930926025407282510c2d0396072861704861742072c6171f46093c10f8a67115e223c48489651309025624980931cb60354043808b005209041d387c9054612448518c97012a205412780e50e52208c42b829310c2218c0cf886890af362c2f68d80904736ac2f68d9281cb124404588c5115623f44ba887104ce0eec6d34095854612440498493074e02540728e6e8547024c24986330116022441190a3075219cc33e82a2904703541f19169214520560498493074e03540148241208622bc4bb888f12120d7c6ca85ed1b851f261798492874f022c04487c90e02366412a867d0cde0e9c40a47c981aa00a41208e5b0116094412a87c9192e3384457898110f2232c4bb88a70922099c48483bb1ac2) (ReplayFast.packedGroup 6 0x3b46fc810d1be60d9c2f884e30969044670680270042077c06f80e101da37e40868df306ce137c0888e050be212d2088c1510dba383426f80270042077c06f80e102fe38040768df900be04346f98111021e0d9c0178c31185e075423584630bca1a9c23686810b86382c4f1864d039220646fa912505d205dc3078dfc83ab054436e8e0d09be009c01081df01be03840768df900be04346f98081021e0d9c29a901b1c1207542b180cb0f52167a0a8ce0d09be009c01081df01be03840bf8e0101da37e402f810d1be602040878367020613cc70283ff02a2406c1f28e0906fe0754854884487ff13cc7028e0d09be009c01081df01be03840bf8e0101da37e40868df306ce040c017846b0bca0ffc57344f39c1a03b46fc85f1004e00840ef80df01c203b46fc810d1be60d9c26d84b59602261468443ff80be02040ea882d01960ccc3a383e506fe21120efc1df07fe37ec26c80ed1bf204346f9836709d213ac7028e0d1c1217c40ea8a6683bf03b4086811109d6139c2c181df0933346424bc0e90d59077e6f984e71c0e13ac704856309d238340b781bd0c0605bc6fa8df909d238142f889cf03be2f6a1ffc10d1be61ecc273810d1be602041b384d901da37e402f80cb0e8e383487690e9020600b470383ff05160dfc4228e0909e238142f88401130a114a1ffce071c1a1364040836700be1cb4118871d0f56184c3a183ff0ac638242788c171c090ffe26c802f0036126424b840107fe12d470290b51c0505fe0868df303a60ee40768df9021e0d9c0818021004e00b470684f301c2037c27484eb09ce38147048e070be21b942b1817f10361f1c51d881d0c261f146fd417f89d638242738e070ac602f43a387a902fe16740ef86ad82be37d2279ce0d021a37cc0e980ed1bf2017c04083670d5a1dac87690e909e614d42a18e050be2340422b44f3821a37cc040836703a603b46fc805f0ed61c743d58aff1c1213cc587c5eb1c1513ce37283671476184c2794aff81da37e40868df30102074c3b5802f181e284e70285f102ca069c6ff476b821e043427284e309be38247028e0720363442356ce0d01da37e402f810d0bca1dac33786ad0d4e13cc50984d909ca2b9e2d68e089427184c2f28e0d1be6074c1dc808106ce00bc00d8021005a1c743d5864f0dca38242d684ef18b618a436b863114260a0a279c10d1be6074c1dc80ed1bf2017c0878367005a13ca3b5c5e51c1a04346f981d3077203b46fc805f0222043c1b3802d186230bc34085c309e71f146fd81f307021dac13886151c0e299c087810d005e008401384d909ca138c2568e091c0a13cc80d8a888ed702041b381030ed643f43a391350306138c26f85611c0a406470347c58516452414240ed82960444087802d186230bc12080ed1c0a1e5e2fb85f90d0103b601682411c1a17940868df306ce2bfc07687971a311ece0ea84eb1c111e5e2718103005a139c2758e071c12382c200856308e6114c3e287b31bf642ac8d3884509320dfc57340ed9c1a138c0308445010205bc3cb824d1bea37f46ff81c907e603b438e90c322292bfe010802701be2bfc013802101be038401682411c1a138c2f2810d1be602041b38b0f12f643aa587c0270042037c580c1c915ed2b5607d8d1908e6454a568c97b22a52a7e010802701f60cea541c3d31bf90d9e5418e0d058e37f41b38e0a953b38244228e0695370c4c086834b150b45240d783a8950737e4516c2d11c1927ee37488778cde18823cac2d10a6e17c458741e386fe37cc56a81e2802337e40f78e05007e1d7c3b1900f0f7600443ca8e090a6e2a72008c4e30be2115c008887713df1e547044877823e2a72003c763215a1eec3878453000e01ca3cbc24b0c051e5627580fb00c6382c04980df0f2a0bc46fe4795994e18d41718652881b2a7c206840509e214fc65385a70c6a161c26b42b1867e0ac46aa4781a0fa111a3bfd07f05151da6145914d06fe2c02242c47d197d115607680eb150637d2226c4e309ca137c7028e091c0e11f46cf43e98a6e11521e8c4e5049609346fe8dff058e03b41f9878122450f3619b8145849237fa034c24502e5012e034809301be3fec15f82df05b237ec6fc8dfd010607cc11a817701d6455c3b181450f5a11d45688e030c2a381c0258ff086d317a42398c7108a90d9e04980bb057e040489b83d309ce38147068e070bd2092c68c8243150a37da174c0fd162d0b3e2f48e0a828f0cdc0b78df507d2072c24282e91bf207bc167822f0ebe403c89d814707a214d429b86dd17723822174c33702de37d41f483b9041204fc1ae824b1bfa0ba41b4867d0402301419689ef145a0a3c1058dfb15360b6c26e828485d303b4162833707d208240e5828d05660ba4131877d0ef21dfc86587950f4a1d543b48367079a21dc0f143699c160cdc1f48c6f089a2a6c547860d10420da43cb877e889b03b419b83e9039608fc2268dfb0bfe0dfc632913b0efe2082226c061051e347c4fd844d140931be1048bbc976f09346ff4ab39566051a5a3c46d08ea11942028e02846b17ac706400f83ae017419f8b4121da446c892800f04692d06004800b22f52cd604181f322ad2c6615f82d705b237e470081f3067e2c3e11a908f224d2bfe07d8d1894f30b0453c4afb8696054c0878b3495ef03fc6fa4ae78c26)) (q (ReplayFast.packedGroup 6 0x77c4d5422f9c1a07446fe810f1c0a01c46f8810306fe08bc16c8e01067e44a425989aa845f043c7028e0d0be201c46f881d90a6e00fc6f98367004232cc70387b9102507ce12a8d1883ab17c406541d188aa06e60388df103b2043c702853706ce060e54380cb9912341c22b403f9c1a032c6fc80711be207440878e0506ce17c4271803f030637f422a822f067e0ffc7004183807e03740878e05019637e42f880711be2074408182d505b237ec70081f316320e0419f87950a6a205c704875b21560e0c0c1403f821e38140658df90be201c46f881030042009c0dc803f01c2053406f833f09d6139c7008e091c0e24ec5e3403f821e381427180cb1bf201c46f881d1010201741b3871d20fa0cec6fe81d5007e05fc68c433b80e237c40658df9045e0ce46ff810f1c0a138c0e883670102017438e907d0be2093c8a38df6845f043c70284e300e237c40e883670102032c6fc85f1105906e60878e0509c6032c6fc85f100e237c40e8808106ce0ccc416814d821e38140388df10206008401380e101be13ac2738e0910a2381a065c10f1c0a01c46f881030042009c016814d0196038422a8dfd05ae44dc181824109ce383470483331c0e382c2f48850819708bc0388df103a202040878e0506ce383406582df1c0206e419b8dff049a382c68c85e922e1032e04080711be207441b3805d02ea053411780cb201e043c7028103005a09041998313223626ac08b85351c121474802422f821e2b3a0a6c17500e2043c0a641b980e237c404081d102060d9c64c414d988e18442fd867b022d043e0388df100ba0d9c6188c2f021e08bc2f282e9037237e470683cd1be602040e8833b0e3a430c3d5814d1c0205446fe9115078219320a6c0711be201741748c2f186208bc0dc8df9079a37cc0e8836701020cec38e87ab226a42ac706823d0bf217dc2f2810f0666040c017801b0042009c016847b06fe280c4f887970a3a060c3268649029a184c80c86dd0b5e2a7219dc22f037237e411e8021004e038419d447b87ca1b74374864d09e21eb406f80e10e590f3608981150f2d06e61e68d19045e1794087833300e237c4017833f0372380405c81d903a238246f984f11a1e37ec49a90ad0e1e454c2368a7a8373009c0388df1021e0cfc7008367045e179417483ff15060d9c22a82e9045e17945338dfb00e237c4087833f1c020ccc70681b90102292a1ffc2d905ba37f46fd845514cd0f3608780711be20f340388df102de37d40e582e9045e2a7c2f282d9047a0b746fe8df91bf6115459a43cd9c020cfc19b8bb71bf10ba62268e0c83e301c46f88021004e07c2117c02f09d211f423241f195fa04047009137067e37e20aec3670e6a37ec0418790821f13a40388df106ce00bc087846308ca14d42f2815d1a3205bc54f8df5039608f45598df882bb05746fe802f021e118c28c853508ca01c46f881030a7e38240ec8149201e11542f280711be20d9c6188c2f192637e43cb81131c1a37cc2728c90821f07c48078715090234641178df905d237f423d810f1c050ba60138c7c845f120468c81f1201e1c5439e907d08da0d9c117815d1bf908be6518005045d07c60388df103e2380417480c7039637d40b78d1901fe044470642e980e237c4081814083e301c46f8810303ae05020aec0711be2040c017815d05ae0b6416a8df91c0237ec23e846308ca14d42f2911703bf423c223415d804e0f4a0a8c071079a37c20a6c4f109da38242b18e06821f317c70540ed867e08ba038ce0d01da01c46fe82d505ae37ec6fc814d0eb6043c2f28934821f05343ad80ed00e237f416b8df905aa37ec0f9896501da01c46fe82d71bf204346f982d91c020b546fd8381021e0ea406e802f08d6406c6458e091c161b942f58b14829b04346f980ed00e237f416c8e0105aa37ec1c082d71bf207cc0a880dd06ce040c01790fd215609c40c186130c2a15848a68e0680e3053470280711bf203b406e802f047a150c235414d80e237e40a68d1900b604346f980ed05be380422a815101020d9c271871d2186077c1f683e71bea05746ff41df88aa44520a6c10d1be603b40388df905be380416d8dfb070238040b78df507da11540f882471bed01c622a815101da04346f9808106ce01c470484e5029a34645878455232e299c6fb8dfb05ba38040d38ad883ab11542f8919713a637da0a6c15100be04346f9808106ce1c7483e814d1c0a00fc0bfc005217105360a8805f021a37cc040836721da447c07680dd005e05348a9846d08c501c6226805f08aa05440868df301020d9c38e90c302fe38040388d1902de20846fa407182a204346f9808106ce03b406e802f1426151c23584630bca11b4038417f88aa25347054151821a37cc0e486ac8223012c70540ed8042009c0ef80df15ee05447028e0d004e00840ef80df005e03b42728e090a8e13fc54440ed821a37cc0e481d50222381c70680270042077c06f80e101da37e402f808106ce040c017802d01961c743a387ab02fe299c3278dfb0c261da20eac1511c0a044470385e50a8634420bfc10d1be607240768df91c1a1b7458780ed1bf2017c0868df301020d9c013802103be037c070871d0f56032c3a381111c0e38340bf8e01020600bc416833307ca0dfc0c185610a9245320a8ce0d004e00840ef80df01c2) (ReplayFast.packedGroup 6 0xafc22a82e302de37d46fb811f1bf20934654823d1bfe37ec15983f3017a020c147872310ca43643208a04823f382c15f845502de37d42f581ef02ee2744892828f0efa37ec41082dd1c0102e605c818c80c338140308e0b021f17a470640619c0a047c6f880fb00c6043c0308083010a23ec6fd8e0709ce32a4301410f89c227ba030c16f1bea04fc70082c500c211540e68779021d04fe03080fb08aa382c0b78df500c6281c70685e9058e138c087877b0ef2469c3e087f70c9a073c0e486dd1c1237cc7f984eb023a15847fd8e07103a37ea08fc0fb08aa382c0b78df500c6072c08f8253049a37dc6fc81ef145a17b40bb875f0eaa04fc7008a0712ea455a09fc1cb08aa00841f6864503c6099208fc45502de37d46ff83f3023e380409f8247028e37da09fcdff1c020cdc0b78df5039604fc7058df906a217b444e81a7056201ec2258a8e823f0b8c08f8df904b2274c706411f80c603ec5038e0b012605bc6fa82df196238241e88e0c821f11540b78df505d60fcc0b08dfe817b05bc5588df48177073c6fa40b986fe3192035c5bd0bc1001e04984551bfa01ac08a83d31c0a11cc0748df5017a02ec6f880b90a6e38240b883031bfe019c6fc85ed0672001c11940b99be2024c22a8dfd00d604541e98e0508e602f405c80bb021e382418180671bf217b40a187b908a5043e6f8809308aa37f4035811507a6381423980bd023e043c1f480670bda37e208fc4730f6e1eec8078719023e000c03941159a3211546fe80e101ba0b5c16a8e0d1bf237ec2f589350ec61eec08a8e0500e210041fe8e071c0613042418500822b346424c8df108aa37f416b8df905b2380419f8e0d0bd60b546fd8935215a1c3c3af900f01720ac40a08535000601cc236847503ba380a087c0e1012611546fe8e0d07a6037c70284e700e2100470340cb87ce4452038c4731a2d01760338ca91bf61c5c861870f0f82016c04980df226e0b7c6fe8e0d1c02115426f8c7f222a0f0c459403f918e37e2010c10f1c0a25d4706810f1c0a05446fc85f1022a382401f814d00ba01c46f883670042009c06581cb18d637d201fc05d02a237e40878e0500e237c41b3803f029238342f8800f1c020b746fd89350ec61eec838894b1c0e3fc4701414981ba01740a88df9022a38240878e0500e237c408180b908aa37f40f882d5029238346fd873d0be21e0201fce0d02ba00fc6f981151c1215dc703856100ba05446fc810f1c0a01c46f883670be2003c8398e010c2a0b746fd415d81ba017408a8e0900e237c408180b908aa37f40f882d5029238346fd8737234e057202ec1511bf20454704810f1c0a14d402e8455029a37f406e81f105aa169c7068dfb0be2111c8d1815c80bb01c46f88535022a382401f8df30042009c02e81cb1bea31ac06880dd0b4e061c0f5405d82a237e402e833303a238040878e05150e05446fc803f1be60d9c5338d0f1bf5017629a805c83a301c46f8853502a237e419f805d9c1a01740a88df9021e38141b385f1105a043c70281511bf217c408a8e09007e37cc0178021004e020c04288fb1bf6381c2778577229a037c265861f182501760a88df9022a382401f8df3021e381401780dd00ba020c0428dfb1c0e15dc8a68e0d0b5e187c2f88c1311f501760a88df900e237c402e836721da4494706810f1c0a0d9c2f8823282bb00fc6f9810f1c0a15842bb881d1c0d05460a882db1bf6020c1b382d71bfa11540388df100ba0b7c70081d70e5a08c470680dd022a382401f8df3021e38140ae85350372169c7038561103905760a882d71bfa11540388df105be38040eb82db1bf6020c0ae41b989de38ea0a8c1151c12053401f8df3021e38140388df100ba0d9c010802718d613ac6fa80df039603ec68c81510a6a169c2bb8e07010a1fdc3878ad51c15054608a8e09007e37cc0878e0500e237c41b381031fc2142c04284711c0e380c2bb8ff0829b008401380e105d904560878e0500e237c429b81b91bf2383408a84551bfa090c1258df71c16346401d8368822b00fc6f9859302a20454199802d037237e416f8241029a37ec04180711be207640878e050a6e05761b381031fc105368808c8c822b06e46fc815105be01c46f881d9021e381429b803f1be604540898367020600b46188c2f13561cfc3dd814d2236020c042800d1bf6381c22b839d0bca07f4120861f069a1a020a6c10f029a38120a8c1b91bf2043c7028e0102a2057422a8dfd05ae053670682cf02990576700815d021e381408180711be205444d5873f0f76432c0dc8df903b214dc01f8df3022601741b3802d22360b2c0068dfb08ae0b6c2f282411c1a0d5466a86ab0dca24fa0aec151021e381408180711be226ac39f87bb037237e40ec853706ce09240e88dfd08a21154006911a82a306e46fc80711be207640878e050a6e0d9c1998151066e37f46ff8455049a09140e88d191bee00ec037871902ba1e443dd85e51dbd07461268e0b08e634620dcc1b903a237f40878e051c1a17c40ef80711be2076429b8367020605345a0911a837306e46fa81d11bfa043c7028e0d0be201c46f88367067237fc11780e903e508be0ec8537019506e60e88dfd021e381470685f103be01c46f8822f03720534199833f07ba38020efc10f1c0a01c46f8810305aa0b646fd8e01067e))) (q (q (ReplayFast.packedGroup 6 0x337201ac6c50b0e00863448c66802b18ec2f04013876632b2008c2671aed003e2518bea801b00cc7ef84271ac5002e26b800981ea02b2003c3af0d8e1a1c61d4005800a3dfc1498f48800b0a541488f428007131c3a88cf2800300546fe805f05d200fc00580051bf2000400a8dfd001a37c400380e10022346402d90b9006a000c01e803b1932380c6fb8333004100060068df1000e038406880111a32020c04080bf000200246fd8df300da0e7438790bd13060502002c00b001a37c4003800f0026001201fc007001a37c4009c1cb15ed001600a8dfd001a37c400380e101a6004468c805b0fee43b485c8aab0e1e4494002853522a605dc236844f0bca11a4702400f801a37c400380e1002234640418081017e37ec6f9826b2119002e0068df1000e03840088d191c02075c01f800d1be2004468c8007001637f407e8df51c0203841218df70076209403680090e1e42f441e81448017001c07080111a3200346f88e0103ae00fc007800d1be238040eb80111a32016c00380e100161fdc38780131c06012c01a803b1bee00860fa800701a2033c06680111a32008412085e500662d8c2028e071c0a20a4705404b801a37c470081d70022346402d800701c2002c85c40138022346401e804a801738040068df10002002400580131bee012c38790bd215a03b46fc8245107a37fa025c00701c200440368d188027001c7008af7002234640408df3010a381c0048001001a37c40eb800701c200841f68713229e065c3878715031a027c3d290bd0eaa0dfc704880903ce16641e7400f9c02001c4f4800f010237cc0048333001a37c40eb80070022346401080ff1bea0fb40a087530e7a065c24580b8801f00346f881d700223464199801521aa37f2006c0070202004c007805d0e1e37f40258df90586004c29a8a870a820034704405d8022346400380e115a1012e009800f000e03840088d1900961c3c568404b82ca004c0a78dfd0a6a012c704805d00bf0b1c706405d8022001c068800d0bca234a006c4e10f62001c07080111a32016c22b800d01fe02ec3fb404b8042310a009c00701c203340088d190042054c00a8dfd002637e41a58347069e0d247008dff058a0f9c3708aba8027004c7028a87002a37f416180111a32004c702802102a6032400380e100c100560808006802700840a9800701c2034c06780111a3230c4617810108fa13546fe8a891a960b2416285c50d5e017c6fc400f8a863812003ce0b00ba003c70380851c1a005470284e905d2001c0098df90586004468c845500b617ac0258e0100c6278c63f882d07821de488a40639c0213a40eb81db1be2382455f85471f4616b202ec01508fa3812007c0151c0a121400985e510ba004c00a8e05000e383402e8e0105d237e416184550e7214d4007806280bb005470284e905d200440888d18802b008403380c7002a017429a80c902a5019e0098df9150e004468c800705861154030c0611c15017603384db09c2381c02e8e0880cf001c0098df9058611540c1405d89d6004468c805d08da11c420d850080bb001c0098df90586004468c84550352383200ace0d00ba17940088d19000e004c6fc8df1063a0b0c22a81a909c6075400a8a670a6a14dc6fd8e0909d616b47fd8fa280bb001c0098df90586004468c845500b638342f884e311f605fc417401380e2001c02e82bf1c1a0b6c6fd82df1c0201bc23680dd08aa004468c806700ea020c22a80111a32016c89787af0f821fdc32581db03a61b741e58e091be616ac138811d0ac2004c40f8e0680cf383416d8dfb05be38040088d1908aa11b40338df709c6381423c8e0b1c0601cc62f406f8022346422a846d00ce37dc30986151c0e1ed4701803d00de01ce38b90c312fa09146ff4067807601bc38b90c314f1017603882db1bf63834003845500223464705805d1bee1c8c53c86130c2a1df4703911f0f6a317c701405d800e01c4705805d0022346416f8e011c1a115411e8245197e37fc70280cb08e6430c4fe405d83ea001c0088d1900e20b6c6fd8e0d057e037406a80670042381c30a805d18be380c02a8033080a102c702862908e617a411e8b9280e3019c8678e0700e601c4702407380ce13a432380de80e3004468c897b1c161004003845500223464706879900e1001e6fe80071c15018e2a18df0800f024c00380631bf231f4274810f1c09018e11a80078806383404980111a32001c0318df90c0602f48d280df1bf6045416c8083126a380489290ad0e1e454c0088d1908ea380c393844d10b23822031ce0d0126004468c913700c6381423984e71c0e100403887bb0e32090c6fb803b00e5018e16b809307a5001e049811f1bf231f416b82431bee001c03180111a3200ec63684e71c0d047e70680930022346416880bd234a037c6fd8115126a42b4387811f1c0a138c030411f802234645a380111a3201bc01e8ff51c0502f616880930022346406e84d9000e0184031c3d31c0901862398448800f004468c8497000d017e57d8e008023382c049805f1bfa004417883d28023017c6fe82511bee092c0088e0c80bf382c049816f1bea018c22a80fb00c213a423f80df057e383408f824704a637e46ff805f0bd60fcc05e840d222a38243be90c309ca4494640871c823f382c706809300c603ec03084e901be) (ReplayFast.packedGroup 6 0x323aac40312851d4e2018e5c8ea3100c65b4747880627c239fc40318e91cde2018dc08e63100c5d1472d880628da393c40319d51c8e2018cf48173100c05c4185880606120f4c40303d108d620182348e3b100c5b142278806089a38cc403163d1c562018ac48977100c25d47138806212a154c403055110be201842e8e0b100c8d246e188063fea35cc40320210bd620182f48d5b100c63d467988062bf210ac4030429037e20180de8067100c019467588063f7a330c27909b21ba2328c62b0461193e2e48b748a4f149c313464b861e0f5c664464986120ddc63b46478a0a1a642da90be8c8b413c4ca41c988063bcc25180c90c5209d427e81c88c5318d425180c90196081433785ae8c1f1bbc37486710cde1aac2be8d0f0511151e3288b2c8717151c3ce838a8bf319cc33e830b0bef1bac3ae82888b5b082c08d904b0fba1f843f9878d06460c9432e86b88587100c77986630cce1bac14482c305ba467a24bc6c1012a198c179849721ba07dc2d685c7851616be16e86ea8b5b100c1da86c1012a0bcc74790dd0cce0b0c13a919e8b3f167459186fb1719167637c86f716390ba61748e988ae318f405582ba856308fc15845638a7e180a174c2e91005146e16e86c1040a146c69944d99642136414445498a5213522a3c2ff0d2220122a1c4030c56135477989fb0c422bf433786ea8a53100c355913f15fa1ba2293c6810a3719c420986e889031a642da866082a31a14240867102a1146633e86228903100c66284a30b0e18ac240827f0c49138651784a30c560e743124393886e44342994151880618b42858e5b0b7a13841c981508a170ebc8b54393801e10d41408393089513ce5bc82a1172113b61d78cda882b0f5c20a44e988061c12272c12309c7100c29344e18b0e1b2a26dc1b90c4113662e48ccc89ab18ac32944d1880604d459541398c6a1002009c139002619fc6b144cb817a008a0eac4210b6a0752263c5b5081112fe04b829c896b1ff43a544b38b0a337a24cc3bb1c69125e1da80ab0c7a0af2245c1390766358c33f832a804318dc0104337866e0cd476b43f387e63d9a242c2dd05b5120627a84fd10f911fe31c873088fb062c1db447b9f8e3f0430a8f8888f30bf43c281ad104e08242d98bbc85d31ddc14b42cd837a008c83042c781c6046c17442c185823e741668f7a85830b041638f9288d301fc0428e2a882715cc277841288cf33841f04457875a0e8222acfdf0a65114e54989d488a318dc329444da132045a225c6c50d02112628e851b0065111e37585ae8887113c3b6441b875a09e441d440d8bfe41e41a9434d8a3a045a1a3c34d068e26b2202c5970b2a2e02200c68712f10ffe00b827087fb3f3c7c686151f990fce19c8ee487df3ed465d8f5c87db0ec410b833087d319fc28885130976004a03ac4230ade01d21f3c6730cfa17f21e9cc5b0b4d0f4630485b51a910f3e30481e2879b0ed44f342078b96081a1a4c17906910f2e35484051c4e11921e1c6d706cd0e1e37c8b58870708c430d43818df22b921bfc8a115e108363ab820c86db3fc431043698a9e251a1b3c2f30ca50d8e04382b286a300bc00f813c869b0d1c1f7420f841e08640194347868e0d344de434fa04222e21a6c3c9133d03a6074885486930eec1c34347877e0eec4d3433f92d61bd437d8b0a86770bf486d431d8c3e1a02181cd2905a10bb61b18a5516620d7c55442eb8e6a32920d4c5291d8a06a2174cec506450b9647288ea85b719cc33586790cfe1dfa16ac67d0ce62dca168c18d0b010b3e092813100650b2e34384428593127c73142c5875a35aa161c62b198508ce0168232846308c47d141ef8cce07ba01ac63d00690afe2c589968563170c6c7428f806e353a144c62b0c4509c62c28cb484d718b45c242658d52389a129c07f05c9093607a84d0846b0ecc5994185875e0612119c01b167508c68b787d0845f18ec52441f396fa2e1c2cc8b8283e328c44828a6083df19bc33e867501f9073e2da8607039d079e0a38fa283c72e9c23b41df8c6e36ca0eec5a30dd1073e0e7902283b705d42c041d9876a27d20ebc2f9104d07560e7889683a31aac4cd830f07ae2e2a0e7ce930fb907360d387350741038e08d852880b701fc02d80e32341072e5a1811b1379072606f85a303921b544fd41c98afe15ec61f86710cf630a43768d0f0c5107162e185c7051505260a488c51c2506a617e8322834f0b7c120406b8c5a01aa0c1c2ff104d05fe2d08587205905de105816f8ff61e140b0ce330ba9057617e88ee82a316f4007863900d6210c02682a700110536303917c8293023c4628ed1052a3b620a3c2df07b905160168031155a212c21f414387760f24592414189ce12aa09fc051009a0712093c0cd03d5047e1838bdf131d047620f86090ae212fa08accb704460052088c10b031d043e2ad861a81fb104423340ed94562a52067ca33149e29a2065c62f23310276018809d051103262518b20818f0e7419e40bf86ee29aa05ec6c317c902ee1788652817331a41f88cb7085e29c204fc3b1163e0cba03ac4230ba501ce21980c480e30c1c1b6812f065901be22e89c680cf0c1c1b68a7280c71ad462240618762337202fc3b1042e3042002c0051cbe390c1478e5680bb2f142cc8bda809718ac3a18d370c4100fe1d8830d024e)) (q (ReplayFast.packedGroup 6 0x106408c873f23062d642d989bf0306290c57280230e02088c01f80610cfa0c2c217801485ab004c37b83870d221aec41a880f0ff62ce45a28b570a8e14142db90f51d322ca40c1841904122b9416a8022826b28f46818a3e8027163409683870d6a004c1ae86f711e6033c1d9848b026a0cac3b383ed07d2296420c8b5705f22b94500817521ea099c65087f88027156400983870dee2d1458e88f30d221aec41c87bd0b1a1ad430d860b0e7e0ecc5ac8a430b72197c40bc41908ed1d4e2878b3f0559004e1c386910d7620d440787850ff6156437b8b1d16ae16dc87a8e9911ce10641048b2900260b543a94659863e196435d4135891621a42158134900b10ac38c47b3a012005a3bac78505f627921bfc6c106fd1d4e52189731401008636080208e8f1aa434483090f6508d6380863b04691d163ca8b7a8e630b5c120472d8d82077a32fc8350f0a20cc32f89be8e27326c249883d12ad139618484e48a171b1c28543cb87961d920a2c02902891c26288871289db1624276460580761c22119c02f046514462df882088d3020423444858732121215fc511057d117e358845e89a31b1c3a34145803a0512233d0831a6504563808114874b0e943a944559cb61cc2113ca110e5904d6113813485ab11543ba89c283cf079c1d882d4847b3ef46ea84711f7108b640284ad19ee205a0f3c1e70d5e0dac11f80710f6217f4394822c83cf0ddc0f38ce1061213945b8890b08ce22cc178823d17f9119e2e2801f005e00c447e41e786ee079c577445d8cfe144c28884bb065902462c58533057e02421f4c3e9057e1342048c9050832024419641e78d4e44040f38745023e1eea207c0a900ad0d5e88086a703ce21743dd411f9f46079c24883dd0c0608c4068845d0c6a2a0206ac23f06a60d5c06a873b10c642840ab825681ab0dac357823f060e0d4c08f80d508cd047e1b583070d5e08fc1a990a50f6201c408f84bb045a103c30249258cfe0afc482c30b025201cc38c46b987b21ae247ec3ab06121cec4058ce10d121a9c225818e89c70ddc38c84e291cb0bfc6e344e38e4600b427140b9843e23941bb832d0652048c05c42ab8556342a272c377075613945b844cb8d8e132a477c6790dd1236646c88fc91a702ec06f47b38222286a303c8d304bd0e1e1c386070c6613dc04980bb0f6523ae2d086e8918b13dc3b14607918a1be437b86fd0c0e2d62393c68d0e4d017602e859712bd239633e830b061a10bc8c148c78a0e4252268c135043a08442684135876630b419881350e3113461d984d10e320caa462c38715de231404986a703821f72462c06f070e079c42e47459f461a9c0f383dd0bfa180c16c85c508ba1d1412f48b387c60c241d5873b193a0e823dcc6f91c8d08d611a8bbd0cfa2cba393c68f0d222ada1b3c21f177a19f439342b58c6e0d9a112c2250569133608d84cc8c17327c30d43878b3a1ee43058386914302ec12042158a26085244dc3770ecd225e10f80be911b09340b6853290fb123413380971ca5219637b8b568f731ad404987b90e7e186a16ac2170c920ddc48082d5065120de11685fc88c3118430145db8d0a176c41b45298df22d22117c3c3045d01be577806f0c6614a242cc91b01bd14a604985290ca5207e31c881e90ab0f6c89f48518862399a05cc6d70171212e2d98bca908b11242bd48438442084c019483d8b7e170409445578df2155c4ad42a380f60a8a41bc52b0d0120be3868016844b089415c482d812620a60198751104310a48c1481f8126178c2148712903b13f427a80de81a7034c0f5481b8df22492037c6fd0c0e01bc1c3c6f7070d20668148a7e902f0ab427788049027120c2994205840a1892404c4b31a560ab2402c50f0b0a1fde168810b0b011fce1ed87dc8fd31a1c362850f0d011f7627b87b28fa31064811417182e2057c1ab47c787b6037a3e2c277056904a609d81288f77180c2fe84f1190501be03787b98d6a167c30686fc8f6f1b54329406f80de1eda1f3c3e706b51ede577823f0d5e024c8808fa307b617f430185c509e2118c3d9c4ff01bd0036096800c8f5f143c3d74129825200ca08fc6af047e0dc43d8868900e2047a3d8c31318a10d360c3834c8f5f1a1c362802512a9116e22d89c68f5b024c03d80710f591eae3d58b568f5b1eb40a580328f5b08dc108825c80e3087403847ab86ca29923d4c3ad11351e963788a288b3707cc2cb859b16fd1e6631b83b518a50dfe31a8fe882870dfc547837f02862b721bfc37f07762284552479785fe1df6133877c8a3718ac28d86ea8f2b45a42cf43a38c56313c37586ef0ce619bc26d83a28f2316dc3ce879f0ffa1afc3ff85d70e0612dc30e41c38ffe070a0edc48703b51e063e58ef08eff0bec0a6477d891a14240bc8c090ad1132e0ef86870b1a132a1e9c3d32201070e0e182708ef71fa42b444cb875e132a28dc51b09b11de6353822d0d011dae133895c82fb05f437745a58b4a037a0aec20b02b9003609b800c8ae341e43764455876a15c2059c0f30165100e20184548ed3100c720444b8806112a224c4030891114e201845287d3100c1f4420f8806083a167c403059d1d8e201888c813f100c04f4115880604520a2c403028908b6201822c88bf100c22f411f8806047a3afc403219d1d6e20188368eaf100c65e400d8806) (q (ReplayFast.packedGroup 6 0x5ca2f6ca970af917ae10f8bbd0cfa0cb22cdc32d061610a228bc6890eb60cb2172c2e51b9a11cc7db42e588ea11bc6e741d583aa050a106d0971f1100ee6ea8f2b1e9a3e24302803b212e083438841d585ca236428b837b03aa03b22c0c437100915f622e85328adf087c26e454795521be4548452580ca33fc4044485890a2bca254cb9f04ad0f8e06e83e2890b2cc45548a0f110a2eaa1e4cfc71f7e11cc6eb43298bd617a47b1406b843e01aa04ec09d0909071e5858b5f07762b2a024c049038d066e30d8329136e20aa076c89501da0f245158ae080bb01740cd441d8aba186a20bc4a9082d0fa60bc87488783151c20e8bbe86f7227c51383bf078229f2194c10f0c36325c1f4855d208219cc1bd8329023208244b68873101a23e4210856f1121138e10e904c88530984398825c87d3186c1f48525043a10a4820866f09c514961988329025e19f429243e98c360fa42be8211043a215c391457d936e0ca21f4c10f0d12172427183e90179152e2a389b9202e301a20ec41d08422e922a3c41f08422e5229dc87904ce232a292c4290c5e188219cc57d0672160a290c6c30d95145e46c860905c91006361840089c718ac31044cf805e1614250c4a905a1124e4ef81af04bd12162508bea80bb01745f4859517a9066e02e8bf883331db48c5847103320004242819b1d29121674e84711d3d0b2e36185c30595047604b811c82532b6c3798ac880a7014c0468407025111e639c874282531c64094442f8b16135a214c08d0942138a202c4050bd617b47d844059eb617a47af43e9895216421d3c6230c4a0234274438b89862fc21b0c4cf08710ce6261872e81d703ac46643358d123384184844a865f0cbc1fe8471064907ce06e84468073166c0f98405171d00de01c8037000101566d48de10c2a376a029c05300aa0cc2197cded1b6218546f743259faa3f4430a8f90825304a419542bb884215bc87c427b805e063210ac50f0ea6101c2c041d78d1a1a3c5a441838d5608fc08ac7bb2201042659484231671027e08d8324802300443dc4061892604cc0c1401192321be400840598116021c15d4011802202440304011813e0164008854f0212219435a861b056e1ad42db86f7190a251c5008ae5169e0bfc133850702f20e2a084c061013e0164008810915de18d41d586c70d121b6c2c383ab19c20ddc2728b710a2e1d1a04fc06102121ad41bf861a80b3042403083c303ae1c041118059025e048c08a84290e3205b41944059844618f419780590cfa29b202cc2230e020cbc04f867d00b1075e008810900c21ad40eb835d0c3631dc009c0131201075e2a783c30d220e1c35a86f7128e1bf401a8b4f0a0e1aec41a85b703ae1492030c011070e153c03086b503861a4435a86bb106a1e1413d4061802208542a782b50d6a008c30d82b700c21a441c386b50d7620d437b8947186e2d3c572850708f106c615b861a826b18dc0458087116e0ae2084c6f90362024408480110d6a1bdc61b80cf0a9e04d2084c1b1112e00442a781b10d220e1c35a86f70c3630dc4a380cf0212099435d8b59175a20cc2dc89bf1636141c5a743058d8a45aa16ac3a705ea36d406f41b180221bf41c386b50dee186c594854f128e06c428382b7169d08561c382b50d6a1bdc37e8c371402033c2a541c38dee033a008c6f9002100fe1bb8cd8802719cc24286ea8023004401f801301220e1c35a86f70dfa16744a380b98f9a2d12009c011002602463948366802702e41ae80110ece04cc01f8691070e1ad42cf86f70dfa1ca45a28ae50b6e079c1f682ff16b22804227826700261f9440385f506720cd429d853d070a14242c9879f03862d3a009c1330ff6004c473850301222ca205cc03f00220e1c05c86910d7620e43fa86b50dee186c2cf8b4502122d642dc844f0bea17cc1bb8d4b1975060e2188713057e085406240b9870e1a4401f86bb106a1fec35a80b90dfa16743c9894681730e1c348803f0d7620d43fd801102661bdc37e859d002643d4473850308320314594403f802200fc1c386b50dee1bf45a28559128e14140d884f9165100fe39480b8802716dc348818311362b92008c6b500c2004c00883870d221aec41a87850d6a00fc13dc947190a33ec61b403f807e0e1c34886bb10721ef441a878510661ad437b861b186e167c8588b45021204645ac85b9137e14245a78817096500fe1c386910d7620d435a803f0d6a30dc1c3869104f6162c35d88350ff61bf42db90f508321dd213dc6bb106a1fec37b86fd0b3a239c59440138d6a004c030c361186d004e008838700c2156434886bb106a18cc35a8c370f0a1a4435a82fb128e004c67d89b2826b0e1c34886bb106a1e1435a8c8519f6251a030c691070e1ad42ac86bb106a00fe01f8c370d220bec43287fb0d6a16dc87a88270a42251a01fc3051d7204d200ac03105e6083c31b83ad0f89004e18285052046212c41340118d22004c00886f706ba0e1c35a8b39168a033c282812b07660cac19881e7112e0be41048b5916ae16e413d401180261a441c386bb106a1e6c16a80150dee2ce45a28505007e008c5008ae50022060c5af85b902122d6201fcb450d221aec41a8305163a18fc594858f0d6a0ed4305401585aa004c37b8b39168a141447983870d221aec41a830510661ad48118d030c36) (ReplayFast.packedGroup 6 0x1a2420e88ff0c7e036c123832b8aa61e52123c725078204bc1238609180e2f045f38ac717510a862a7803e825f23844c98baf16d6123443540db84ca0ddc10f86331236234a01fc8ff007e04cc01080db025e04641bb82a106560c1c355815906aa428c3f9432b807e0464097813301b60084150807b06561c94198807b06ee098412e842905ee00a427b91368663082420b432b86ee087c5f784288543008415087950e4a0aec30484468543087c319843a84eb09d40cdc3dd0dd5036e47f803f026612a2035cb1313c22f9c1a48ad2807f0ddc010806b01b60c1c667803f0542066c47f84a085430ddc06d830706a601ac1f68021054223fc31f87dc854301ac06d83070d5601c41bb8ccf0422415436c82a104120fb401f840d0d82008434480fd15c623fc3ca83c109f60caa150c03f06ee0fb436080210ab618fc28b40db91fe01ac06d83770542066c010833100f6166c250c209087b1c9420bc57b07d3155c40089470fbe408c71e433186ee01ac06d82a10336157a195cc03161a28845e88c0104ce113c7c5419b8ab2143c2c2819b09650a8610f803f066219fc339867d061a1b5c36c85e105a233fc37440db80d60ddc1f6802111fe17ac19583e901b601ec2cd82090bb1036e1f484a101b61e541508625048d0fa65d28c03161a27745668be114421e5c5e8432b804201ac1bb83ed11fe12842f5855906561e541f482090da2091c2ab86090ff22c4c6038be717521e0451243e980420ddc1f6863f09420cb419882f90db215f420c82470c122c4c60389e117a62f9c5d4877d1449091e4708993175e1bec24686df143a025c4eb406b86ee01ac2b7824711fe12a2123d0550db201c43558307048e156421e87e8848f0c1c2ac8246874f105c019406b91fe17dc1bb83ed00d615641f4850f099e3a242598a191a5212ec1d343e986ee156403583ed0bf2091a195cba5161a27745668bf317c2288404b83e8848f0fb43608689065a0cac108821d0dae1b642c082470a4e10f633d85c9087a14ca2c0c6710cde14cc694871d0c4101ae0358e5b0b0200fa31fc98110be232c43c892110b6253a192c44f0649100620884010969189637d84818c122fda17fca8b159a27cc5608ef115ad036e5578bb317622f045df8af50c4a036c17f84808c4b2abc5e18a15110a2bd216dc2f30c6e240426a80bb05b5176627d857b91c2108c4a344fb9326251c27d8bae8aaf175c80b85b5180d069e0d386ea896b19bc14444a1941226ec5508b3116962bb45a9879716dd08361dd820c888f386c5b543d5a0f21baa057c0af0c41091e141875d01ba111c376404b8c4618942e484aa8043012c02f823d00420bcc3db40918c62188a025c0910095079e1328858834b13740084075999a1882025c3770096079c3158815046200ec357823f198d012e1bb804b0942091c67083ab034a1ac42ec83d5103a01d20d2c4a100960c1c12383ab06ee1cec1088b711016042c670821d00662a9c03a80230222161c24f8449177215ea03ac3770096091c55384a1060e0eac39d8b71101605d408c820900de01d467186b510fe206c3788b110aae3a6425a81a48c7b215440e42478096091c31e80670e5208ec40e463d8c7a091c35a861b026612840258377199e084482a86cd0b1601c418386ab0e52145a31ec4a1009601bc31e80b98d6a1bdc37c8947175e1c9405c859c8c7b13e4123caef00960ddc03a8ce309421a2418381330d82333c35582110a36415436c80710a2e1be4427407595de1284025806f048e43cc08c86b50dee1be45d789470e4a2ca42db8074848f128402581cf0c7a0ddc32f8067048e053c3ca806f0d22046431f4691a0b205ca32fc553039f1ad437b86f9128e1c945a28109039e2d6231ecaef00960ddc6678119094218f403785530f2a18fe35a82bb975e251c15d87248c7b012c35a855f054613dc3948762882f112420b45fb8486194a250c4a115dd10fe0158a9709f210fa04ec4e9013a00ca250c04b0d56117677986eb0dd219e426a44018c5602ec80f404b847a00447798377080217ec3b3813308ba17e4415832b065a1b64108821d0a66204c25085f31fe2012a250c21d1de618a469484a0880308f40088ef304ca100230ac23d189e0f7416e82890b960e9a2fdc0110d6a17de254823c8be713d42f982890cde169c37445f38eba169c37744a98c56157c27f854301761d7a0becccd02f90e9e39d862b0be60cb4097816b02460e9c2ff84a88be719cc33e85f686a71aac1ed823b06a512861088449094212ea28bc45d0806356c81485168a373a243f484b320521d6a213c6d7084e0d04217c009085d107635482b70823146c37443a387560e8c67083d90fba1a2405e881d0612242c2c882b70abd10063b184d48607172436086a7082217ea172c62f0801071e0e388a911910446088896e847b0ddc01d41ed993a21220eac3df11a207b20cdc525060500ee20e88730336186c820867300760cb436b906503360eac30d803b0766208c64b810f0aaa07541ef86d70be6194c17882f7103a10e454081ed85ca08f201dc19b07560ecc1d8861b1046325c087855503aa0f7c18d8327025e05a40b5891b08520974056803103da051439a8a8900760b944394605865a19f4185830d013a059c3108033093a01dc3b182570e6a188a2f9c8a7024e))))) (q (q (q (ReplayFast.packedGroup 6 0x321415181e321a20bcc05980970549078e37b8b45061a1ad430d806f0b3a060c20f8b5903c64602151c6b50c36215439486f700de099406f876300f2434412b859d047e107c5ac918110021f7c071854f1671057611e800b02ba0c345538aee82bb1be41868aef1872057403786f712322b9439482fd13960a9431b823105e62d6434682a310ea43d2151c30d083e0a8c2ce415d8df20c2c0ae42c9883e0f3c1e8415d861a0edc0ae8aef0d56072e343862b1b1210420aec30d00de1bc40e5815d15be28f446f89ff05fa082c0a6865116790576186806f08461bdc164815d148601bc08d8ec1054905764c8815d130d0b2651a89f7059226a20e5ca4d14162d0c0e584231d81049e0938288861b1ad400581c3002218ac30986b506121be437b87c90c362a6411882fb16b2053410582a506170bcc26a4309801630e2183c23f00f6097204bc20b012e390a02fc62b00bd00560148014860716143a942358d0e2832111c22304690bfe005895482a31b0c0a842e984161e42170c62b07a50b6e1cc8518858b09e4162871a85ab18ac77982308593046c76042bba16e4622158c423083e1d12155c089011a15fa106c58904190a8638e8844850f0f6c11d8a6e84eb10ac21b8e890e2a08cc3a887e8834b2bbc0d28729048f2154355837112361d52108c3d7075a0e94108423d8dee236a112c5850429087e16784b2842b062c10a421d8a0a1c1a10bc5090e0d08461b881d08397072c52641e790aa079a106c5a1205907ce35a8c37190a05f44a341d78d1e1a340eb836514b506fe31084130dd9067e0b9814f0abd05f608d8657160e1aea0a3c0ed0286113c46c413f8142309209dc507132504ce3a8844a825f1ca4851412b850e41e40f98570824f17240be8b2082471b043bc411f8d822baa088c587037d03f624e80de81e309e425a866081b72cc45b7848d16a5035609f80f0817f013415540af8c6e0b52038c097091a27aa033c63701a20bbc16e822509a60ae202fc6eb0dde19bc2b540538df22a62024c04915721a6456940498d361a745e9402197e627740f08b64802718ac59086210cde00fa005c00b00260eac184802106d608fc1ca815920a90086010823c80772eec2118ba08043002c353801306120eac670868906ee1924272890b09c62dc401885c506060cd408840138016004c010823f00cd00860058013023e08f2009c00b1046002c009803b0026002c01086a70092017c183823f072a180403887b10306116403d87ad056221b412e883705c6082443c88cb12e20ba44c0404980161a9c00991011f46051c1ee82d920ba1eea01dc23d060e1abc06a401380160dac1ab823c8017002c8c2800b11fe08f2005c013001618d467080bb1039002e005803b0cee08f201dc01306fe002e30d801306ee18d40058217076231dc48082f3006a19cc33e830b0b8e02bc15e400b80260ddc01d830706a6002c08c804900d6014c05f85530f2a207404982ba817f0084851836680a7004c183835300d61aac3608689027220fc09d8327084e1c4c2e680290c7901260058013026624a2005c37700760c1c1a986ab002618d4360868920aa333c2f586d904220874029804900d62064005802b087e173441f406b9de62072029c6350d8218a4164851b0b9a10fc225404980760ddc6678211002642642f989290d560c1c360801300421a2427c879501fa036c043893d10be25dc09384428077004c1bb802100761aa401f8049056e014c05f812300d6008410f8367103e021c24888af10f2232c1068908817f1aa401f80130d12066c59084f901a20e2c05e83270c29014e1bb85eb009200ec010909900a601ae2a98725128e1e54223860900c3264c3ea8bae80a71aa401f80130c6a1a243028ef30bf2193c14484bb0cf62da2024c54f007700ec49480128077004c31a83770d821a242c58061026617b401d86291d122494196821116ee146c27a84c104e220743b186e70bf60b8201dc01306ee18d42c581330bda10cc20c84f900c21e540108049001200ec0448491115e217c4658909024e126201dc0210026249419682090e4a155c3fc880122221efc5d785b700762dac5a5860908ed00ee03586090075012600986350c0a08442f9400b8db21b5c2298033013a23d4205800a807f16bc0cd403b8ba62ebc37d87f9161228740cf8ac88027004c01d8309121500ee1bb803f007619dc009403f86ee09d447f80130cee008401f80bf0412087c0248053056e0cac392854b025e1fe488887cb090a2ebc37d82ff1612221450e40538a9e012605f821f0412008401f80490ab210f2024c0bf043e0824010803f048e02fc009837710560c3409582110766122c2c68a5900a6012468a906104e205cc2d18358817f02fc009403f86ee00fc00983b306ee1a24315830504ea17e42008c2c84eb0b6c63b401386ee00fc13a82b711fe0a841bb8013061231dc39d821116e20eac6708331124e07342af88c517f90cc615083a300250a861bb8767002509d613a859104ea0ddc009852f16e109d61bb868900260c2439d821118ee2dc41d580bd0221091e04883e90e49036e1839055199e1b3436c8211043e087428b4091878213ca009c377002600fe4c5803a80270ddc06d8c7700260ddc06d8c770cfa017c01f86a904ea024206dc03f0d5223ac150803f0042) (ReplayFast.packedGroup 6 0x461404c90a3001a0d7403d8ddf0fb900368c2800d001602642e7835d011e035403980fd131621543ca864b04ca10843b180610c6e0f0c31e8439186e111c47083d10ff2200488887df01362d7458483f707ea0fac17e83851e42098c35682b88137108437d809b056e2d4a030c79508420d74325885501320a0c0878c37175e111c30490f50ff244440308b5d143a2c241f58c1a80c32ebc21084470c1243d440087df0df6038c030820d1375043e40e82b7024d03f611f83e6811f00348c2855e80e700348c2894680130134004400d856a0034039898b0d56162c343800b023e243c1db40778c6a188c13f80fd0c4101ce006809906ba043c2ac855b0f2a01dc343808f026e01cc0958794811f002c2e7855b011e1aac3d7814b0d56077418783d706aa1d8c0ab826082971e54470841f186e143c2c281190d821a1c1db81cb0fee08b45d7834105f21d64390408f8f2a156c005807700e61a1c2e78795011e04dc095c8e1132604ac5d741378d56243c208412b883e43d440087d30971023e355890f096634a42878585076e072c29282d0801b156c006872d0c35003604c800d011e043a039c60900e5023e2ac855b0f2a182403b807396d61bec03940778a9e060a039c4811719003604c855b0e420d7408785cf025a063436086ab01320034039867f06a62072039c68700e60bfa006c12d057e01dc00683af00460f5c0c2400d8b9e04dc09682bf00ee1c541a986ab0a9e1634006891d080608dc8aa806b025500362ad85cf026e1aac36084190a5604b415f80770e2a153c343800b0d0216cc2e987f9100640ec8888777029600342748237124605c40b182cd04ae023c1718299053a082c53a414b829609b41aa8175077206a40e789f914be064457c41cf9612064453441a9960606445304137825a0afc03b871506a61aac360858d0d0e12cc28781f3026e1fa40d482a901be173403c823705ee095a03bc12d00ee10cc20741a982960d320c6c0990ab61c8404c810f0ab60634355854f0d0e002c26584111326238461b8baf04163a643fc903b0f961ba477885931aea2be20c6c10f0d5604b400585cf06ba1ebc355885503ba037c0f4876300f205cc12b834b0dd505fe445836511e50266394809881730144114409980161bdc37c835d013202e42a786b5128e30dc30d82a50416192c57282fd031a26d42d682c7169e05fc084418d8d6a186c143826501be01e437b86f90c962b944a3855303d216740cf8421023206a20bfc6b102fe161c1de823f082a1ec40c640d5862208dc53940b9801602e435a861b0c6a08c406a814f89f2167a06ac6f70df21adc04c806f0d6a30dc30d82a516b22d1410586ab0b6a113c68287f922221f8c3e1913f0dd217d41dc83d70b262b9429e8539032225241c240b98172002c04c806f0d6a173c1ae80d500f6053c24786f90dee186c0e78109082a116c16a845910da409425683fd1231053e06a85cf06ba0c1c0e740d58b9e2bbc0c181ce8173002c2ac80990d6a173c1ae814f0172075c10880d515de1aac3ca86f90dee08f461b87af16b22d141e881d1169e16d43fc821715c90356096858d01aa05d42c686870d6a1be437b823d186e0a9405e84cb12322b9413382e91b91084605c8099012e163434386b50df21bdc11e8c370c360a942ce80bd09962d645a28b5b15ca1aac105841f07aa113c1338f3f07963cf20a7c14f0df20a8c2ce414f8dae1ad41c14099801602642e7835d047e0bcc12c8219029e0f0c09a845e829f0264179823f06ba097c03d80b983062bba04cc14f01720f0c2e7835d05e604d404c90dd103a08ec16e8a6e813302e40a786b50c36173c1e181350c6e153c0cb86b1051a01bc1ae885503ce1f743aa906508720844050809884231e5436e82b10585053e39486b5058a0d7405c854f0d6a025c10c861b05e618dc0a783c30d62215413284d50eaa01e407a84ff06b2097c0b982b906a208440fe40b98e5202e2165c0330cea049205cc30b059601bc57780b905c321543ee40958d820252165c6b50c3615643ca8855103a1be415141258626052c092844c858b18f430d42c3858610841b28a508587108420f8b268173173c05c42a38dee08f45ac82c91689089e0458362830f019c0c380ab00221ad4179841b092e186a0c3c6b50c36002c0088ef30c5e08c40c3403f8ce219ec01f418785460a9209bc50f026e28bc0c384e901950626317858f0d860ebc334818883e7143c2d18c568387132483040438cda010a0c4c4a303110616113818480cf1ad4033800b038500fe01f828880cf002c033415d9f7a17c47b3406780ce18340ae81e309f21e920bcc2631b6d019e0ae801103e62bbc03383ad05960b12033c15d00222bbc0e481f30586019c1708c390dee1c9c0ae80110c5e26bc37c8ae5153226d45a78b59168a05e42da85090f4e40e43f785930ad2121c4fd40678786313c05e806707b907ce0f982a485b7313c165c3d900d507ce008815d0c5e2bbc0e481f305ca0edc15182e11f460b6c16542a38d6a30dc37c86f704162a643bf8b5883930724065867b0cde138437542278502089a0f1c4f90f29057600586f90d6a070c61c80110c26025c10487c90dee2bbc54c82fb0c5605341188b58812f025c0d286fc81670f0c1db4097847a002c37c815d06ba0c3403786b5186e)) (q (ReplayFast.packedGroup 6 0x2c0a842179b12063a10ac3c30c6e099417a82bc842718c43618db284230c7c0bf420f82fe06b4098411f84ca18cc103811e841b3e0c394804e840f461409741fd857625ca0fdc6f5169107e615981fd04b507ce31b81f185de194a029c0531591076636381d9002e16245cb41ef91120e1c74c41e985f620c20f3c233076d03f642a80de81cb03f407241a584120692064c0c9105d04fe1da813e83af002431441d3801a0bb20e8c23d11c1073e07f8ab480931c9c0244015805a00520dfc671037d01d6337807483930aac15040af876a02ba0cec21b034900ae01584dc8323082488940f78d42410407b861683171f540c6417f922630e48b48a68819f00340674047841616dc17e8267035a259c0aa87890f06011c35f87ff22221c0c14b86190c3a2a34073819d096e0b4c26f81d321ed0266133800d04de02643c141518632193a099c941173904c619f838122d22c22072cf331e5e11c46bf40c980121eca052c47308ea3f22036c01101b607c4176848d11120d7c56b40359712177a015c62b00da3292012c40507dd002601a817f02661b142c38635014a00d401584a3019205440988191004a0022015c02b039d002631a84f90cb6002426b402b8266084c288858709f208840c5851d0a2a11240fd846301ca45a44308181002200aa0c5c5870c6a290403c818b18f2126c08f41338b0e073c34289a102a22ef42b28c410cf619f433785c1148204cc0c587b518f105460e48150839f18d42c380bb103a0064744843e83970bc440e41a98c6a194a052c68922d900d631a8587075a1b1436d919b006a04d452981a905e619ac1d686350572115c05284f50d72186a0d4c273103904960928ac0833f10648c141918062007c114418d928e45a447c41898ee60a3a0c2c39d16a1060e1da89da820f041c0d6417f8312008a0bac4eb01bd05c633d867d022d058e0058c36821b36ec19b83f281ef16ec35082450bf903be3a186330ca6139c3b1406da04a194a034c0690c6603dc25240698c66129413584dd09ce450407785bd0a1a0d6428082ad01f601b40fa875702160434034406d8c66129426e80ef09ce09ac8a085bd0a1a05c434286c30a1e0ab40b186a502ae186a01bc03700d905c631984a504d6101c27386850d8616f426e91410a1a143c07782ad02c6404c3018501020203ec056815702e21acc35e860682e318cc25285bd04d6153c28641638d0207e4089875681df055c077861a82af18cc0ab86ef08aa194a0abc0d90e1a1bba026c04d00a232e404587dc826f05042a140f7890609aa026c051026e18ac02683af1972055c07b861b0c1616f42a1858d19e103de09b8cb902ae002c02681f7026202e407b801f09da05042a1861a82af022c40e413780462dda026c04d00a218cc341802307f2001c2de8cf1026d052e565835f16bd01360268051a04a13545bb404d82620134028801f0d06008c1fc84ed028204da07ec0fd08de11d46bd41378c560df443b9040826307dc0058228825b3bcc2a184d50202139c38282890cde04ae47786ea8253099c14b876f03c904965648125039238da092c1890252125c314412187363fba087c4c3098903f679684731af1038e1a0872e81ab0d0425540d1831e25ba056c0d11609026e189902a812b015c201401b805a006c114400d80160032015c0d7005611ac049808d011626044bb893d064a2452006c00d230a428c37b817e809f14ec4c0400d80160032019c20f05650036087800d1b32170453b863705e60f0c10d82bd009e16fc01984dd06ba096411781fd153630148c283d70c3501ce341809480c302b400d804d0e11003600682e11315003600691850b3d003604d8061001a1eac319898b0256262c5538061013611b400687ab13164614039855e81671a1435586eb194a1ba43a183d708ce13bc2b985a680e718cc1f881210d561b046058073183a0b2c0d2858d01c5026e37b806080f318cc1f88c41105101868c2800d00c22fcc319898b025601848c2800d17e6262c42a86ab143a18cc23683f102420a1403c80730abd01e60068bf30e7e2fdc236863307e22f34227855f17ba2fec39f86330136307407e8aa7174212c4584848d186501ce31983f10b0a302c60e80b31b12087c019821504ea0eda030c07913161aac236918506ba077403980d50a2a16840308a57185232fc2328b1b04f639d206ac07301a9048635586eb194a0f5c3ae40738a9e1614355846d021e18cc6058c9f016601cc60e83f10606087c019827508f9043e8c2810e80e7161428786850d5618b42de80730fd20e4c23c83130e2a0e9c203862081ab461409640b38a1e18e42188a5d0966247410f813101a901e68c28c37230a264c8c2835d1316043c31983f110aa1a142368125016604b413281e701be07a4104822100f2067c08c812100661d445ba82f906461e2c3ef904b128d04b6236855e81672154096864b04ca02cc06f8c9f09fa1642096c73f0e661bec22389471696230c2ca90572066412a092c63307e21aac3608c0b183a19d40198aa7024a163407182468257099408fc7630ca5043e006872481fb1444167847e81c704b45ec84030e2a176a06ac49f085d026e0f787650bb90266888851f1519023e1a084b080e71b0c188823703f241fc1034061847e118488088550ec6169407d886c801b) (ReplayFast.packedGroup 6 0x148c3f0878d13462d52017c291052a3cfa00bc2d70e6a2122003c685017a32943a1838f02ad000e4448a551332298451c887d13d9000600086f911e21bdc000c001000e45a401740018006000437d886e8007002c003800302fe45a41164003800e0df403986fb002e156c82082fb06be000c0c6866f099a067c4ac4017a30a2292001c07f01061c0c36489948003001c2ad800b002e0004040808500fe000c4438881108e05fc025850703c21dea001c0730006005c020800d154e063408d8c5d045e22f2020c073002e063462e804111d20d7c4514041810201fc6558c5d0e96228c3c38cfa802f005c0058566802f0104003808100fe0c6c0398017116a0eb402888dd1956046c3a587db1a06155447140178df6001c00b8073010201fc478808f0f161d34655807c811f0d7c67d807d8ab6063200bc017047601040038683011e04c445283ad00fa080a047c04101420c6c05b80070d060eb462c807d0df6227203ec99b0ada30a2039c00110a6000437d884c8083000402080730df6214a039c0070ab601cc040807f001605fc630818c80e71bec020404b8016220a020c0070002020403f884d0016220438f87a10e9a32ac2ad88dc802f1bd436e802e80030004003c9070df6258a000c00b00020ebc3638683000e16340f94007802e001c000855d16c21bec0408085128a0634488838d122d005e00580010d06005a003c0010d06001c474800b002f02dc2854007802e219c000802300160204042807f0106220405b800711ba323c3f587ed0fb61afc38188f70aaa238c3e8826a805f318c47840018002000e6318182800325fc0008017005e01041298003005e005c000804101060204783800b009601cc05b862280e7020404185c311f6344478085e915d1012e02082531446002c341807d0b4202dc311804b0b96163c29080a9013a06ec2a081708083288c34f8683010201fc2ff83d50c3e411423386e1082615cc05185a71c3e38bc2a28c550ec238a2000c69f002e1a0c000897f208a031c2334001805e01cc511869f0d821b7434180c3018201fc041897f0aee06e483b90611fde070c06a85351c26042c309858f0a4200040d58e591c6204144ce873c805f002c3608683005e010482280170d3e002c040808501063c0c1ea82dd016e0812039c00b0d821a0c020c1b3036a07ca017d04500fe02140418e5308d202ac6874017805e25fc053804100e601fc04280831ca6005c0478e6b20ce1b82047c08500e601fc0208e83005e023c73f40a7802e0104039802f12fe01fc04280dd07c239ac042807f1cfe3a0c047c6e5047501ce039804104a601fc0418c3d005e005c0ec83b50d0625fc05390a107be048486e883b0d4a023a053c041005e25fc10f823a80e700bc00b81d9008201fc4bf81510d461a9435083df11f6344439a8073046e41dc0534151805e005c0ec897f0d0642cc0398fef032a08cc361831c80e700bc4bf801703b20104040808500fe38b47178e2500e61b942a6890d119e254c49783bb191e22c43f8800d0f46388c38f836f1125029e053819700fe01cc73e85371c39029e03f8e6d1cd2385c29b8937127e165c49840738dca065c4b4859512a500be0ec9007002e0104341808100fe01cc05384ef172e33342d385ab0d8600bc1a0815120c2003471183432089029e8038683010a01fc62484691fde0cf434081850b4e153400580a6830b01fc04280831ca6037427881c51d0639dc47d85e91d0101ce0398ff2802f2d840ec801722d216a200bc017010a01fc0208e7f0106394c13b827908d206141cf8e6b0dc608ea00bd05103b2088c13c8016844741440ec804104a6091c11187a9002f2e5c00b42238242088c51183e2848f01fc041800d06ea3932111c6c70d0612bc06a841b0d4a1a7c3a7421f80fe020c72c8e550dca393a0f9c0b70db502ae1b980aa83b30ed410f419791c624fc1df88ba8157003473240a7810202140538945026206340bf8c8f207e1c7a053c0ab014e1bec47440a7810202140538c8e81571bec46e40a78a621fc43d1871f01431bec45a404180821a7c050807d03e61d52020c0410e5602ac1da863703be335c0cb823b014e076437a88d683b3091c4b640a78e56077c31b80a701560204042808312c2088c0ec8f03054e10ec2419166848f0204042807f0de625140c68c8f084633920cbc1970477318c4b44197876a18dc66b80410e56077c6318081010a020c47889450262063464a8388830723c437a8968808306d41da8683030601040cb86da846f392474385f11cf108ce61a90608083021403f80830d8e1b143958041187a08cc62440418e561bfc36286c70156452c0c2828b008203742574233986a418a117cccb0e3d014605b8d88801f16f40288743001e0f94034422d8de6224a10fc683060a065e00580b682f3008c0268ca482ef053415240cf8d6a002c37b80ce829b1ad430d86f70133002c0bf820b0d6a033c04c80110c26014c17d814d043d0266005817f04161ad406781770d561be464280990dd618ac55383b9026206b417e8783029a44445ac81790709026647688f1001605fc146802316b604c4023809882ef065c03386f7001605fc105800d00de05dc41a821a843f1bdc37c86b50e522d643288bae843701bc00686bb0cb2195485d421993822cc40f08ba082a3))) (q (q (ReplayFast.packedGroup 6 0x2ec455c82fb00c242fc2da85b917a2001c5eb406197321064211918317a1014602e869f0d521ccc355866f00a22abc5648ac11552165403085230fae40ec7ec88c7090e150c56b40618832108c8c18acc80a3017434f86a7088e1b74030806900a20b245cd40698d3e1a9c22380610b6a01a402082fb00ba1aa4399868b0b2a307c243869f0a861bec06d40618d3e251c36e807500a211b403040758d3e1c9434f804105f61aa439980750c661a7c33786a7088e1a2c2ee8419217e16e45d740758d3e0104034859505f6017435487330d4e111c355868b0c5a01841358419084a0bac85f8d8700ea17bc2f38f7880d3010402e869f0d521ccc35384470d1619bc0c68ba100d216d42dc8bf317f601de337800680d30bec85f84190846460c5f940658b6a16e460140618d3e1aa42af40079b32001a02ec69f1255013633780ca8083002c34f8c368073049456b4035800e258401540278dee0842007d169001e15545dc400f8aaa1574220800b056a1a1400786c5006a093c82087e7004e0024088807913120eda013c441006a093c820866f2306003c3f38673044245a4319918505e20fc415a8027015e1b6407781ec804f110401a824f208219bc8c186710c66009c0079169230a0bdc00583df018202dc03480b3136234540f5834f02e500d62208633004e0fc4178918501ee09041be825c804f094412a8c151779003e8b4918508821d3c8b48633230a03dc6a5800f07e21104178824105ee002c15a868500c2156c1be89c90ce619bc01a8bbd230609440328173008200e4026866502b622e41d4802700ee124a020cde51f763bac79880e91edd00e601c805d01da071c379804080cb461468a8633088205644e4866f23062ef4339806122d203dc6a5800f07e20bc412082b510820db402e81bd0eda16c41d4834680c30184220863307e20bc48c280f704822ffc12790410cde0db48c1406188820bdc31983f105e2461407b824117fe093c820866f23061064345822122d2352c00782b50ab6057c0b4806101a6008c02e814306f603b40e386f30082361a02ecfbf1f76028c02e40418b2a0102030c2b50c660fc42d890410ce619c48c282410ed20ea408b8501105a01e47de810d21222262007c63307e21104178918501ee09040448bff0aba11048c286330112093c82190410ce20bc417b82b50d0a0184032800f016607ac0d58cd680cb142c0f54061888246143198089049e410c3a790410cda09441f882f101ee090417b82b50d6a1a142e7806500c2030c0a3866503d501863428087036e0182032c441049e410c128863307e20bc48c280f704820ad435a85cf00ca03541ef81470185035615a808902f24162044c089088246148b4874e809b2ef415a863319e201341a7408986fa0222061c445018502261cf863307e21104178918501ee090482086730cde00d48c1855b01aa1c742ae80d900f220b4044808b21920ea40a98147021a11ec45640d98c66002c1f88441230a1114820866f006a460c5de82510ab603542ae871d0ce20e7c17880f704820bdc15a86b50b9e02c4079815302e604f44d880c381860f24051805d01b1030e01c80c281e7110431990410cde00d415a800b07e246148c18bbd04a2156c06a855d0e3a0e7c07b8147009a0d3c0a98172809b013455e802281b3374c2398fc281ab1574820866f2306408401380c783961102061ce6d1ba617447e140c187be01a43a140bf8d32087205bcc1d0e5e09c2059c339181a160a057c579039102ae1d6863b1b3219f43378bcf015304ac32940a7814e07ec8b48bd4814f14a422340a386520572050c19d000e01b4008409d800e01b400884471c32028404e80a302c6001c31984190bc608241c88783230616cc050806d002226fc28382b71325028e31980a1013a10648c185b30bc60824005800700da004461b83910f0626fc2828e3c814300944a3409d800e01b4008816305f602745d785b911aa38f204ec00700da00440b182b7175e0bec34d85b9027642fa036d18510aa047c0068025000e18cc2af84f700f60dc41f884ff00da124c06f809304190266152872080db13fc27b88550302037a012c54f0882009449981010dd61ba416c81751d12169a032c0bf01e642042f140258d4e1a7c00386ab0022111c337842d001618cc4288c1d0bba177c613809900ca02ec02286531a8a093c0368024813319bc3198c1d0bbe1774428800700163a246c48843044a079a003c0990e860364135843119a202cc09b8ca50e86055c16e8585000e0f7204cc5bd23061d0c06c8ca50b7a396c34280990d52313c08f8cd105ba0f7421a828109a1026672d87370b7a157c2419182808f01bc00686f10df21bdc5af800b10aa05fc023811f04ca2d5c04c8a010a9e063410d817d041202bc64240478dee01bc00686f9168a1a3c35d402584860092000c001008d023e0008300810b00044124043876a18c42c483050086199c26d86e8810703e437983fa81033d94124807da202158c03e407f841642ec4d1407d8d3e0452039cab512fd018e1dd81e880a303e419087950aba264a025c6fb026101060318bed009601045f1404b80c62fb41be800b14c6156c8c285551eca2ed45618bc917d2108417d8646808315545e4837d0016298c2ad918520822ed4561866f0a0a460c5de84190412) (ReplayFast.packedGroup 6 0x44047d1806f04621b5400d8047156a0d140b280390e4a135405683dd0046002c5d781d1083e06bc11c824501ea038404d81cf06ba13ac36b86a70bca1b0436e809510c2184403b80551a52034404c8551000a052423982c1005e3c8c7cd808109120212017c473006e00bc2448e76806f11cc01b82c10e1e1c5c3e090c30c9a0b9c7a88e7d05263e4a02ac6110072015c072853307fa0154035855f014a11cc081853509120b047cb808f1dcd025629f8c73012a157a00dc04700de3e8c880800b013e073c04d886d04c2097c00d81f501722cda04fc7dd05be33bc24a409b815a32c2023c0470aba04bc7d186792201020620f901710061ddc3c68c3701320a7c0d684bf0232012c8ba8c8680e301843924047a2023e8c023867880df18d411881a909f2011e040812e806b01bc023803512a2027a030c0bf0c36002c3548c37025e0184104820b01321ba431b86c10786013c455821480c301c4315812f0c3602fc01c806104621f3c06c87fd137101c606a81b1008204bc05f8039175e16dc04d86370c6a026401181d1190e107c038409b975e186c0d88041017e00e411880d90c12153c0c540898df6026a030c61b0d5203540e081b10082099405f80390c563bcc62786e905b603c411885a503a2136404c835901ea036420f838f073a09a44dc8061190e20042c681bd0fbe02244a340d58c361aa4071861b017e00e406a80d91f460ee4074879d0ffa22441b440e9801630dc02582fd173a0ad404c40d58362010405f8039137220043ef86970a9e063205fc61b017e0adc02040bf89f215644a3861b0d5202fc0e880d501c711745d740d58fb20e5c18b88c6817f173c0058c37041602641e181350c6e07c43ee40b78a6a157c23685b50416186c4a380bf0ff2175c0f180d48097012c05b40df891a074203ac51300e902be43580d8802343d440087d30fbe12e434b80ae8007004400140db80220862010c0110041036600884468123004404840d5802215ea069c0110799033e008888e8197004445740c78022240a061c011121103060088ab8817b004452f40b780222bb2059c01116b902be0088b948147004459840a18022247a04fc0111319026e0088aa0812f004443c408d80222bca037c0111375019e0088a16808f00444e6403580222692013c6090071004600886fd01422bba008c0cf006a026c008809702ee0bcc84f81de802308240088177006a084c104806700de011c41a87fb0baa19743c2800b004d004600583870022011c41a87fb0f0a023201ac03515dd026e0c38047106a01bc184809b041205ba04dc18702ee0bcc113863d15dd02360b081ee8113141c8604083968a01e43799169169901e67258b4a802f005c0874077802e038a03ac017013501ae00b812280d3005c2084065802e1072030c0170179017600b8d3a80b3005c1014051802e417a027c0170db5013600b8680803f007400f85cc8087108401c4041897a45a4041403b856a009200bc0170d9e194a00bc03b002e1a0c343855e80770104462809300760034676403b80762312020c8c501161b3c333808d0c4e1b4c3358bcf0126021c2368683049209541278cc11856334c6268059009e06241998010802f005c020803b0d9e08c46254041802e19ac11f835a802f005c020803b8cce059c008803a80831b3c33180a9189500ee17986850d061a2404983791a7e32ba00bc0170cd60d6a00bc24b0492154c01c8017001a3064676847508e6339c7fb8ce8802f00e412182d70cce198c33586d30d061a1c36782410e6a00a40188145184e02a431180170022075201cc79510e500d635a8035175e00d401c818d0022011c41a87fb070e1ad43c98e450b3e13e411e403981421bf201ac039006a010401c800b00762154035404180ce1bf201dc0970412011c41a8785001a1ad461b8c85013e251a01cc039061a004401a86fc80731ad4003800b008e20d43cd803b10aa1bac55383b90072125c021812704c630dc37b804080873bcc42a82b70b120774021813f01bd01065468130807300ec553802b007100ee02388350ff601bc35a86f70df2251c5d7803b0dfa1e4c87a859f09f2042201dc6f7008e20d43c2800d00162a9c0d2820e80730a940a686fc800f1aac003830d0d3e1c9400386ab00ee0042003c69f128e0144003805d008200e417d804d0d3e1a9c22386a90d1619bc01d8bcd17f6102420c918317e6068c27c8b8c80bb19c42c38a41009a1a7c3538447018e019201dc04100720bec0288007009a1a7c354868b0cde00ec5eb84090832460c601842103c500ee01c800700821bec354869f138a0bec34590bf08321a7c35384470d5219bc27c918316961c940d1879480730144003856100821a7c35384470d561aa4345866f155e2ae401c85050b72002454582fd217e10648c18acd0346053a003c69f0d56001c564869f0d56379a003c69f0d5201745e6818d0d4e111c337803b17e6460c003841917f616e4034403b8d3e01743548bcd031a010417d86a7088e16d401d88d480bb017434f894680bb0174020869f0d4e111c33780612306001c5de84190412408c3f0878d134601a42dc8b6e80c30174030869f0d4e111c2da857b00d3141402082fb0d1642fa030c69f0e15017634f86a91c710146020869f0d4e111c35586a90d1619bc399805d00a2)) (q (ReplayFast.packedGroup 6 0xc00c800f17ea0634021800b02fe00148c28acb03fa287c02c837d06c23eaa00cc003001605fc0029185038e0f7c1be8fa4802f0bec34d8043098d00568c2800280271a4c34a80a6802324e4001400d9eca000a004c00f0005001e2278038800b00340a540038c3600060018001230a04b400180010d5600345d780130e4a00140b1804b00520262002c00b186e000c0008007077230840048093000900260018001000e0ee46108015025a2ebc0098725001600340048209044e0012003c015000e01040018001001a005c00c8c21000b000c00086ab1266004c392812d175e001406c80070082215440e87dd0b4e00e42a780108033000c000800d000e010400a80170d5624cc0968baf00261c94005800501b21f1c3f980f501f600e43048009041207e2009c0030026000200bce8f044e23040c880d2802b000c0008013000600048c282f30e4a000c000812d175e002c00b400980960cec61b4007801200ec004854f000600040048e890a921aac360800500ea005442a881d0b0a143c0ee800703be0b4427f80ff01f6308c24384ad080e00e4072855b01b602bc0104007800600040048e89002a1aac00587af000d005e355800d009602640148c36802b1aac0ee80fc8013000c000800900270ad4036400980060004004918500e100260018001040e000c00086ab10aa1f740d0855e8007001400586c10012005400186ab10aa01b40c083d7061e15246148a850046005c2ba817500a2013400f8229000f0dc448d4003802a002400287350006001c0d38013062a006401b8023000a1b0436b90150dd215d400b4007802a002400180050e6a002c33980070d3e00945d7802b00361b5436b81cd074200c41ec80c90039006e00480030d3e2ebc00580050e6a19cc00a8007004a00ac01180bb048200b401880c900361b6400ec69f0e4a001406c80070d5219c43ee881d0072352c50c86090a6605ac197401b842e405200ac009000a0eb400d86730d5600540e6401b8c6e00bc0544009803603740e083d90d52001c37785a700121564056401b803a0ad400d401d89aa150c080875e803745a400d4017831e1d040898016803700d4011801d0fba00e440e800501b22ebc019810100361c9404c8c87023a0742019cbaf003a207400280d90fba002c3af8ab5150235143748033000d00d600e881d0fba001400580fb0ebe2ad454080730dd203645d780071a8a00ce1ff80df0081007600e802f801602ac1d68134803b06047798005001600748b4802b812603645d78725012e033c06180cb0b7201fa00ec00f025d006e002800f10e2027200bd0290099004e3608051034d00068b48001003a2ebc0178013002e19bc22e40178512005c5cf84d4802f18ac31084a70512075c779802b03ee09f400b86eb00be06fc00387630fba286400d4017851209f4315862103ae1b0400b86e70826017200bc6e9000e16143074013805e00745d7862b00260194034866f0512188400b80310281005e141875d13b21bba009c02f003a2ebc009802b0e4a002c3608ff1002e0edc030801d175e00fc48e800703362764374402f803a0c2c5d74029841606b43c1911105fa04ca00ec02f0096058c00e82b5000a036404c87250052031c0198061016e01e2019c725041616e40198041006a1ff44dc8559007100d6014820b04ce0bf43b8879d10221c0c14b88e5173a07943b580e702f60f14857403384160bf4287858505361e7440888e503b61daa014c6451109007615a80250c66001c09780a8803714cc0b5816d04ad000e0028735051219bc2e581a68003002c61b80030c562ebc31a863700321c94115800b000a036400d801d00960bf4133800105d200a45ce8053077602ca000c0a10a8e028c0e980010d36018a014c26705fa0064392820b000a1cd406c82e9173a0ee40148f431e72182401c88bf21a201ec1ae8d830df6055401e80ea80530014005804503ea1bac3778c4f017233e400384b313b1007631b8098803718ac5d786350c6e002c00c8725000a1cd406c82e305e2090c1258241003a0abc01440038016006439280050e6a036405d8241008a00741008289175e006c00187990ca60b8c17b824b016230dc014c099041600a404681d3020d00a6014802f8112014a014c04b05f6082c133812905d238fc6c186430c822e741e3805a8007006c00280bb048200c40168029003a1cd400182f310f600ca008c0910c120042001c005017609040018007005d000e00280bb048208040ff82350036007405a80190e4a1cd41448031005a03642da800b0d820edc0278d890082064c2588003006a194c125852d0ab214bc01c8c2720b2066200dc0050176090410081ff00161b0400d8139046a00dc338804700321c9400280d90ab200e430480490b6a08ac0058497123a10648c087f90f8617d422780bd00ce020c03f80c0808f0edc002858b01760904018802d0052011439a82f30066093444680c502d6098201bc00501760904017c0290151006e05d800504821cd400c820105122ebc27c86c1000e01442818725000a036401c86090f1e063200cc0050c660fc44504005808e1104228800b003600a400c82290126035c06680870116011c0378501000a157404b401b9f46006c3ee82df10b9006e353910100361eec03e80708037006c1be801b02da) (q (ReplayFast.packedGroup 2 0x2a62003c00b02fe291c5228599000e010c6c3401180320632002c6f50003000400d8005003a0044041401d801a002c00e800116da29345b382fb0b6a006c00c818d0086235200ec0011545000e1be80028037157400140198ab6000a007c5550005001637d8003001e2fd40028027125a2fe2002c0030ab6) (ReplayFast.packedGroup 0 0xc00a800900220034000800f0026006c0028083000e1bcc5ac8b57002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32274 : (runProg 6 (evenMask 217) (s32274,get4 s32274 0) p32274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h112 h116 h119 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z5240 u96 96) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z6892,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4263 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z5423,Z1067,Z1067⟩,⟨(R u108 Z1853 108),Z6236,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2964 121),(R Z7025 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4456 u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1250 57),Z5562,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6628 u119 119),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z3319,Z7336,Z3319,Z3319⟩⟩,⟨⟨Z623,Z4716,Z623,Z623⟩,⟨Z1461,Z5679,Z1461,Z1461⟩,⟨Z2346,Z6793,Z2346,Z2346⟩,⟨Z3550,Z7643,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z5301,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨(R Z2766 u119 119),Z6920,(R Z2766 u119 119),(R Z2766 u119 119)⟩⟩,⟨⟨Z287,Z4324,Z287,Z287⟩,⟨Z1104,(R Z5441 u96 96),Z1104,Z1104⟩,⟨Z1903,Z6316,Z1903,Z1903⟩,⟨(R u121 Z3046 121),Z7086,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4548,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5594 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2145,Z6717,Z2145,Z2145⟩,⟨Z3376,Z7436,Z3376,Z3376⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4956,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1495,(R Z5736 u112 112),Z1495,Z1495⟩,⟨Z2439,(R Z6817 u119 119),Z2439,Z2439⟩,⟨Z3595,Z7735,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5344 u96 96),Z969,Z969⟩,⟨Z1763,Z6066,Z1763,Z1763⟩,⟨Z2837,Z6953,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z309 7),(R Z4396 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1951 104),(R Z6442 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7170 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4620,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1363,(R Z5615 u96 96),Z1363,Z1363⟩,⟨(R u108 Z2222 108),Z6740,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3441,Z7506,Z3441,Z3441⟩⟩,⟨⟨Z701,Z5010,Z701,Z701⟩,⟨Z1560,Z5781,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6840,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7785 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5395,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1808,Z6138,Z1808,Z1808⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6992,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z4434 u96 96),Z334,Z334⟩,⟨(R Z1177 u119 119),(R Z5512 u96 96),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u7 Z1995 7),(R Z6528 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z3220 64),(R Z7255 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4666 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1398,(R Z5638 u96 96),Z1398,Z1398⟩,⟨Z2295,(R Z6762 u116 116),Z2295,Z2295⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩,⟨⟨Z774,Z5049,Z774,Z774⟩,⟨(R (R Z1603 u79 79) u96 96),Z5826,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2611,(R Z6862 u119 119),Z2611,Z2611⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5245 u96 96),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5871,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6898,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4287 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z5427,Z1074,Z1074⟩,⟨Z1874,Z6252,Z1874,Z1874⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7037,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4464 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5570 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z6648 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z7355,Z3325,Z3325⟩⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5687 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6798,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R Z7658 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z5309,Z915,Z915⟩,⟨Z1744,Z6020,Z1744,Z1744⟩,⟨(R Z2771 u119 119),Z6925,(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨Z291,Z4348,Z291,Z291⟩,⟨Z1110,Z5462,Z1110,Z1110⟩,⟨Z1914,Z6356,Z1914,Z1914⟩,⟨(R u121 Z3056 121),(R Z7116 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z476,Z4575,Z476,Z476⟩,⟨Z1336,(R (R Z5601 u96 96) u112 112),Z1336,Z1336⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6721,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z7454,Z3386,Z3386⟩⟩,⟨⟨Z680,(R Z4966 u96 96),Z680,Z680⟩,⟨Z1499,Z5745,Z1499,Z1499⟩,⟨(R (R Z2450 u79 79) u112 112),Z6821,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3610,Z7742,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5348 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,Z6080,Z1768,Z1768⟩,⟨(R Z2848 u56 56),Z6968,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5492 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z6460,Z1955,Z1955⟩,⟨(R u126 Z3197 126),Z7181,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,Z4632,Z519,Z519⟩,⟨Z1381,(R Z5620 u96 96),Z1381,Z1381⟩,⟨Z2241,(R Z6746 u116 116),Z2241,Z2241⟩,⟨Z3451,(R Z7520 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),Z5017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,Z5795,Z1566,Z1566⟩,⟨(R u121 Z2550 121),(R Z6846 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z7797,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4204 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,(R Z5401 u112 112),Z1034,Z1034⟩,⟨Z1816,(R Z6168 u119 119),Z1816,Z1816⟩,⟨(R u121 Z2952 121),Z7002,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4439 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z5516 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6542,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7270 u116 116),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4671 u112 112),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5643 u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z795 76),(R Z5195 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1612,Z5831,Z1612,Z1612⟩,⟨Z2619,(R Z6868 u119 119),Z2619,Z2619⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z5267,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z5968,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6903,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z259,Z4310,Z259,Z259⟩,⟨Z1079,(R Z5432 u96 96),Z1079,Z1079⟩,⟨Z1888,Z6268,Z1888,Z1888⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4487 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5577,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6672 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z7377,Z3352,Z3352⟩⟩,⟨⟨(R Z649 u79 79),(R Z4939 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1476,Z5696,Z1476,Z1476⟩,⟨(R Z2396 u112 112),(R Z6805 u119 119),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3575,(R Z7671 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5319,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R u126 Z2807 126),Z6934,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z296,Z4367,Z296,Z296⟩,⟨Z1119,Z5472,Z1119,Z1119⟩,⟨Z1922,(R Z6400 u119 119),Z1922,Z1922⟩,⟨(R u121 Z3060 121),Z7145,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4591,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1340,(R Z5606 u96 96),Z1340,Z1340⟩,⟨(R u108 Z2177 108),Z6728,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3413,Z7471,Z3413,Z3413⟩⟩,⟨⟨Z685,(R Z4981 u96 96),Z685,Z685⟩,⟨(R u126 Z1544 126),Z5759,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2464 64),(R Z6827 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3642,(R Z7753 u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4094 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5363,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z6104,Z1787,Z1787⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6975,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4420,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5499,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1963 104),Z6484,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3205 126),Z7203,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,Z4646,Z535,Z535⟩,⟨Z1388,(R Z5626 u96 96),Z1388,Z1388⟩,⟨(R u108 Z2276 108),Z6751,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3470,(R Z7551 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z5032,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,Z5805,Z1578,Z1578⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3675,(R Z7821 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4236,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,Z5408,Z1049,Z1049⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z7009,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4443 u96 96) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5531,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2021 71),Z6576,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7295,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4688,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5649 u96 96),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨Z3530,(R Z7616 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),Z5218,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1616 64),(R Z5839 u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2632,Z6884,Z2632,Z2632⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z5287,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z6910,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4316,Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5436 u96 96) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,(R Z6292 u119 119),Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z7070,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨Z1282,Z5586,Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z6713,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,(R Z7421 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z653,Z4950,Z653,Z653⟩,⟨Z1484,Z5723,Z1484,Z1484⟩,⟨Z2407,Z6810,Z2407,Z2407⟩,⟨Z3589,(R Z7710 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),Z5338,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1759,Z6050,Z1759,Z1759⟩,⟨(R u126 Z2815 126),Z6939,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4376,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,Z5479,Z1126,Z1126⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6416,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u64 Z3089 64),Z7155,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z485,(R Z4596 u112 112),Z485,Z485⟩,⟨Z1349,(R (R Z5610 u96 96) u112 112),Z1349,Z1349⟩,⟨(R Z2210 u44 44),Z6732,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z7501,Z3425,Z3425⟩⟩,⟨⟨Z693,(R Z4987 u96 96),Z693,Z693⟩,⟨Z1553,(R Z5770 u112 112),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6833,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7774 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),Z5380,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1794,Z6120,Z1794,Z1794⟩,⟨(R u57 Z2941 57),(R Z6981 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4428 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5505,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z6500,Z1977,Z1977⟩,⟨(R u126 Z3209 126),Z7227,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4651 u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1392,(R (R Z5633 u96 96) u112 112),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6756,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z5041 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,(R Z5817 u112 112),Z1594,Z1594⟩,⟨(R (R Z2586 u54 54) u58 58),Z6856,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4248,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1058,Z5419,Z1058,Z1058⟩,⟨(R u104 Z1845 104),Z6208,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2960 121),Z7019,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4450 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5557,Z1235,Z1235⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6600 u119 119),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7305 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z609,Z4706,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5670,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3545,(R Z7630 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),Z5231,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1626 64),(R Z5846 u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2659,Z6888,Z2659,Z2659⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5241 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1678 1),Z5858,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6893,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z5424 u112 112),Z1070,Z1070⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6240,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7026 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4461 u96 96),Z387,Z387⟩,⟨(R u57 Z1253 57),Z5564,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨Z625,Z4720,Z625,Z625⟩,⟨Z1464,(R Z5680 u112 112),Z1464,Z1464⟩,⟨Z2347,Z6794,Z2347,Z2347⟩,⟨Z3563,(R Z7650 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5302,Z908,Z908⟩,⟨Z1729,Z6004,Z1729,Z1729⟩,⟨(R Z2767 u119 119),Z6922,(R Z2767 u119 119),(R Z2767 u119 119)⟩⟩,⟨⟨Z288,Z4339,Z288,Z288⟩,⟨Z1105,(R Z5442 u96 96),Z1105,Z1105⟩,⟨Z1905,Z6328,Z1905,Z1905⟩,⟨(R u121 Z3047 121),Z7092,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4558,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5596 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6718,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4962,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1496,(R Z5737 u112 112),Z1496,Z1496⟩,⟨Z2441,Z6818,Z2441,Z2441⟩,⟨Z3596,Z7738,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3947 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R (R Z5345 u96 96) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1764,Z6068,Z1764,Z1764⟩,⟨Z2838,(R Z6957 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z310 7),Z4400,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z5487,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1952 104),(R Z6444 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7172 u116 116) u119 119),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4622 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1368,(R Z5616 u96 96),Z1368,Z1368⟩,⟨(R u108 Z2224 108),Z6741,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3443,(R Z7510 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z702,Z5011,Z702,Z702⟩,⟨Z1563,Z5784,Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z6841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,(R Z7794 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5396,Z1023,Z1023⟩,⟨Z1813,Z6142,Z1813,Z1813⟩,⟨(R u121 Z2949 121),Z6994,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4435 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5513 u96 96),Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z6532 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z3221 64),Z7262,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4667 u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1401,(R Z5639 u96 96),Z1401,Z1401⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩,⟨⟨(R Z779 u12 12),Z5052,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5827,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2612 u116 116),Z6863,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R Z5246 u96 96),Z882,Z882⟩,⟨(R u65 Z1695 65),Z5958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6899 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z5429,Z1075,Z1075⟩,⟨Z1876,Z6256,Z1876,Z1876⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4466 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5571 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),(R Z6652 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z7363,Z3326,Z3326⟩⟩,⟨⟨Z644,Z4933,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5689 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,Z7660,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5312,Z917,Z917⟩,⟨Z1746,(R Z6022 u116 116),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6926,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z293,Z4352,Z293,Z293⟩,⟨Z1114,Z5463,Z1114,Z1114⟩,⟨Z1919,Z6368,Z1919,Z1919⟩,⟨(R u121 Z3057 121),Z7130,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4582,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1337,(R Z5602 u96 96),Z1337,Z1337⟩,⟨(R u108 Z2164 108),Z6723,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3388,(R Z7459 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z681,Z4971,Z681,Z681⟩,⟨(R u126 Z1533 126),Z5748,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6822,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3611,(R Z7746 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4070 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z5350 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨(R Z2849 u56 56),(R Z6969 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5493 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6464,Z1957,Z1957⟩,⟨(R u126 Z3198 126),Z7185,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4636,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,(R Z5623 u96 96),Z1384,Z1384⟩,⟨(R u108 Z2270 108),(R Z6747 u119 119),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1569,(R Z5797 u112 112),Z1569,Z1569⟩,⟨(R u121 Z2551 121),(R Z6847 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,(R Z7802 u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨Z1036,(R Z5402 u112 112),Z1036,Z1036⟩,⟨Z1817,Z6172,Z1817,Z1817⟩,⟨(R u121 Z2953 121),Z7003,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4440 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5517 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6548,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7275,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4674,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u84 Z1422 84),(R Z5645 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2323,Z6769,Z2323,Z2323⟩,⟨Z3522,(R Z7610 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5204,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u64 Z1613 64),Z5834,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2620,Z6871,Z2620,Z2620⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R Z5270 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z6905,Z2719,Z2719⟩⟩,⟨⟨Z261,Z4311,Z261,Z261⟩,⟨Z1082,(R Z5433 u96 96),Z1082,Z1082⟩,⟨Z1893,Z6272,Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7059,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4499,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5579,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6704 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z7404,Z3353,Z3353⟩⟩,⟨⟨Z650,Z4942,Z650,Z650⟩,⟨Z1478,Z5698,Z1478,Z1478⟩,⟨Z2401,Z6806,Z2401,Z2401⟩,⟨Z3581,(R Z7672 u119 119),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z5320 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6935,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z297,Z4368,Z297,Z297⟩,⟨Z1123,Z5473,Z1123,Z1123⟩,⟨Z1923,Z6404,Z1923,Z1923⟩,⟨Z3069,Z7149,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z482 76),Z4592,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1341,(R Z5607 u96 96),Z1341,Z1341⟩,⟨Z2187,(R Z6729 u116 116),Z2187,Z2187⟩,⟨Z3415,(R Z7472 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z686,(R Z4982 u96 96),Z686,Z686⟩,⟨(R u126 Z1545 126),Z5766,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z6829,Z2507,Z2507⟩,⟨Z3644,(R Z7757 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4095 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5369,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z6108,Z1788,Z1788⟩,⟨(R (R u120 (R (R Z2926 u116 116) u119 119) 120) u128 128),Z6976,(R (R u120 (R (R Z2926 u116 116) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4424 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5501,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1965 104),(R Z6486 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3206 126),Z7204,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4647,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1389,(R Z5630 u96 96),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6752,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3471,Z7569,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z5036 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5809,Z1579,Z1579⟩,⟨(R (R Z2581 u54 54) u58 58),Z6853,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3677,(R Z7822 u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4239,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1051,Z5410,Z1051,Z1051⟩,⟨Z1828,Z6200,Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z7010,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4444 u96 96) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5540,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u104 Z2057 104),Z6580,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7298,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4691,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1429 84),(R Z5652 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,Z6776,Z2332,Z2332⟩,⟨Z3531,(R Z7617 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1623,(R Z5841 u112 112),Z1623,Z1623⟩,⟨Z2634,Z6885,Z2634,Z2634⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z5294 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1713,Z5992,Z1713,Z1713⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6915 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4318 u96 96),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5437 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,Z6300,Z1899,Z1899⟩,⟨(R u57 Z3033 57),Z7073,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1288,(R Z5588 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7427,Z3372,Z3372⟩⟩,⟨⟨Z654,Z4951,Z654,Z654⟩,⟨Z1485,Z5730,Z1485,Z1485⟩,⟨Z2413,Z6811,Z2413,Z2413⟩,⟨Z3591,Z7712,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z5341 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1760,Z6052,Z1760,Z1760⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4387,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1127,Z5480,Z1127,Z1127⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6424,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7156 u116 116),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z486,Z4603,Z486,Z486⟩,⟨Z1351,(R Z5611 u96 96),Z1351,Z1351⟩,⟨(R Z2213 u44 44),Z6733,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7503,Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z4989 u96 96),Z695,Z695⟩,⟨Z1554,(R Z5772 u112 112),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6837 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7779,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4104,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5385,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1797,Z6124,Z1797,Z1797⟩,⟨(R u57 Z2945 57),Z6985,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4430 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5508,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z6508,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7229,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4654 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,(R (R Z5634 u96 96) u112 112),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6757,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3500,Z7590,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z5043,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R Z5818 u112 112),Z1597,Z1597⟩,⟨Z2596,Z6857,Z2596,Z2596⟩,Z3710⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4251,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1060,Z5420,Z1060,Z1060⟩,⟨(R u108 Z1846 108),Z6212,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2961 121),(R Z7020 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4451 u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),Z5558,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2069 104),Z6602,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7313,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z615,Z4707,Z615,Z615⟩,⟨(R u76 Z1436 76),Z5671,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2342,Z6786,Z2342,Z2342⟩,⟨Z3546,Z7636,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R Z5235 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z5848 u112 112),Z1659,Z1659⟩,⟨(R (R Z2660 u116 116) u119 119),Z6889,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5242 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u119 119),Z6894,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4282,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z5425,Z1072,Z1072⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6244,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7034 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4462 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z5565,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6644,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R Z7341 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z631,Z4732,Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),Z5682,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6795,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,Z7653,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨Z1741,Z6006,Z1741,Z1741⟩,⟨(R Z2769 u119 119),Z6923,(R Z2769 u119 119),(R Z2769 u119 119)⟩⟩,⟨⟨Z289,(R Z4343 u112 112),Z289,Z289⟩,⟨Z1107,Z5453,Z1107,Z1107⟩,⟨Z1908,(R Z6348 u119 119),Z1908,Z1908⟩,⟨(R u121 Z3048 121),Z7100,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4562 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5597 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6719,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3384,(R Z7442 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4964,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1497,Z5741,Z1497,Z1497⟩,⟨Z2444,Z6819,Z2444,Z2444⟩,⟨Z3606,(R Z7739 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z5346 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨Z2839,Z6964,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z314 7),Z4404,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5488 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1953 104),(R Z6448 u119 119),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7173,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4623 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1372,(R (R Z5618 u96 96) u112 112),Z1372,Z1372⟩,⟨Z2226,Z6742,Z2226,Z2226⟩,⟨Z3445,Z7513,Z3445,Z3445⟩⟩,⟨⟨Z703,Z5015,Z703,Z703⟩,⟨Z1564,Z5791,Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z6842,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7795 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4201 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5397 u112 112),Z1025,Z1025⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨(R u121 Z2950 121),Z6995,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4436 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R Z5514 u96 96) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),Z6536,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7263 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4668 u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1407,(R Z5641 u96 96),Z1407,Z1407⟩,⟨(R (R Z2316 u46 46) u61 61),Z6766,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7602,Z3517,Z3517⟩⟩,⟨⟨(R Z780 u12 12),Z5053,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1605 u79 79),Z5828,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2613,Z6866,Z2613,Z2613⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R Z5261 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z6900 u119 119),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4306,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5430,Z1076,Z1076⟩,⟨Z1879,Z6260,Z1879,Z1879⟩,⟨(R u57 Z3020 57),(R Z7051 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4467 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5575,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z6664,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,Z7367,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u79 79),Z4935,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1474,(R Z5691 u112 112),Z1474,Z1474⟩,⟨(R u126 Z2393 126),Z6800,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,(R Z7665 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5314 u96 96),Z928,Z928⟩,⟨Z1752,(R Z6028 u119 119),Z1752,Z1752⟩,⟨(R u126 Z2803 126),Z6929,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z294,Z4356,Z294,Z294⟩,⟨Z1116,(R Z5466 u112 112),Z1116,Z1116⟩,⟨Z1920,Z6380,Z1920,Z1920⟩,⟨(R u121 Z3058 121),(R Z7135 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4584,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1338,(R Z5603 u96 96),Z1338,Z1338⟩,⟨(R u108 Z2173 108),Z6724,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3390,Z7461,Z3390,Z3390⟩⟩,⟨⟨Z683,Z4978,Z683,Z683⟩,⟨(R u126 Z1535 126),Z5749,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6823,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4071 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5351 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1771,(R Z6094 u116 116),Z1771,Z1771⟩,⟨(R Z2850 u56 56),Z6972,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4418,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6468,Z1959,Z1959⟩,⟨(R u126 Z3199 126),Z7195,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4642,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1385,(R Z5624 u96 96),Z1385,Z1385⟩,⟨(R u108 Z2271 108),Z6748,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3456,(R Z7537 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),Z5027,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z5800 u112 112),Z1574,Z1574⟩,⟨Z2556,Z6848,Z2556,Z2556⟩,⟨Z3671,(R Z7806 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4224,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,Z5404,Z1044,Z1044⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨(R u121 Z2954 121),Z7006,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4441 u96 96) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5519 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R Z6562 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3260 u128 128),(R Z7276 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4679,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u76 Z1423 76),(R Z5646 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2325,Z6770,Z2325,Z2325⟩,⟨Z3524,Z7612,Z3524,Z3524⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1614,Z5837,Z1614,Z1614⟩,⟨Z2623,(R Z6872 u116 116),Z2623,Z2623⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5275,Z899,Z899⟩,⟨(R u65 Z1704 65),Z5980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6906,Z2735,Z2735⟩⟩,⟨⟨Z263,Z4312,Z263,Z263⟩,⟨Z1088,(R Z5434 u96 96),Z1088,Z1088⟩,⟨Z1894,Z6284,Z1894,Z1894⟩,⟨(R u57 Z3030 57),Z7060,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),(R Z6708 u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,(R Z7409 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),(R Z4945 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1479,Z5715,Z1479,Z1479⟩,⟨Z2402,Z6808,Z2402,Z2402⟩,⟨Z3583,Z7675,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z943,(R Z5327 u96 96),Z943,Z943⟩,⟨Z1757,Z6040,Z1757,Z1757⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6937,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z298,(R Z4371 u96 96),Z298,Z298⟩,⟨Z1124,(R Z5474 u112 112),Z1124,Z1124⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨Z3071,(R Z7150 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4594 u112 112),Z483,Z483⟩,⟨Z1346,(R Z5608 u96 96),Z1346,Z1346⟩,⟨Z2189,(R Z6730 u119 119),Z2189,Z2189⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩,⟨⟨Z687,(R (R Z4984 u96 96) u112 112),Z687,Z687⟩,⟨(R u126 Z1546 126),Z5767,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z6831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R (R Z7768 u116 116) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5371,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1790,Z6112,Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z6979,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4426 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5502,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1966 104),(R Z6488 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3207 126),Z7220,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4648,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1390,(R Z5631 u96 96),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6754,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3472,Z7571,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,Z5810,Z1590,Z1590⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6854 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3679,(R (R Z7832 u116 116) u119 119),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4240,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1053,Z5413,Z1053,Z1053⟩,⟨Z1834,Z6202,Z1834,Z1834⟩,⟨(R u121 Z2958 121),(R Z7014 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4446 u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1224 120),Z5549,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6592,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7299,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨(R u76 Z1430 76),(R Z5656 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6780,Z2334,Z2334⟩,⟨Z3533,(R Z7621 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),Z5221,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1624 64),(R Z5842 u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2637,Z6886,Z2637,Z2637⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5296 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,Z5994,Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6916 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4319 u96 96),Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5438 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,Z6304,Z1900,Z1900⟩,⟨(R u57 Z3034 57),Z7074,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4539,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1302,(R (R Z5591 u96 96) u112 112),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4952,Z657,Z657⟩,⟨Z1487,(R Z5732 u112 112),Z1487,Z1487⟩,⟨Z2425,Z6812,Z2425,Z2425⟩,⟨Z3593,(R Z7717 u119 119),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z5342 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1761,Z6056,Z1761,Z1761⟩,⟨(R u126 Z2818 126),(R Z6944 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4391,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,Z5483,Z1128,Z1128⟩,⟨(R (R Z1949 u46 46) u54 54),Z6428,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u108 Z3107 108),(R Z7157 u119 119),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z491,Z4616,Z491,Z491⟩,⟨Z1355,(R Z5612 u96 96),Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z6735,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,Z7504,Z3428,Z3428⟩⟩,⟨⟨Z699,(R Z4990 u96 96),Z699,Z699⟩,⟨Z1555,(R Z5773 u112 112),Z1555,Z1555⟩,⟨(R u121 Z2538 121),(R Z6838 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3656,(R Z7780 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5386,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R u57 Z2946 57),Z6986,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4431 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5509 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z6512,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z578 76),(R Z4655 u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1394,(R (R Z5636 u96 96) u112 112),Z1394,Z1394⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6758,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3501,(R Z7595 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5821 u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2607 u116 116),Z6860,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨Z194,Z4252,Z194,Z194⟩,⟨Z1062,Z5421,Z1062,Z1062⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6224,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2962 121),(R Z7021 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4452 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6620,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4708,Z620,Z620⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5672,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2344,Z6790,Z2344,Z2344⟩,⟨Z3547,Z7637,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R Z5236 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5849 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6890,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5243 u96 96),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6895,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4283,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z5426,Z1073,Z1073⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7035 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4463 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5568 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6646 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7342 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z632,(R Z4924 u96 96),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z5686,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6796,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,Z7654,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,Z5308,Z910,Z910⟩,⟨Z1743,Z6008,Z1743,Z1743⟩,⟨Z2770,Z6924,Z2770,Z2770⟩⟩,⟨⟨Z290,(R Z4344 u112 112),Z290,Z290⟩,⟨Z1108,(R Z5457 u112 112),Z1108,Z1108⟩,⟨Z1911,Z6352,Z1911,Z1911⟩,⟨(R u121 Z3055 121),(R Z7105 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z472,(R Z4563 u112 112),Z472,Z472⟩,⟨Z1331,(R Z5598 u96 96),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),Z6720,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,Z7446,Z3385,Z3385⟩⟩,⟨⟨Z679,Z4965,Z679,Z679⟩,⟨Z1498,Z5742,Z1498,Z1498⟩,⟨(R (R Z2449 u79 79) u112 112),Z6820,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3609,Z7741,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5347 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,Z6076,Z1767,Z1767⟩,⟨(R Z2847 u56 56),Z6965,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4406,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5490 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1954 104),Z6452,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7179,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4630,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R Z5619 u96 96),Z1375,Z1375⟩,⟨Z2233,Z6745,Z2233,Z2233⟩,⟨Z3446,Z7516,Z3446,Z3446⟩⟩,⟨⟨Z704,Z5016,Z704,Z704⟩,⟨Z1565,Z5794,Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6845,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R (R Z7796 u116 116) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4203 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5399 u112 112),Z1032,Z1032⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨(R u121 Z2951 121),(R Z6999 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4438 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5515 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6538,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3256,Z7265,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z584 76),(R Z4670 u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5642 u96 96),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6767,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z7603 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z783 u12 12),Z5056,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1611,Z5830,Z1611,Z1611⟩,⟨Z2616,(R Z6867 u116 116),Z2616,Z2616⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z5266,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),Z5964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6901,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨Z1077,(R Z5431 u96 96),Z1077,Z1077⟩,⟨Z1885,Z6264,Z1885,Z1885⟩,⟨(R u57 Z3021 57),Z7055,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4468 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5576,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z6668 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z7370,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u79 79),Z4936,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1475,(R Z5692 u112 112),Z1475,Z1475⟩,⟨(R u126 Z2394 126),(R Z6804 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,Z7667,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z5316,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1754,Z6030,Z1754,Z1754⟩,⟨(R u126 Z2806 126),(R Z6931 u119 119),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z295,Z4364,Z295,Z295⟩,⟨Z1118,Z5471,Z1118,Z1118⟩,⟨Z1921,(R Z6394 u116 116),Z1921,Z1921⟩,⟨(R u121 Z3059 121),Z7137,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4587,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1339,(R Z5604 u96 96),Z1339,Z1339⟩,⟨(R u108 Z2175 108),Z6725,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3412,(R Z7466 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z684,(R Z4980 u96 96),Z684,Z684⟩,⟨(R u126 Z1536 126),Z5752,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2453 u79 79),Z6826,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3620,(R Z7752 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4072 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z5359,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,(R Z6100 u119 119),Z1773,Z1773⟩,⟨Z2851,Z6973,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z319 71),Z4419,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1961 104),Z6472,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3204 126),(R Z7200 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4644,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1387,(R (R Z5625 u96 96) u112 112),Z1387,Z1387⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6749,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3458,Z7543,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),Z5031,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R Z5801 u112 112),Z1577,Z1577⟩,⟨Z2560,Z6849,Z2560,Z2560⟩,⟨Z3674,(R (R Z7817 u116 116) u119 119),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4227 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,Z5406,Z1046,Z1046⟩,⟨Z1821,Z6188,Z1821,Z1821⟩,⟨(R u121 Z2955 121),(R Z7007 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4442 u96 96) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R Z5520 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2018 71),Z6572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3261 u119 119) u128 128),Z7294,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4686,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1424,(R Z5648 u96 96),Z1424,Z1424⟩,⟨Z2326,Z6772,Z2326,Z2326⟩,⟨Z3527,Z7615,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z5209 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1615 64),(R Z5838 u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2629,(R (R Z6883 u116 116) u119 119),Z2629,Z2629⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5283,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z5984,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z6908,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4313,Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5435 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,(R Z6288 u116 116),Z1895,Z1895⟩,⟨(R u57 Z3031 57),Z7061,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,(R Z4527 u112 112),Z436,Z436⟩,⟨(R u121 Z1280 121),Z5583,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z6712 u116 116) u119 119),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩,⟨⟨Z652,Z4948,Z652,Z652⟩,⟨Z1481,(R Z5718 u112 112),Z1481,Z1481⟩,⟨Z2404,Z6809,Z2404,Z2404⟩,⟨Z3585,Z7705,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z5333 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1758,Z6044,Z1758,Z1758⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6938,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4372 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1125,Z5476,Z1125,Z1125⟩,⟨Z1931,Z6412,Z1931,Z1931⟩,⟨(R u64 Z3078 64),Z7152,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z484,(R Z4595 u112 112),Z484,Z484⟩,⟨Z1347,(R Z5609 u96 96),Z1347,Z1347⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨Z3424,Z7494,Z3424,Z3424⟩⟩,⟨⟨Z692,(R Z4985 u96 96),Z692,Z692⟩,⟨(R Z1547 u96 96),(R Z5768 u112 112),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2512 57),Z6832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7769,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,⟨(R u84 Z1017 84),(R Z5375 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,Z6118,Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z6980 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4427 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5504,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,(R Z6492 u119 119),Z1975,Z1975⟩,⟨(R u126 Z3208 126),(R Z7225 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4650 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,(R (R Z5632 u96 96) u112 112),Z1391,Z1391⟩,⟨(R u108 Z2282 108),Z6755,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3489,(R Z7577 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z5040 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,Z5812,Z1592,Z1592⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6855 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3707,(R (R Z7842 u116 116) u119 119),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4246,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1054,Z5414,Z1054,Z1054⟩,⟨(R (R Z1839 u40 40) u44 44),Z6206,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2959 121),Z7016,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4447 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5550,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6596 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7300,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5661,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2336,Z6783,Z2336,Z2336⟩,⟨Z3534,(R Z7622 u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z5222 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1625 64),(R Z5845 u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2655,Z6887,Z2655,Z2655⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5297 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,Z5996,Z1724,Z1724⟩,⟨Z2764,Z6919,Z2764,Z2764⟩⟩,⟨⟨Z271,(R Z4320 u96 96),Z271,Z271⟩,⟨Z1103,(R Z5439 u96 96),Z1103,Z1103⟩,⟨Z1902,Z6308,Z1902,Z1902⟩,⟨(R u121 Z3045 121),Z7075,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4545,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5592 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨Z3375,(R Z7432 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4953 u96 96),Z663,Z663⟩,⟨Z1490,(R Z5734 u112 112),Z1490,Z1490⟩,⟨Z2427,(R Z6816 u116 116),Z2427,Z2427⟩,⟨Z3594,Z7734,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z5343 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1762,Z6060,Z1762,Z1762⟩,⟨Z2836,Z6947,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),Z4392,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5484,Z1129,Z1129⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6440,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7161 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4619,Z493,Z493⟩,⟨Z1358,(R Z5613 u96 96),Z1358,Z1358⟩,⟨(R u108 Z2220 108),Z6738,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3430,Z7505,Z3430,Z3430⟩⟩,⟨⟨Z700,Z5008,Z700,Z700⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6839,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,(R Z7781 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5388,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1805,Z6136,Z1805,Z1805⟩,⟨(R u57 Z2947 57),(R Z6990 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4432 u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),(R Z5511 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6524,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3219 64),Z7250,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4659 u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1395,(R (R Z5637 u96 96) u112 112),Z1395,Z1395⟩,⟨(R (R u108 Z2289 108) u112 112),Z6761,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3503,(R Z7596 u119 119),Z3503,Z3503⟩⟩,⟨⟨Z773,Z5047,Z773,Z773⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5822 u112 112),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2608 u116 116),(R Z6861 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4262 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z5422,Z1064,Z1064⟩,⟨(R u104 Z1851 104),(R Z6232 u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4454 u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),Z5561,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6622 u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4715,Z621,Z621⟩,⟨Z1447,(R Z5673 u112 112),Z1447,Z1447⟩,⟨Z2345,(R Z6791 u116 116),Z2345,Z2345⟩,⟨Z3548,(R Z7641 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),(R Z5237 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R Z5852 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6891,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32274 ok32274)
