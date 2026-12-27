import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 15302172834) (lf 125358553464916) (lf 15302172834) (lf 15302172834)) (node (lf 8043708269824413548682) (lf 6493974564656153624584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 936839988938145830) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 15301927012) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174686353) (lf 1035937872303685684) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823360086160) (lf 6051207673089068548108) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1859795)) (node (node (lf 1543675923) (lf 126452897726560) (lf 1543675923) (lf 1543675923)) (node (lf 1564831) (lf 116554675683386) (lf 1564831) (lf 1564831)) (node (lf 66526426882133) (lf 7305631310497920057364) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 131948912312348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 1035945568885276758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738332016672) (lf 7305631313796454940698) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277119))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15301640288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 7674593206973476683784) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 855785091249979448) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 79174300680324) (lf 109960223064116) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638441930775) (lf 125351037239348) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (lf 2023639)) (node (node (lf 5704491029) (lf 13690830876) (lf 5704491029) (lf 5704491029)) (node (lf 5033730115) (lf 8412670170690432434248) (lf 5033730115) (lf 5033730115)) (node (lf 8120967257) (lf 828743702276407316) (lf 8120967257) (lf 8120967257)) (lf 3293467)) (node (node (lf 1279039888305586188) (lf 12214255668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 1053968763756265568) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 738678306798600224) (lf 57731139018789) (lf 57731139018789)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 9060122635) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 116553870164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7969876220142187741192) (lf 7449862223) (lf 7449862223)) (node (lf 16040943847) (lf 7674737355146901635140) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 954863182198259723) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 8855337975369133785142) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 7969822179145682452492) (lf 52232775721031) (lf 52232775721031)) (lf 16577847487)) (node (node (lf 84023517546408279781031942) (lf 125351036878876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 1117002666804510792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1558297154224275482) (lf 6789122477532624715798) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179)) (node (node (lf 10671579287) (lf 117659958689846) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 972865487422292000) (lf 57731273252903) (lf 57731273252903)) (lf 3473749))) (node (node (node (lf 73735) (lf 1138740) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 125351037239340) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 5682263784414951669772) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 972891875701358672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 981894678989979720) (lf 5435957257) (lf 5435957257)) (node (lf 16644513974) (lf 1116992771199860790) (lf 16644513974) (lf 16644513974)) (node (lf 122609976631495) (lf 8191029990041315360788) (lf 122609976631495) (lf 122609976631495)) (lf 3350935)) (node (node (lf 5972877321) (lf 1117002666804314140) (lf 5972877321) (lf 5972877321)) (node (lf 125908377247941) (lf 9150666036628746534988) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913153249393756454942) (lf 792716004769005590) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 6644129827) (lf 116561655005256) (lf 6644129827) (lf 6644129827)) (node (lf 936859236700815496) (lf 6124994647185017716744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 972867686445547556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 15302172804) (lf 119861129461846) (lf 15302172804) (lf 15302172804)) (node (lf 8634058124478159274122) (lf 7674566185375712411656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 7969822195638356869162) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 15704612970) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 6125012663782550487052) (lf 6107603027) (lf 6107603027)) (lf 2023543)) (node (node (lf 12013707411) (lf 136347495694347) (lf 12013707411) (lf 12013707411)) (node (lf 1564849) (lf 131948912312378) (lf 1564849) (lf 1564849)) (node (lf 6510288983) (lf 6272631656766815633428) (lf 6510288983) (lf 6510288983)) (lf 3326223)) (node (node (lf 86871821664394) (lf 1117024657037197340) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821735768159698950) (lf 9150611998930776129622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 6494019610548032061466) (lf 7181492323) (lf 7181492323)) (lf 3178821))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 16643981408) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 7231916385199915925512) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076833839) (lf 7674737348549831868472) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 116557561364532) (lf 253969) (lf 253969)) (node (lf 93696104730989123407855638) (lf 1117018059967332404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531270608053633044) (lf 738667311682322444) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577650871)) (node (node (lf 10000416900) (lf 15301640220) (lf 10000416900) (lf 10000416900)) (node (lf 13624713411) (lf 8486466154184659615816) (lf 13624713411) (lf 13624713411)) (node (lf 136903762043081) (lf 7674737328758622568468) (lf 136903762043081) (lf 136903762043081)) (lf 3522845)) (node (node (lf 4228128799) (lf 14227767348) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 1117021358502264928) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603338648727093284) (lf 792721502327144480) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 9060122652) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510409228) (lf 954873077803057196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 909834883848290372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 981884783653765174) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 954863183003811894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 972854492306014220) (lf 65427317907527) (lf 65427317907527)) (lf 16510599358)) (node (node (lf 963857191810515078) (lf 900819985864507420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115943860034904068) (lf 9150611991234194735176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610245066907) (lf 720658410730946582) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 5903624711100845686792) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 7969759141945038684196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 1117024657037197356) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 6272559594774731063308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124760752) (lf 1071975465952804952) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 9150666024534118629430) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609976533143) (lf 6125012668180596998164) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 5972959253) (lf 116554675683356) (lf 5972959253) (lf 5972959253)) (node (lf 8412670172896167502018) (lf 9150548947436481200212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245099679) (lf 7674728322658879438870) (lf 122610245099679) (lf 122610245099679)) (lf 3522869)) (node (node (lf 15235063971) (lf 125357748158536) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 7231799291609604079624) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 6789194543922755797030) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 131955757547606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 6493992579054663139336) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 882798992432857130) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 100067571941522) (lf 1035944469373550644) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698586323) (lf 7231817308207136849932) (lf 14698586323) (lf 14698586323)) (lf 7986798679)) (node (node (lf 14161207443) (lf 1080990361923141643) (lf 14161207443) (lf 14161207443)) (node (lf 12819243169) (lf 8043699260418551283784) (lf 12819243169) (lf 12819243169)) (node (lf 53332287332425) (lf 6789149498030877360148) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 981871590588432522) (lf 13422362668) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127007486173379) (lf 1035947767908532314) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789603) (lf 882790196339834906) (lf 15369789603) (lf 15369789603)) (lf 3162439))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 131956831289446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 828737105206640648) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 7674755362948341383224) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 126452897726516) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 1026920777309962294) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 7453250294686092181516) (lf 117112149942421) (lf 117112149942421)) (lf 66527500640313)) (node (node (lf 116558232961156) (lf 16643981340) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 8412697192288196706376) (lf 14161600707) (lf 14161600707)) (node (lf 136354006221012) (lf 7969903248337021779988) (lf 136354006221012) (lf 136354006221012)) (lf 3227941)) (node (node (lf 6375596059) (lf 15435874356) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 9150666049822886068324) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909249589412) (lf 7305793446681575456800) (lf 125909249589412) (lf 125909249589412)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 116557292929052) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 963886874261880876) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 909801898499457032) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 972885278631592004) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 109960223064122) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 8486466144289054965814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110882003) (lf 6124994653782087483412) (lf 122610110882003) (lf 122610110882003)) (lf 991329)) (node (node (lf 2214780949) (lf 6442926108) (lf 2214780949) (lf 2214780949)) (node (lf 125907840311491) (lf 8855491107652069310536) (lf 125907840311491) (lf 125907840311491)) (node (lf 122060489179290) (lf 7969732112650693017622) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 6509830173) (lf 14227767354) (lf 6509830173) (lf 6509830173)) (node (lf 119311039013063) (lf 7305577260705321746440) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726941383) (lf 7674674287159932289060) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 1122313) (lf 14228217940) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 116553870164020) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 7231790286609372577804) (lf 132505178595529) (lf 132505178595529)) (lf 974899)) (node (node (lf 10805715081) (lf 1053958868151468043) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 109957605818426) (lf 1564735) (lf 1564735)) (node (lf 8191327264458147414166) (lf 7305604288900155785236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 3825475593) (lf 1117009263874179100) (lf 3825475593) (lf 3825475593)) (node (lf 8412670172895966150788) (lf 1035944469373648980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 891795196571336726) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 12013887651) (lf 136352864600136) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 7969669054559328321544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 7453313359374526644262) (lf 66528037642341) (lf 66528037642341)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 126458467762266) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 738665112659066888) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857656139978) (lf 828759095439196208) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 100059182432267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 1117010363385823284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 6125039685380314759180) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 1220629) (lf 426012) (lf 1220629) (lf 1220629)) (node (lf 12416589985) (lf 8855355999663247949896) (lf 12416589985) (lf 12416589985)) (node (lf 5973385289) (lf 765693307493105684) (lf 5973385289) (lf 5973385289)) (lf 3522841)) (node (node (lf 18143888187405) (lf 15301640236) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1035953265466703968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 6272631663363885400096) (lf 15772442819) (lf 15772442819)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 128654337392778) (lf 116553870114860) (lf 128654337392778) (lf 128654337392778)) (node (lf 6375989323) (lf 855758702970912776) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 7305793463174249873470) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302673) (lf 100059450884107) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 7822320307239519846454) (lf 135802102669463) (lf 135802102669463)) (node (lf 972894631594852500) (lf 792710507210866700) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712122552)) (node (node (lf 3691241495) (lf 128649974349852) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 1026930672914923592) (lf 1613893) (lf 1613893)) (node (lf 1794139) (lf 972858890352525332) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 10805829787) (lf 12214288438) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874309) (lf 5534653800828964536328) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273482279) (lf 7969885240535582031904) (lf 57731273482279) (lf 57731273482279)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 119852807454731) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 117654187327532) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 972852293282758664) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 936857581124190278) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 9328918586) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 1026920777310273590) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653084887) (lf 7010438369321756573716) (lf 135804653084887) (lf 135804653084887)) (lf 3227907)) (node (node (lf 2214780937) (lf 109957605818396) (lf 2214780937) (lf 2214780937)) (node (lf 112713432342661) (lf 9150548943038434689100) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034775) (lf 747680008495218710) (lf 53332690034775) (lf 53332690034775)) (lf 3260721)) (node (node (lf 1335331) (lf 15704342586) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 666607518621007880) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846534) (lf 7453367401470543560740) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162463))) (node (node (node (lf 79174032212100) (lf 786439) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842879504) (lf 954873077803057204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 132505178546321) (lf 7969660049559096819724) (lf 132505178546321) (lf 132505178546321)) (lf 1666396739890462770)) (node (node (lf 14027071633) (lf 117657073090646) (lf 14027071633) (lf 14027071633)) (node (lf 11732412989545260630046) (lf 1080973869248479290) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 10330573028833030750228) (lf 1117012562409111580) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 56629748359235) (lf 981902372954128470) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332689952801) (lf 6125039693076896153626) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 55528894341157) (lf 136353133035596) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 7674539163777948139528) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282160193960349040712) (lf 828753597881057318) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457383))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 126458065109076) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 6789122469836043321352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 972868785957175334) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 109960827576452) (lf 15301959780) (lf 109960827576452) (lf 109960827576452)) (node (lf 131953275027600) (lf 1080973869248479284) (lf 131953275027600) (lf 131953275027600)) (node (lf 1080978823225868432) (lf 6272568601973985820684) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1859763)) (node (node (lf 1812127763) (lf 126450683084811) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 117654187327546) (lf 12819292335) (lf 12819292335)) (node (lf 5973401685) (lf 7674566191972782178324) (lf 5973401685) (lf 5973401685)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 136347495694364) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217785703672605851654) (lf 1053959967663194198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 6272631660065350516762) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 15435874400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362968260804) (lf 747672311913824264) (lf 114362968260804) (lf 114362968260804)) (node (lf 1957999) (lf 7453367412465659838520) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 109955995041803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772698647) (lf 126450683084852) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 7969714092754625363980) (lf 48933972254741) (lf 48933972254741)) (lf 2023607)) (node (node (lf 5704425477) (lf 14227767324) (lf 5704425477) (lf 5704425477)) (node (lf 6644342851) (lf 8855392028460266979400) (lf 6644342851) (lf 6644342851)) (node (lf 8120901705) (lf 7969849205141493235732) (lf 8120901705) (lf 8120901705)) (lf 3375389)) (node (node (lf 1302559) (lf 475188) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 1080990361923141728) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727339076) (lf 6789149504627947126816) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260747))) (node (node (node (lf 4630618117) (lf 1105948) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 6442926124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 7969885260326791331908) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 135802505322663) (lf 9150485880549023481910) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 828739304229896204) (lf 52232775720983) (lf 52232775720983)) (lf 16040845503)) (node (node (lf 100615985488019) (lf 126450682724380) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926090784102505085681668) (lf 8486529204579442917448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1558297154224209946) (lf 7305631311597431685142) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244331)) (node (node (lf 12819095707) (lf 119858981978166) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 6493884492663606050824) (lf 57730333810761) (lf 57730333810761)) (node (lf 65428391780423) (lf 1071944679627227168) (lf 65428391780423) (lf 65428391780423)) (lf 3490133))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 128649974775852) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 5903624713299868942348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175186128) (lf 8781623070961850581072) (lf 16175186128) (lf 16175186128))) (node (node (lf 3288604689) (lf 109960491696200) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115755) (lf 8486529194683838267446) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 675621314945531924) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 5973155863) (lf 1117004865827602460) (lf 5973155863) (lf 5973155863)) (node (lf 117111747289221) (lf 963886874932985940) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913153249393488019486) (lf 7969822184643240591382) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424565)) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 6272568599774962565128) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 1071946878650482724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 14362083414) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7969714090555602108424) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 828755796904312874) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 16107044871) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 981901273039798324) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 6272586616372495335436) (lf 5704933443) (lf 5704933443)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 1564833) (lf 136347495694394) (lf 1564833) (lf 1564833)) (node (lf 66526426882121) (lf 6493992585651732906004) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 981871590588432522) (lf 426028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127007083520195) (lf 9150621006130030886998) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504023779) (lf 765696606027989018) (lf 15504023779) (lf 15504023779)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968211596) (lf 7305739390291907379208) (lf 114362968211596) (lf 114362968211596)) (node (lf 13503521126143666995278) (lf 7969885253729721565240) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 647185) (lf 117653515960331) (lf 647185) (lf 647185)) (node (lf 105015777091763) (lf 1117021358502264884) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522401300) (lf 6789149493632830849036) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2039929)) (node (node (lf 116558232961156) (lf 15435874332) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 8855401035659521736776) (lf 14161584323) (lf 14161584323)) (node (lf 136903762026697) (lf 7969885233938512265236) (lf 136903762026697) (lf 136903762026697)) (lf 3178785)) (node (node (lf 6375612447) (lf 14630469684) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 1117024657037197408) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 8781442900588476366880) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 3489890315) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 109957605818412) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7969885227341442498568) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 7969930296323065118788) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 100064887046198) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1071933684510949388) (lf 52232641372183) (lf 52232641372183)) (lf 15973728446)) (node (node (lf 963870385950048390) (lf 100062001020956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111478853827) (lf 8634112164368642523208) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245001371) (lf 6272631657866327261206) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614661) (lf 6124985639985762959368) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 765702103586127908) (lf 131407143526599) (lf 131407143526599)) (lf 3424599))) (node (node (node (lf 1237127) (lf 13422362635) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 100062001020980) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461164236816) (lf 6493920523659648335884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16174940336)) (node (node (lf 10805715085) (lf 963886874261880843) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 918844280247222330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068439) (lf 6272586620770541846548) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 3825377289) (lf 1026937269984591900) (lf 3825377289) (lf 3825377289)) (node (lf 7822338331541218279556) (lf 8855419056655101018196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070927) (lf 882787997316579350) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 7305586267904576503816) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 7010591501604692099110) (lf 66528037642343) (lf 66528037642343)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 136353804124246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 7231862342004387381256) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 7969885246033140170794) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 9328918572) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869924) (lf 1053958868151468084) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 7305604284502109274124) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 12013756563) (lf 12013756563)) (node (lf 1515697) (lf 918844281589432392) (lf 1515697) (lf 1515697)) (node (lf 66526963769429) (lf 747678908983590932) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 18143888236565) (lf 14362001452) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 1080983764853325914) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772475619) (lf 909811794104107034) (lf 15772475619) (lf 15772475619)) (lf 3211591))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 136354877866086) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376005711) (lf 7231979435594699227144) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 936849884542795832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 126450682724363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 1080963973643714614) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 7969759128750899150860) (lf 119311307415701) (lf 119311307415701)) (lf 13872496543862660726840)) (node (node (lf 14228299908) (lf 3490021404) (lf 14228299908) (lf 14228299908)) (node (lf 15235342531) (lf 8486484168583169130568) (lf 15235342531) (lf 15235342531)) (node (lf 1117012018962530504) (lf 909808495569223700) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162407)) (node (node (lf 4228112407) (lf 15704342580) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 9150666050922397696102) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 7674728328156437577760) (lf 125909249589412) (lf 125909249589412)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 116553869918219) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 981901273039798316) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 999906876395864132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 116553870163979) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9150548930943806783542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 6272568606372032331796) (lf 119311441748167) (lf 119311441748167)) (lf 925793)) (node (node (lf 1543675913) (lf 136347495383068) (lf 1543675913) (lf 1543675913)) (node (lf 125908377182403) (lf 9150639012831959007304) (lf 125908377182403) (lf 125908377182403)) (node (lf 120410617757850) (lf 738672809240461334) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 53328528777233) (lf 14630469690) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912455614601) (lf 7453151213295266594824) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941351) (lf 7969822192339821985828) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 4899020805) (lf 14362402902) (lf 4899020805) (lf 4899020805)) (node (lf 16040583343) (lf 6442926132) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579145) (lf 7305577262904345001996) (lf 132505178579145) (lf 132505178579145)) (lf 811091)) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 11732412989545260630046) (lf 1026930672914726970) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798002144061571222) (lf 6051252713483388846100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 5972959241) (lf 981902372551442460) (lf 5972959241) (lf 5972959241)) (node (lf 8412670172896167501956) (lf 1080980466318442580) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1004422578034032798) (lf 936831192845123606) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440955)) (node (node (lf 15235113123) (lf 116561923440716) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 675614717875765256) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454227529) (lf 7674674288259443916838) (lf 62129454227529) (lf 62129454227529)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 6789149491433807593480) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139946) (lf 7969930285327948841008) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000833945388945089052676) (lf 100064886702132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112755220) (lf 119853210615860) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 6272613637970259607564) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 3556941843) (lf 12214255644) (lf 3556941843) (lf 3556941843)) (node (lf 104465954111648) (lf 9150503904843137646664) (lf 104465954111648) (lf 104465954111648)) (node (lf 8120901717) (lf 7674674278363839266836) (lf 8120901717) (lf 8120901717)) (lf 3162395)) (node (node (lf 1279039888305635348) (lf 15435874348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486466154191170060422) (lf 1053967664244621408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442787) (lf 6789140497428692369440) (lf 15772442787) (lf 15772442787)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 6442876972) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 882809987549134910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 100064886734902) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 900819987475267638) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 7231952416195958210572) (lf 117112082825364) (lf 117112082825364)) (lf 136905708208312)) (node (node (lf 5838725143) (lf 136347495268380) (lf 5838725143) (lf 5838725143)) (node (lf 46734412161093) (lf 1035937872303882312) (lf 46734412161093) (lf 46734412161093)) (node (lf 52232909905947) (lf 1071938082557460500) (lf 52232909905947) (lf 52232909905947)) (lf 3309863)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (node (lf 44535120437257) (lf 5682227753418909384712) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391796839) (lf 891800694129475616) (lf 65428391796839) (lf 65428391796839)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 136347495137291) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 1117010363385823276) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 999873891047030792) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 972886378143219782) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 126450682773515) (lf 5435957261) (lf 5435957261)) (node (lf 8120639543) (lf 1035927976699232310) (lf 8120639543) (lf 8120639543)) (node (lf 122610110881943) (lf 7305586274501646270484) (lf 122610110881943) (lf 122610110881943)) (lf 3252619)) (node (node (lf 3825475607) (lf 1026930672914726940) (lf 3825475607) (lf 3825475607)) (node (lf 125908377215173) (lf 9150566957436944203852) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690001951) (lf 6494019608349008805910) (lf 53332690001951) (lf 53332690001951)) (lf 3309873)) (node (node (lf 2617548835) (lf 16107044922) (lf 2617548835) (lf 2617548835)) (node (lf 119310502109321) (lf 5682272789415183171592) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846502) (lf 882795693897973796) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244383))) (node (node (node (lf 900799099506311300) (lf 1106016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 963880277192015924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360118984) (lf 8191020978444014092300) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023651)) (node (node (lf 14027202705) (lf 119853210615819) (lf 14027202705) (lf 14027202705)) (node (lf 12819292335) (lf 1117002666804314170) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 6789122476433113088020) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 10330573028833030733832) (lf 125351037239324) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 47834058006599) (lf 8855419057754612645974) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338081) (lf 6272613645666841002010) (lf 6510338081) (lf 6510338081)) (lf 3162431)) (node (node (lf 10773348923200854310916) (lf 117661971955796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 693629116385280008) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757368004680) (lf 8781478932684030279718) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 131955623329876) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478226456714) (lf 7231844327605877866504) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 58830516477995) (lf 7969786166841337839658) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 10134659219) (lf 136347495694343) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 1117012562409111610) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348809) (lf 7969714097152671875092) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 1117018059967332380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821732469624815622) (lf 1080981565830070358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 6493992588950267789338) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 15704342624) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936861435992506508) (lf 6494019600652427411464) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929895) (lf 7674728341350577111096) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112159850864778) (lf 116557292929076) (lf 112159850864778) (lf 112159850864778)) (node (lf 34638307581975) (lf 131948912312372) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 6272631652368769122316) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 5704687637) (lf 14630469660) (lf 5704687637) (lf 5704687637)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 119311441764553) (lf 855765300040679444) (lf 119311441764553) (lf 119311441764553)) (lf 3440925)) (node (node (lf 2214846491) (lf 13422362676) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964805) (lf 1117019159478976608) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339044) (lf 747685506053357600) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 229387) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458380) (lf 136347495383084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 882780300735184904) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 891820485338775620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 963870381587218443) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 9150503894947532996662) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 7969876222341210996748) (lf 48934106488855) (lf 48934106488855)) (lf 16510730462)) (node (node (lf 118209782145171) (lf 128649974415388) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 8634103157169387765832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1558295504352788506) (lf 7674566193072293806102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715)) (node (node (lf 14966579355) (lf 12214599734) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 5534689829625983565832) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 6789149506826970382372) (lf 61029808136231) (lf 61029808136231)) (lf 3539285))) (node (node (node (lf 319495) (lf 12214951990) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 131948912312364) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 6051198665889813790732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175186096) (lf 999913473465630800) (lf 16175186096) (lf 16175186096))) (node (node (lf 5436088337) (lf 1053952273296474184) (lf 5436088337) (lf 5436088337)) (node (lf 34638576115739) (lf 9150611981338590085174) (lf 34638576115739) (lf 34638576115739)) (node (lf 118211661586583) (lf 5903651739295679725588) (lf 118211661586583) (lf 118211661586583)) (lf 3383707)) (node (node (lf 2214764553) (lf 963886874261880860) (lf 2214764553) (lf 2214764553)) (node (lf 125907840311429) (lf 8412679184486756958292) (lf 125907840311429) (lf 125907840311429)) (node (lf 12913148743045081579550) (lf 828744801788035094) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3473717)) (node (node (lf 11476967587) (lf 119860189937736) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211819656) (lf 6493929528659879837704) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129454243941) (lf 6789167522324991524902) (lf 62129454243941) (lf 62129454243941)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 720650714149552136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 7453340383171314171946) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 16107044875) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 116554675683380) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 6493947545257412608012) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 1117024657037197370) (lf 12819308721) (lf 12819308721)) (node (lf 5973401673) (lf 7231862348601457147924) (lf 5973401673) (lf 5973401673)) (lf 3227927)) (node (node (lf 119857371897994) (lf 12214255660) (lf 119857371897994) (lf 119857371897994)) (node (lf 127007486189767) (lf 9150666042126304673878) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 828747000811290650) (lf 15772459235) (lf 15772459235)) (lf 3227973))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 131956697071716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7674674271766769500168) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 891813888269008952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 119852807651339) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 1117024657037197364) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 747674510937079820) (lf 119311307530437) (lf 119311307530437)) (lf 8121032761)) (node (node (lf 14228299922) (lf 15704342556) (lf 14228299922) (lf 14228299922)) (node (lf 15235326147) (lf 9150548940839411433544) (lf 15235326147) (lf 15235326147)) (node (lf 1117012018962530504) (lf 891794097059708948) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277089)) (node (node (lf 2080595991) (lf 786484) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 8855473108646722584676) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369781444) (lf 7969822190140798730272) (lf 15369781444) (lf 15369781444)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 9328558108) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 1026930672914726956) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 891787499989942280) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 8191291225207982391364) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 963870382258569270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 5682272796012252938260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135255903944894)) (node (node (lf 963870386419851398) (lf 1035927976698888220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907571876035) (lf 8855473093253559795784) (lf 125907571876035) (lf 125907571876035)) (node (lf 122060489244874) (lf 6493992586751244533782) (lf 122060489244874) (lf 122060489244874)) (lf 3440941)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 6493920521460625080328) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 7969786163542802956324) (lf 131407143526567) (lf 131407143526567)) (lf 3539287))) (node (node (node (lf 1368199) (lf 13422911560) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 1026920777309929524) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 6789068428839538032652) (lf 114912858317001) (lf 114912858317001)) (lf 974947)) (node (node (lf 11879456909) (lf 981901273039798283) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 954873077803057210) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804116066455) (lf 7010456383720266088468) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 5972860937) (lf 1035944469373550620) (lf 5972860937) (lf 5972860937)) (node (lf 8412634141899923931268) (lf 9150566961834990714964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 7674737329858134196246) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 12013854883) (lf 128656283091016) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7453160220494521352200) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 7231952430489609371686) (lf 62129454243913) (lf 62129454243913)) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3260783) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 14630518874) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 7305649318299359805448) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 972870984980430890) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 136347495268363) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869908) (lf 1117009263874179124) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 693631315408535564) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 14161240211) (lf 14161240211)) (node (lf 1515681) (lf 8412634141893413404744) (lf 1515681) (lf 1515681)) (node (lf 6510288981) (lf 6494019607249497178132) (lf 6510288981) (lf 6510288981)) (lf 3408153)) (node (node (lf 18143888236557) (lf 14630469676) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 1117012562409160794) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007363) (lf 936833391868379162) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 136355146301546) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449747535) (lf 7305766411889671651336) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 972878681561825336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 136347495333899) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1116992771199549494) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551708356) (lf 765688909446594572) (lf 118761551708356) (lf 118761551708356)) (lf 136905775325369)) (node (node (lf 1237015) (lf 116553870049308) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 8855419050058031251528) (lf 14161633475) (lf 14161633475)) (node (lf 136354006221000) (lf 7969930269934786052116) (lf 136354006221000) (lf 136354006221000)) (lf 3211559)) (node (node (lf 6375596055) (lf 16107044916) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 9150666053121420951658) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369535652) (lf 882793494874718240) (lf 15369535652) (lf 15369535652)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 116557561364508) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1026937269984591916) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 1071964470836527172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 117653516009483) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 981884780768084022) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 6493929535256949604372) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 3825393685) (lf 918844280247222300) (lf 3825393685) (lf 3825393685)) (node (lf 117111747322053) (lf 9150666034429723279432) (lf 117111747322053) (lf 117111747322053)) (node (lf 999919527894007962) (lf 6789149499130388987926) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 10625756950164884652048) (lf 786490) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119310502125705) (lf 7674512142180183867400) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 8191183121224739258404) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 4899086345) (lf 14362435670) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 136347495383092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 7453151215494289850380) (lf 114912724066449) (lf 114912724066449)) (lf 811059)) (node (node (lf 14026940553) (lf 981902372551442443) (lf 14026940553) (lf 14026940553)) (node (lf 1432179320012783646) (lf 1035937872303685690) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9076770979996205891734) (lf 6125039689778361270292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 5973155873) (lf 117654187327516) (lf 5973155873) (lf 5973155873)) (node (lf 1630279) (lf 1117009263874277460) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 972859989864153110) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 1351717) (lf 13690994764) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 5903651732698609958920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 7969822193439333613606) (lf 66527500738633) (lf 66527500738633)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 131956025983066) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 7231871349203642138632) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857655943338) (lf 972874283515314224) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017446539126980612) (lf 9060171828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1080983764853276724) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 16712130743)) (node (node (lf 5704425491) (lf 475164) (lf 5704425491) (lf 5704425491)) (node (lf 1597507) (lf 8043735289215570313288) (lf 1597507) (lf 1597507)) (node (lf 66526963769417) (lf 7969822183543728963604) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 1279039888305635340) (lf 16107044908) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486466157489772093574) (lf 1080989262411497568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8634112179769926238370) (lf 7231862355198526914592) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 136347495333932) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (node (lf 16175194319) (lf 891817186803892286) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 8412616117599299239990) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551593620) (lf 7453313345080875483148) (lf 118761551593620) (lf 118761551593620)) (lf 136905708208312)) (node (node (lf 5838921751) (lf 119852807651356) (lf 5838921751) (lf 5838921751)) (node (lf 55530505183301) (lf 1053952271081799752) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909840411) (lf 6051252714582900473878) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 12819112095) (lf 112162400469046) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745221) (lf 5903588682303826657288) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 936836690403262496) (lf 61029942616135) (lf 61029942616135)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1138732) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 119853210615852) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 1071931485487693832) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 1071965570348154950) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731785) (lf 136347495383051) (lf 2214731785) (lf 2214731785)) (node (lf 8120639541) (lf 1053942375477149750) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 7674521155976508391444) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 5972959255) (lf 1035937872303685660) (lf 5972959255) (lf 5972959255)) (node (lf 117111478853765) (lf 1117004865827766348) (lf 117111478853765) (lf 117111478853765)) (node (lf 52232909938767) (lf 7453250300183650320406) (lf 52232909938767) (lf 52232909938767)) (lf 3326257)) (node (node (lf 2885984291) (lf 16643981370) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013001) (lf 5903633718300100444168) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071983720075411622) (lf 891802893152731172) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 786443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369155862660497424) (lf 109957605818420) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 941365585509941392) (lf 666609717644263436) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 119856096346202) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564855) (lf 1080976068271767610) (lf 1564855) (lf 1564855)) (node (lf 53332287348821) (lf 7010483405318030360596) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 1269787) (lf 126450683084828) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 9150566962934502342742) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 7010483408616565243930) (lf 53332287299617) (lf 53332287299617)) (lf 3211583)) (node (node (lf 10773348927598900822020) (lf 119860995244116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206375243971) (lf 6051252706886319079432) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044872) (lf 882796793409601574) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 136353669906516) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 7305631303900850290696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098570) (lf 792726999885283370) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 15704580202) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 112156629106740) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 6051225687487578062860) (lf 5839167571) (lf 5839167571)) (lf 135255098540210)) (node (node (lf 10403094675) (lf 136348502524000) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 126450683084858) (lf 1564857) (lf 1564857)) (node (lf 66526963769431) (lf 720657311219318804) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 120407194820755) (lf 1117021358502264860) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 1117010363385905238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 6789149501329412243482) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16107044960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 765686710423339016) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856897071) (lf 882806689014251576) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112159649513604) (lf 116553870114827) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 136347495694388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522515988) (lf 7969732107153134878732) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 786460) (lf 46732801187861) (lf 46732801187861)) (node (lf 13356277955) (lf 963880277863219272) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043093) (lf 882786897804951572) (lf 136903762043093) (lf 136903762043093)) (lf 3490077)) (node (node (lf 2214846487) (lf 13690830900) (lf 2214846487) (lf 2214846487)) (node (lf 57729259987013) (lf 1080992560946430048) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603336999258325028) (lf 7674638256163890004000) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 1138716) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 918844280247222316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 8781532959386884407304) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 7674755369545411149892) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 981884780365135883) (lf 1433735) (lf 1433735)) (node (lf 135801968320663) (lf 7896161326730020814902) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 891789699013197836) (lf 52232641470535) (lf 52232641470535)) (lf 16510730430)) (node (node (lf 819742003734659206) (lf 136347495333916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115941660810297348) (lf 8855464086054305038408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245066955) (lf 7969714098252183502870) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 5682263782215928414216) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798918) (lf 747687705076613156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063))) (node (node (node (lf 581639) (lf 1138746) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 136347495694380) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 6124985642184786214924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124760752) (lf 1071971067906293840) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 1117002668079775816) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068487) (lf 6051225691885624573972) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 3825475605) (lf 981901273039798300) (lf 3825475605) (lf 3825475605)) (node (lf 125908377182341) (lf 8855401042256591503444) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070935) (lf 7305793441184017317910) (lf 14967070935) (lf 14967070935)) (lf 3506485)) (node (node (lf 12013838499) (lf 13422559304) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211803272) (lf 6789077433839769534472) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500755045) (lf 7453250308979743342630) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 6272631650169745866760) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 7453367404769078444074) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 1026937269984591924) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7010456379322219577356) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 12013723795) (lf 1053968763756265483) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 7822338331533634011208) (lf 12819308705) (lf 12819308705)) (node (lf 8120901719) (lf 7305649324896429572116) (lf 8120901719) (lf 8120901719)) (lf 3277079)) (node (node (lf 119857170497674) (lf 475180) (lf 119857170497674) (lf 119857170497674)) (node (lf 127008023060679) (lf 1026940568519573594) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 7674728324857902694426) (lf 15369789635) (lf 15369789635)) (lf 3342661))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 136354743648356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7969822176946659196936) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666798638) (lf 8781541992974418231352) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647199) (lf 9328918580) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 100062001053750) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 6789167508031340363788) (lf 119311307530389) (lf 119311307530389)) (lf 8120901689)) (node (node (lf 116558232961156) (lf 16107044892) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 981894676372734024) (lf 13624729795) (lf 13624729795)) (node (lf 119311374647496) (lf 7674755343157132083220) (lf 119311374647496) (lf 119311374647496)) (lf 3195173)) (node (node (lf 4228112411) (lf 15301640244) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781412) (lf 828750299346173984) (lf 15369781412) (lf 15369781412)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1117002666804314156) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 936856481612562500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 8412679167994082541622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 5903633724897170210836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 991345)) (node (node (lf 7896026205551422750854) (lf 1116992771199516700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 9150620998433449492552) (lf 117111747289283) (lf 117111747289283)) (node (lf 122060489244826) (lf 7231862349700968775702) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 2214830097) (lf 13422362682) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 6789068426640514777096) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 792723701350400036) (lf 127008828350631) (lf 127008828350631)) (lf 3359067))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 1116992771199516724) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 7010429357724455305228) (lf 132505178595533) (lf 132505178595533)) (lf 974931)) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 981894675969933370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571270) (lf 7231817312605183361044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 5973155861) (lf 1053958868151468060) (lf 5973155861) (lf 5973155861)) (node (lf 8412670170696942895236) (lf 1026937269984690260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 7969885235038023893014) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 15235080355) (lf 131954818023496) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 7674521149379438624776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 7305739406784581795878) (lf 66527500755017) (lf 66527500755017)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 125358956118106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920104460) (lf 7969732104954111623176) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 7969822198936891752496) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42334217805837) (lf 100064618266676) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363446580124630417428) (lf 117654187327540) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 6051252709085342334988) (lf 14698602707) (lf 14698602707)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 360476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450145) (lf 8486421118188385828936) (lf 1450145) (lf 1450145)) (node (lf 66526426865737) (lf 7969759133148945661972) (lf 66526426865737) (lf 66526426865737)) (lf 3490073)) (node (node (lf 15944730714125) (lf 786476) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 9150666044325327929434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007331) (lf 972862188887408666) (lf 15504007331) (lf 15504007331)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 128654538793098) (lf 136355548954736) (lf 128654538793098) (lf 128654538793098)) (node (lf 5302214727) (lf 7674701293364533772296) (lf 5302214727) (lf 5302214727)) (node (lf 16175194347) (lf 1071957873766760504) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187975) (lf 100064618299446) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 118761551708308) (lf 7969786150348663422988) (lf 118761551708308) (lf 118761551708308)) (lf 16712122584)) (node (node (lf 3691175955) (lf 6442811420) (lf 3691175955) (lf 3691175955)) (node (lf 15235375299) (lf 9150566955237920948296) (lf 15235375299) (lf 15235375299)) (node (lf 136354006204616) (lf 936830093333495828) (lf 136354006204616) (lf 136354006204616)) (lf 3227943)) (node (node (lf 6375858207) (lf 16643981364) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 5460866824533992112136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7674737335355692335136) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 117653515763723) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1035944469373550636) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 7969930297422576746566) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731789) (lf 119852807700491) (lf 2214731789) (lf 2214731789)) (node (lf 3825655861) (lf 9150566945342316298294) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 6789077440436839301140) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 5972877333) (lf 954873077803057180) (lf 5972877333) (lf 5972877333)) (node (lf 125907840344261) (lf 8855392030659290234956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 10805821584) (lf 15301640250) (lf 10805821584) (lf 10805821584)) (node (lf 119311039013061) (lf 7969660047360073564168) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805189808295) (lf 828752498369429540) (lf 135805189808295) (lf 135805189808295)) (lf 3539291))) (node (node (node (lf 9740205138888510980100) (lf 14630871130) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 7674512144379207122956) (lf 132505178579089) (lf 132505178579089)) (lf 679987)) (node (node (lf 11879587985) (lf 117654187327499) (lf 11879587985) (lf 11879587985)) (node (lf 1432179319744348190) (lf 1053952271081603130) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9076798002144061472918) (lf 6272613642368306118676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 5973155849) (lf 1117010363385823260) (lf 5973155849) (lf 5973155849)) (node (lf 47833655337027) (lf 9150666041026793046100) (lf 47833655337027) (lf 47833655337027)) (node (lf 6510338129) (lf 6051252716781923729434) (lf 6510338129) (lf 6510338129)) (lf 3506491)) (node (node (lf 29140078338083) (lf 125358016593996) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416455883) (lf 7231817306008113594376) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 8191183122324250886182) (lf 66528037642313) (lf 66528037642313)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 136354072559706) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7305658325498614562824) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207784521898) (lf 8781623053369664536624) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112709673787525) (lf 3892740107) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638441930791) (lf 1117012562409111604) (lf 34638441930791) (lf 34638441930791)) (node (lf 8043744303020015894674) (lf 7231844329804901122060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023655)) (node (node (lf 3557007381) (lf 13422362652) (lf 3557007381) (lf 3557007381)) (node (lf 4765294659) (lf 954873078608461896) (lf 4765294659) (lf 4765294659)) (node (lf 6510288969) (lf 8191183112428646236180) (lf 6510288969) (lf 6510288969)) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 16643981356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466157489704943750) (lf 1117018059967332448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 7969732118148251156512) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 1105931) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 900819985864507436) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 972881980096708670) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302667) (lf 954863185621057590) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 8633977046484216512566) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7674674273965792755724) (lf 1761367) (lf 1761367)) (lf 16577847519)) (node (node (lf 47832446984211) (lf 6442876956) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042054213) (lf 1080973869248675912) (lf 55531042054213) (lf 55531042054213)) (node (lf 1558297154224275530) (lf 6493974572352735019030) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162411)) (node (node (lf 14966595743) (lf 116560447045686) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 6051162634893771505672) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616103) (lf 8781587015776552484896) (lf 61029942616103) (lf 61029942616103)) (lf 3424597))) (node (node (node (lf 1105927) (lf 1105972) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 1117012562409111596) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 5534689831825006821388) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 936859780147445834) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 954873081225707592) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 1080963973644025910) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 7969669061156398088212) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 3825393673) (lf 1080973869248479260) (lf 3825393673) (lf 3825393673)) (node (lf 125907571875973) (lf 9150639015030982262860) (lf 125907571875973) (lf 125907571875973)) (node (lf 105784551419033653416149022) (lf 7305703369191469744150) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)) (node (node (lf 2886000675) (lf 112163608428616) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819716) (lf 6051207670890045292552) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108012517094375590) (lf 936838889426518052) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293535))) (node (node (node (lf 109960357789828) (lf 1138784) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686383) (lf 1026930672914726964) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 8781316788803793485836) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023603)) (node (node (lf 1204243) (lf 1117012562409111563) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 963886874261880890) (lf 1564847) (lf 1564847)) (node (lf 48934106603593) (lf 7231844334202947633172) (lf 48934106603593) (lf 48934106603593)) (lf 3162383)) (node (node (lf 50031738724379) (lf 128649974775836) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 1026938369496318038) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510223393) (lf 7231844337501482516506) (lf 6510223393) (lf 6510223393)) (lf 3244351)) (node (node (lf 11074289796) (lf 14227865684) (lf 11074289796) (lf 11074289796)) (node (lf 129207314784459) (lf 6125039683181291503624) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 891803992664358950) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p30287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15747b782f8873f01bc1cf47838c6e1b2a3bfc7e10f051cde12d80650e6d1cee7b4873a8e6f06bc1738f1505f21cdc415877e8f4b1e143d24fbf88e6108a38dc8370e353ef603681bb056a051a7ddc1bb01a11d063a082309ce70244739470580d2013c03e40b38e0a02ca7dcc04f1d253ede0278ebc9f6b03ec22280d09f6703ec7d8c44701a101e6012801f00f13c1e0a3801d1e0d020e02880829f5f0ebc7d6c65908c93eae0448f329f531e4437346e180c2022c3708f8c9f2301847c847f790421fda7d3c57708d11c06059879f0e013e961928f849e633cc40594fa384aa3c527d0c7930f3f20e43cf4f9f8122098406844058126101237fc06101661bfc41b86e700ee001c78c4f9d8aee1582204c09308113e6e036826301a13e661dd84629f2b06bc0438f949f2f12fc7994f9582063e4e1528f328407167c10147818072027217ac8170f020bd27c8c27d1d623c527c6c42f00c20c947c64f8f80c23e361d783828dd71bac4158f8b8eae09f2381c70301653e263d784648e071c0c7a480768e131c240594f87896614da7c2c60307e93a062bc8e809f073d243d946db80c21b6a7c0c6ff01653dfe3a9827c9efb0b9c17a4f199e32084a7b7cf6f01653dee758827c904320ec41086789ef301640944f779e921d5a7bac42108f93dce2bc84689ee3068c17b4f319e62085a7b7c7051edb205c3c04f25802e02cc79286d68e8f1f843a34f6b80d6072426d81488f1b20ac3c6479b8f0a1e6a7b4c7e10e413bde77b8f529ecf07940ff4f658e0202ca740c0b308d23a0437f4f6383c607fa785c10500d63c2a7b0cf490ded08b6173822c9ebf12342ac85409e1b01b47864f5d811208b23b8c83b0ee13d0e034804d1e0d2a4e3dc87850df91bee3a387e10df525be04680ed1e851b7e36f87b8928b25bc5498121128925be08f812512dd3d6e131821e9eb302e40628f369e1b098c7864831906620c2383c70701651ef641d87bc9eaf0a2414a4f5585120bb27a9c28905253d460758f2c9e9f1124068473381d21cca788c0b9017e3c4278dc06b038e3c6a7a3c2891e8d1d060598f250e811cfe41b873e9e9b077c2e282189e9720ac39b4f4990561baa799c06301663ccc0a04f4785263bc4176476f907a1dba3aac7410eaa09ea37ac8390de93d16789827a9e3f19e478f87ea9e8701540504f4190721d02798cf310e6d3cee0328f3a9e5f06940ca80b301361bfc41b86f28e67023402580a08dc31e6c36fc0b30dc21c2236ac7330e761b5436f86e70f323cba3cac70301651b6e05986ff0e061b5436d86e70f2a3cbe79780769e7f20ac3ca4f3d8e761f843cc4f3b83be084a79cc32509960e223aac8390ea93cde02680789e6b024c22180d08e1b20ac3864f338e1a3cc641587028eb71b7c3ad4f2f80120e0a796c08d1e211c7e40b871e9e433c843994f2b8e661b543a982789e5320dc399471d90721c723c8c8370f213c9e059871d1e4b20e4380418d811e0632791c105028d1c3e38788170e713c8641b86e69e3f20f440f42098122082274fc0931d3d3c7636f873a900f20ec4034f1b8566051a78cc73b01661b7c383420984d608da100c201003e082278bc3db00fd064604781909e2b077c1084191821a0642789c0b30ea620dc37f4f1180a60282787c06d04de3c360f1821e9e17071c0a3407f80d201fa784c021006607fa73cc0511cf13c1e07880789e0b023c0c84f038c721b1a780c35509693bc6778876e9dff149c35d4efd83da07bc3434efb8a561ada77cc17f03353bde417876190761d82266c69106fe133277ac69d05be1aea779c1e900691dae41e876a9de320f43af4eef8912129a776c13d0551208e41186789dd711dc33347258e4a1efe41987be9dd31a5c3634ee78d2e1ae238bc17b0dc71b8c38b47cf8d2e1ada372c6e50f9e14fa772c30d0cd13b8e2a082ed1dc31f543f487769dbf1eec76ec83d0f9d3b6e0bf82ee9db3150433c87d11066208a3e3c7bb107a1f1a76bced10d0d3b56392876390661d8a769c28104fe0342768c02f00621672767c1f304da08d2766c6950a1204f42674ecb84d608ca764c26904693b1e1b0842289070ffc211447b88f602f42414ec5890e1292761c01d00620daa760c1e504653afe27484e1022d3af603480f300f13aee084812889ef0cbc27b4eb98126112c19784089d6f04140944eb59d6a314c1d68c4a9d6b3aac62b83b118913ace13d8eb18e6620dc3a94eaf88a2072427485728ef720dc3bd4ead817a03340eb4eab87860eac6264ea980de0e64352839680f701a4078807a9d4f1e5c752c8170e1d3a8e06180c9006907a60f381e90d0d3a86037844b072d3a7e22684089d3b11540684e9b8216127a74cc67b0d0213ca74bc1bf0ae51af634c86bc9d2b03c40dd81d69d2703c4748c06900f13a3e078806907b601ea3ecc8370fb13a36082812a9d171a5c35d4e89888e1202743c06901e601f2742c4631d071e44740c8370f5d13de049844b080113c627b867d09e139fe0df81d69cef024c1948e769cfb111403783cb064e0e6273dc069088a0f4c1cc4e7980d203d41ec807a9cef106c22184009ceb11141e983969ce709b411b4e7183d608ca3f6c83b0fd9062e08a818a96cf2d9c5b9850117092d9e283851316cd39be2498495006939b62ac848d0a7d39ae22d845f16b9) (ReplayFast.packedGroup 6 0x426624884b4a12f149c8475095865e0e621b9c5a30fde20221b4c36900420dca849c32906d542463b48292a11f124425b508d892212ea845c3610975422635484f8a10f1aa41665085891e12e2841c6810b5e16b402e832b06d5420624784b6a0ff0d842d9507d9de23d5a83dc58d0c3141e61ad85aca0ef164401a5075810e022c83584890fa21efc25350738f161ec2838c5910b1e00d2836c4910a99240e31f80d08c17182c4814915824e067a46dc76f0e4522ce2c685ae901f1eac3e9460b810e0224305880f0ef2236c459891185120bba305c6d1122a1b4c488906d0c161b1c35c830d0cc941be0f28234a0db1a5c36889148c17022c04486230c6e182a487c5870c19182e305890ea0d712242a250698d421b32833c0650f323cfc78e8795001e084a832c08b08761fa2831c08d01d60342830c01d03fd417e19383cd072d1fde3fb85c8a0bb015c051505b80b2081282cc6f50f25415e19283b520ab0e0c7d4cfa900ed414e22881b909c215242b95051837e03e47d84d6180c6132c4148ea70281357e6b083b51abd413e01e80df078201da826c5930c313f060868fc0a09707040868188831715240c550498ca616f431650478d421b1a822c1c1028d410e08381b903113fd619384e91fe9410606d80430826027281fc3c30d6217f281ec189031a04542a64755847607743aa42d184aa077c17382a505a140ee1ee8080a073130c0a0503389be0f440a590331fdd3f0e33084808b37166c7e150378b9617443435035854a0bca819c2af057240c619983310d0d40be3cd83808e83022412b82e70e8140b67908212a0573e641b55029888a0e62813c8110fa214fa168c2d10461409631e86c49e7b3cf410a502388a20e7a810c4330fd1407e0148146a03b0c9c26f8feea03700bc09450198392051a80bc6470d89405600e8e90a02716342d6461d8c6e18727ddc06b1f75404613281cb1f653a760e58e9ca01f164c30f500d8a4a123c780500b8afa118a804c31f0701401e25f8148a00b04140a7500380ba0daa7e3c1c700d63f1a800c14900620e5a7ffc213002a0e0a7fec29d042d0b1616282bd0d0d3fee12785bf0caa18b274ec2731d393fe622884e907393fde2c6861e9e7b3cf41c34ff588a20e5a7f9c28905d53fc6209809a9fdf11141cb4fed8dd601da7f5c7e90e121b9c3cd807700120e02759c24f0b7e19547598212868f084c39a873d0f161e6c4018347070a14042fd4fe9899605027c4c7e91f113f9e3f0862e9fcb136c0a64fe3864e0e7a7f0c4bf0b6e0e7a7efc1e9040d3f767a480769fb71b743af42d185a21d0a7ecc65904f93f5e2e08fd5863e0e0a7e9c445073d3f4635086c49f9f09cc7e6c45301a13f2e239866a8eab09343aa822e9f6b0f4c3824faf8f5e118a7d2c0ef0842028a13cc6ef0eb609e27ccc32d06561a1a7cac1b10fd13e460268e909f1f03e423e4f85809e3a42168cf4b1f450b26164867f05a13e0610b8f739e7a0e0a78cc0651e313cc60328f309e5f035c7974f4d81ce3eba370c4370dc13ce61278f908dab019c36a422d811208b279bc0e11f313aae2198f72907b094413e483b81163e1241cc08b1f4920de22085649067096c7ca482b80ce3d32414c4391e71209e0378fb4904710c47c74781810a1e0240ec05903fd206e1e28eaa80ef018403b421180ca084204ec085013908be044822e8303021c0c04185810e06121c2c06707090e0e03383828133021404c43f181160fc21c0c06707010e260338388870f019c1c34183810e060a10ac06504290866032821884270194109421780ca085a0a0c06302810fbe04583ee87e7022c1f9409b810a026a40cc45d082908c6044823087eb022c1fa481780d63cda408c83310451f2e41987ca8fdf20cc3f7474b90761d2a36cc82b0db11ffe41587fe8e6320ac39847e9906e3e023cec83710211e1e41b879c8ef31e1c3bc47698f0e1da23a8c7870ea11ca63c387288e331e1c38c47e78fd21f9a3eac7e90fa91f0e3f487c28f5b1fa43d647278fd21c9a405c81d10151fe640e87f88f5720743d547f1903a1fc236ec83d0db9201641e88048f0b1e1440d48038f0a200a3f1c7850fc51ee63c287b88f1f1e143c747e18fc22062400c7e110011f7640b87dc8e5b205c39646d790721b5a3c5c8390f151cbe41c872e8cf320a433c4825904e19e240fc8250cf11b7640f8678802f1b7400b46d98db2005a36bc6d7002d0bce17381af04ae0bca7d1c0651f453d6e0368f5a9dff1a6c77f4ecf81223b3a764c0911d913b2e0488eca9d77016475d4ec181223b0273ac06f1ce93a2607c8e888803024c20040a7811a029a10fc06d043d100e0498402880f024c203422780da089a111c06d044508860368220844b01b41124233812208ca11ac091046908de04882369ce302447384239812208e21ccc06f0731051e0358146829b01ac0a6414f80d6053a040c0690101028e04680a28143023405040a5811a02920a5c06b02950526035814880fb01a403e418b811e062a0c4c08f0311063e047818e873701bc1cd439d80de0e721cbc06f072d3f2634c86b69d430cbc7504e87809e3a1a747c0511d1d3f1e1398f4e9f8b06ec791c06b1e453f0e2cc80348e9f20743a74fc180d606ec0a34f6f8a523da634d86b69e2b094407182789e0f01ac0dd8f068abb)) (q (ReplayFast.packedGroup 6 0x218c349885f107e13ec037806b00be008c00c85c9041e08343f38d5f1ae209f41bf83790eae21cc36c8527023604bc67147e785be218c011801902b2054c8aa82a50a4e04bc683830f1a491726036806b1ab217240ac87e70ff5210e7738f6f108621ca3f3c7e70b0145660928f570ece1f0c70651579b0a3d5a8aac873027a218a666cccd10c60b5c42f515380de01b48a8c58b0bbd3336036806b05fa0b22421c2df10c6217c09e80c5016e01ac0118019062a062442180a10252047c66647c7890e453c3e38ecca29b19848a6514f824a42928a6cee90d2e0c3435c41fd83b61e4c3cc872f1e3a20040fe821505b217ea8a5ce912293007c10f51478c2a185c2ec5145849e3c6236ac6d50425450e0e084df0291450618f83a5070144fe0ed913d84ba084a891c4631fbb3f743d9404b8096448a78bc0511e2d44ee2298398a2730ca420051378d461b1a89acefd043d44ce29e818485f306dc12f82f8a26306b40818140a25f018c0da8706a25b0cdc343512b8a9613da894c2550431449e08884e5029d44960d98140a24703a403e512186ce01642d9496b889e184419b84029283202c3e9480d900a1d7a3eac68b0d1a1a3c344866f0cda1b443678941101a1f5456f8b85221a155c2b38b930a8226040bf8b0892832e8c56f82fd0d8e188c3208ba70c1229941158b0890a3214408f812512d521464a08121151d21268908849024a2142890c121023e229288fc06b029200a4068511d80da088401580d09db30a2c0bf8ed8a23718e488cc69f0d89445e24791158d521a1a7e9c3e31fa60f9a889c04d00fd44462958f00852f0cfc25587c10f8a1fc43b485a70cea0a5a887c5870b45440e33786712205443635182fd0d91442e24b854d212a13e2884c1bd2179425e2c585aca12710543d687f2a12316bc2d6805d212540b635484ee86e7161c1b986069ed30d341af80349e07015c0534eed983637b41d48dee9b33161c2d28d83a1221fd267bd02d00ed33b61788ceb8d3e3c0a672c2f10d8d336643a8890993721d464d889099a714a46764ca58d321ae264dc12b1dcd323e31186ca991b2094449c7c3094915463e1882482571544448812b1125322e2d288f98fe21d9246cc287023e0a52464c287052904ae2a8889102562362461c6310fc21c1a44dc1f9190d21de679819518c921d6368887e825744240468091011e0c4c43a812b19160234047823f04763232095c307108e05fc0958877113521d61838313108e006c01581ff1b0605fc43a812b10ef0b9c647412b8256213443b48bb8b0e1692454c22b11370244675889b032a065c67b489b99d602340488c690326326a43ac08d012232940ca8d9890e3161c115860890cb0fb429f484f8a2a3bba2a8c551109e211a42ac5271ed1213e08f88608aa31544423484d8126023c880455190ce21942a88029003604a405a8e91203e02fc0468091011e215409e81d7109a33940bf8875212e21da426c1d102ba056447c852717ad1546014801b025202d474882d5203e0234048808f109a154445d884f1136230c14482950ece1f0c42a91091dda024c04784850912154c464485599a633341878cd8909b2134090811f11512136426812510a915464388551108d442605a80bf03ad15462a888669ddb129c0ae816117911546014801b025202d4748901f017e0234047855103ae333443b817f178e05646724ccd999a317c0ca8cce99a7334c1738ccc9bcf1a5477645518126023c87e85510aa6155c242828b05aa379c43082950ece1f0c28a84a69bcf379c47c4e0d890e140c2534de78d2a04f42818121099e1f1c253412b8052006c0954d5d84560fb47068d5d054a379a883c58704560fb43065105891214540929103894e362614a8d858ed21f12645cc8b048236226c1c08d0122023c6438d83047a3612880c4910aa543fe00d802b03fd407e05f901ea1f3155c364505784560bbc3048d7d90161dd26bdc7f10b4533ae0468091011e322c6bd819919d533f621b9056993b024c048861c91271b444494c8f811a023c64790f919fa065c64e4c8f991e35f247ec6d111f943f6049808f21f7125c2a94ced8d361aea46cc6d111b1323e6768199191d43e60c9819518dd43de13481eb0441280613190f093e728044f9833d13c143d60f881f30d0d43ce044824d0e0d43c60f182209f4310dc19283891f420fd2877c43b064a17141c450ed8b8a0e1a875d0a1081143a604584390fd1439e12d81b70f2943962ba8562a1c7070c0c450e181ee06f406850df81ee06fc06850dd88a60e7286dc2611d8143662fa85f11699435e2f585ef0bce2d1a868c06b21a14356207840d18e1434e63c816118bd434603784f0a19f114c36250cd81f203ac63b50cb88620ebc7d48386a193135c19986c50b960e62863c6030ea9431629e83eea187016409750c18baa089a37cc71f0df2026a7c1cf8308c942fe301862ea17b024413580d0a177186c75c50b98202040c63050b782263c1236bc6d70dd142d602e8034a16709340ee823b045d42c621f85bd070542be06780bd0442007c03e50ad838204340a750ab89ae42a6228839ca12b112c84a4ce199be338426b8cdaa14f16142d250a5890e13f425350a38d3a1ae2850c4970a9d04ce0838188825b04cc00e812ca13f0d5425e509d8d0216b284dc4911e01) (ReplayFast.packedGroup 6 0x16040a88c06841f01bc034857f041e10845ea8c1d21162f4260ec3a1019202dc240806d00d601a421e8d19183a2fa46228581036a132c6028d27185219848a68c469a4f170412780e320ce0e24008801522893466034802300320e9c0948bd89a2714dc29a8c5d891e12ea5eac20f084201bc0348c5d17aa30ea62ecbcb188a0e8c62b4bd598920ee46264bd380de01b435285de97970eb462e46df874e2fca210c6df07821084037908b1a592f1e120809c9053455472046df80de083c210806b1ace05646ff4421876a0ea4107908b1a4d083e8ad83a1019202dc013801922d2083c1b584b308420ebc1da847d1a6d108603483a1004e00641b584b3019202dc6af847d17a9083e8ad8d8100d245a42bf806b041e132c5e283b519c5083e36f857f22d220a41da8829081610f40358d3719c6106c21081b51a6631f41928bc7041e0e225e3c0d5011601b468980c700be00943c98f3f0f3e1e541f882550c0208d468c482980d2102c21e806d00d6017c5ea8bc51796106c5e9832517b2170441487930f3e0fbc29c853d17ea2f1a36fd16900d20ebc1d68bd888cf1b7c2335169a2b601a40378d8117a201ac66d858102b234028b3c7c50ed20a6a8b2c3b1077a30ea8adc06f00d2422c8b28bd122b62f5a8b2d08b22ca0ed41d98d38a2cb01bc0358cdb02c234aa483c9071c860f247224907877e241a8b1c3a9076a0ecc728516183be3c628afc3b3076a0ebc7304f3b84aa3cea694cc4d074a3112625cd291895457632086c69b0312cc6c05155878e3912694cc41074e3162483c3c11cb515fe845857e920324041e283c71cb5240672b83c91cb115fe8aa806f0afe34a4037806917a20f1c696457fa2aa15fc03783a1019202dc6968073120e12042f78075120145562bf83a1019202dc8aa83af076a34dc2408075041e24028aac07300d245548adc3b117b145560348bd722aa357c5ea4bbd8d661b74416457f80d215fc5de80730a3e422c5ea8bd722ab0e8406480b708fa120429b85351fb601a40368bcb00de2f445ec80750b82242c489514d8c4601bc03685bd0bc2221262ec3a7187d311e62e83a7188d422e0118019025141662c585ae921717bc2fa890a9f0f1a0433d84f49b03008c00c812e9adf1e7c39a4cdd80ea12025decbbd074201bc66e8d8107920f046b78f870b0236e27c3c07300de3e1c6ffc5811b6135be1e083a100e601bc0358d6f1f0e05646b34d6f879201bc03581591add3606037806b1ae216040ac8dba99bb2ef41d0807300d60ea41da83b319ba36042c081591b6936061d983b5177a0e840398f871b0216046e04d81876601cc1d08bbd076a01ac1d4815919bb35d47c38d6a977b15fc1d080c9016e33741da8d37090201d40398bbd041f083c2c08d0699bb15fc1d08073019202dc0378d291a5a120466e8075177933762f7888e8bc3178433d85dc9943069c62f4c93992636040cb8ca0992706640c98c928aff15fc1dd83c51bfe0e84039806f00d641642c08cdd1f0e359c0ac8db0a0b315fc1e38dff00de01ac82c81531ae141666ff857f078e01bc696505580de01ac6a181531a013f6e247908a9eef0ffc30c457f80de37fc03480c5016e15fc0eb8c069bff01cc03483ad07560ebc62c83a3188a0e846928f8717b216040a88ce080eb1a7c03a4d83874214da6b6c32507dd2fd606280231e092ef6368891297772eec5e48bb7032a2f1a5ddcbbb177a065c5fa4bbb8332064c5dd45a983f216a26afc06f00d22f641d68bd09ab3005400390549a4b01bc035806917e60eb45f54ce180de01a460683ad180d21be189866a90c70a8c43148698b0a168a3f2c06b00d21f9242fc6e70f220e021bcd059013501ce3e7820d00e614a429583788fcf05946a4437990f6218c439837910dd083634e82df0d7101ce3e7807300d601a4011801910d23b9c3f383af075a2fcc42f91550a4e04bc106886e8fcf1f9c034806f00d62fac011801910be4554293812f10de04945e847e780de01b403583c71bfe1f9c6b84cdd80de01ac1d78d6f02b236e2440c69b110133467ed8292999f360c85348879eee09ea440c06f00d6123c27a40738d2e01cc35b483f97ba058c60147e58f8e1f9441f8bcf1087056c5e2483f80d601a40b387fb82a22f9a3f2c06b0f8e01a45ee8bc902aa300a3e3c7c702e205640b28cd68f8f1f1c67d815f199d1f1e0a9816b1a811b6610c870f028117265f7815117a9160606280b703ad0de63e3885e841f01bc036806b02b205946688cdb0b82338a08dc15902ca337203ac06f00da18e42f040739dce1a5c037806b10860b7c434807300ea046c29391551ada0ed46b9411b90be01bc011801910de04bc0928d29076a34da03ac86900de01b40358069004e00646248c5717de30841d391550b8230fc293888522a60dba039cee71086217c43482df019202dc0348023003212048a686650c722214039811b0a4e21bc0978075041b04945ec411b80de01ac034887322aa0dfc5f5407590be01bc036806900460064437812f024a2f442e08bca80e7032405b884309023b9c23e84fb229a199431c88850c6e221c2c486230ca221a443d82df00e60ed41e085e9110201d40ac815322aa160429387e510de1ef4255407590be13ec037806b004600646b383610a5e21bc097812519c101ce039807505be))) (q (q (ReplayFast.packedGroup 6 0x2dd42858b1ea45f140428b8b26a45b358c61781531a3913fe5a084ff170d48ae2838a7aa4531014913c44d089e474a912c6d10da62ab2911c6cf15494886290850f152d487e4da85f71349296e2848a5aa43b115474b521b8a122df290cc50f0a462c9a90bc0bd0ae546ae8d58428a42b1a343478acca4270d84908c3290805483e33e84ad0d6d483610d920b8bbe176c904c453072d481e0f481fe8f931d843e452058f961f42901c1d10335480622191ffa336100a8fec1f9132d47ee1318664a3f300c40108128a3ef0b644e3499583f22652720c3c3077a0ec472051f58ec61fbc14c85a70672046425d4be38d4e2f8a8f9c49123e3017402c84baa3df12345284893a21e224c3f951ed890e2df28f5c7e10f3147a610f85e2a3cf049425351e5899631ea8b1c0f322c536266c484aaa3c720043cc51e189f61f3a83bc2870d261b721b2c5b50b5e0d9483b51df8032237a8eec2870525476e28b851312b1476635382ce9c1b362470651d78d5a16928eac4730cc5474e34b86c4a3a3188c33151cf85aa3b9a8e6c2d50d71472e02a80a6a3930a1c16c8292a25b0cd489651c78a262dfa8e2c0970831470e1438298a303460411a51c180aa028a20bc457082d0a9e178876b054d46fe201918d888646328dec443080546260939188a3771a8c36451b986823b128dbc6a50bb146d6197844b080546ce1ef805107c9236e46d915ea3631a8434351af8d32178a558cf57052a0a1c55851ad8bde28aa8d5c409088610aa8d4c355025212ea8d3d1a70da61b3c5ba51a796e61b445bb51a581ea01f28d1c031004204ba8d0c47501a1467e19b8408a33b1a7c2f1519b866e0ca42d651998a26145c59f51978d0219ec277519586ae425a0c8c1c10321464e41787610f7a0a5433b84a6a32303e4240518f89361a1a480c6972049206e480881a9dbf12248358edf094946362278666a30309848c0491192223bc67788f52a3170d5c2d951898ed223228c3c47306ae0f828c2c8111011460e3bc82eea2cf459c255518184da19928bfc3d10bc145f634b86c8a2f7041c09851798a22144c27e8b2ca2ef14442898a84a247038489150c989ba43223a0c1af0e812fd60708bf497a7113c5e9517581e202028b9c0e71fb1439e03290e6a1cb10cc87250cb81c2432a6b0c1b51ac1412621f90489e9b10d47a646e181c21b8279cc0df1e713a3622b8e8c978f01045e3516384c6452a666c2d519992f2e1da8bca920f458c4835133836244ca81cc1b5207143b621f90eca1b3179c86c4ff181b63fc2870c26521c108b612b822c9d570394755517181c620f241cc437107120de0db8836905709644154bdb885e2f6a60ec03f183945be0dd8148a28704348a150c184e24302822c10d20891e0606a8780a2db09ac76048818a4e22020c5c1c503153b3e3098ece9ce309a4738516b880a100c2488329097517762e285dd0c1545a62e286d4a2bf021c0448910a2b7114426b905ea2ab07e4123515383c6087a706c1251c19453629284b4a27b188c894c2fd226d435e1318224a117078c1114d598fd200441c042159ab2085282ac6830bbd3dd606f86d49ec7013c7b14f5d863e0e12797c0ef01493c5611d8f149d93113c13686150c9d1b566ac86d49d6b077c8944bc58ace42820b7c16f178933862f98ce0975f17cc2f685f7175d3a361d788289bff27c42f589ea9203240475a481b9202315c40d8c589a4b29fc590812712b524068af89009a3327a4670c5f7145d33761a0833f13bd30a62f285f30be22d3a5ffcb4921ae2d0a5fac3c50afa11a25f6c04d1d192fa6248854e97c71a1c7cc8be18b2e00d25edc321081a0fba5e9c61521d52ee60f58ec8922701241dc85a10689242e0868f1a91df16641fe86189163245c49481f912311f9e2f085d9058e1a940a747e583c6089a36fc2630441160602b80a08a672f5c0af8cde8a070edc209804301b610c418f850322821e4c79f878b0f660d0c28a84628a070edc209804301b6140c284834320e6118a210c5030a12143c5ba420f810201fc05e80c980420e5a063c5c52279006600c842100d601a406383a90dbd031e2c0806b00d20064210820f0742032406380b700da017c01287e517c22f742998be90fce2fbc23e8c290816106c5dc8bed007e10dc1928c1d0de61e1c1f783f10a7218045fa8bdb1e5e095411a8be28fcf006469247e5876a01ac2c087e68e631bdc39881fa8a67031c0358069004a02241198be28033083c0a98019041e10840a880690b023d741d38c04804f1224252401999c20e8468c87e50842083c06480b700da01a46ff81531eba00647ba80270b022ffc60485c11226242c1b0847c804f0e840a980c9016e01a42c08cdd18110066013801906de22c42c5915317a61ad429948b180da01a47ae88b10b8216045ff48b191de04944584f758a4e01cc26588729ebb01a42c08c0c9bff05441074ce1841e05446704d8183b64512670c421075e16046704d678a7215ca6afc54b1e0934b67ae874721e5349e1d48e4e9a33083c0a9820f02ae083c03481510b02302a3f2c20f023216043f24c478c0208d2614c0c9016e3dd2210c581084120a641483bb07823962210c421041e30a408c9054985310840b2820e983b066406b809a884310841074bd58b5a15fe34084ba884301bc034806b17d6) (ReplayFast.packedGroup 6 0x212611b823303e61862420c1b51fd115ee18f83a509460d0a2adc3dd01ea4ad2191c16502b233520f0c58d0c35048e31b8664823b18dc30d4017999a005c439405f82b2354200bc0170f9e223a00bc57b0d2a4c2c43d805f09f6223c03985570ab6156436482f1027a212442088a10a562294243889d117e0a2c3b688210ee21ef48528ec50246048408e832305da0bac0c081e1002d212609e930b00e6155c36482f110f6156434a8019050e0aa43b687610ee21ef48a7884911be2384248854f02fa3d5446848498a56212446448cf9eae361485248bf8d920bc444e828b055122de17890f8912f037c03b457b8af6155c039888fa612223a2bdc019262615ec8868897117a22dc467852b22b222fa467c87b0da2233a2bdc87b0a124c2c987887b0af61b24187806f00d6351c2658db8a62701cc984910d119d4c463c68344a61f01bc0358e2b0996358a985c87b0da24c2a986c61508054c2e34b888ea6131b4443d5307892e159c27c530582a60544606530385121b7236bc6d700ed434629490d0a60318dc83d52ff80de01b403592fd8d4e2b2c34182d2a4a3494403952fb84da4be687a8234a5ef175492b517384a645ca5e3c0d9178d3dc612f8f70907b0944383875b10793dce2e28f73018d4bd60278ef2a5e71a7c32686c6a5e34a2467552ef824e3d5a976c05b06d54bae07c8f4ea5d33be476a8f56920718f448143f787ee1532392c4890242129c3928ef8a5cf099c86f52e586020bfc06852e388921b12970c16b2459178e30d8e710bc54b7e04680930851312e4838c4aa5bb051427a92b909e54b6e21c853d1ad94b667d2918ea5af19f433f8116a5ab163c1a985aca5774aec2da4be582ca05445f252d38ba61a1a565c6a70bbd2ae655c8acaa57b06e478252478b2216ba601c6a9248d0ae615c8686934f26ac1f689a694b7296c53347fb8f8e300c3fd8bce901b20343044e058ed220d43594dcd86c210aa6e4c353092612ea65bc093257932ce6538e05196e08fc6e64ca7994e08ec1208cb2994f329c11e8dc8a22b3e9488a50918806163c8485115892e4452816c53720594b4613082670c354b3e1308232a59b08ac17552cb80a201fa92ac0b924a94b260e081488c3f16342d792bf0c3d4b1e50185130a2e279a7f8c0431fe1496e0f282388a671a0c0f3925a82d714cc0b5815517e14b1605d80cf08fa199a961c1c31e094b061158910a0c300bc83052bf80ba16b295ec3290069341695e8d0517ae056466f52bda57a2fc40b28d46a57b05440a98c0aa5770dac2c785ae955709ac11a4a3d955628f219ac335080145e616782cb038e052255cd1790a3a2ae229dc771104214ec17652b988a20e626bacdc118b205646ba5295a47a154a8f6d29523da2db255ccab91576144c56152198d4e3e943434e178a424862704c1110d0d374e70b8dd304763822555ca7504562aaa615c3ad078e30aa95bc4d109b207a28c7c6a9231d187e2c6861f1ece16ba7d2c28d256d015e02b8fa4a56f0a3c01a52b5888e11f26cbcd970cd5495e13882209c7f146c2908b1e9b2f11f4224866496eb385471f82e71b2d146628c925716e94ace354849b051e1a1a958c9b10bde2692957d02d0d5248be34282ca959748bc565412f80b604ba956c10902161a1a955c28f05952abe1448287155d1d060ef8740a55309841414a518a36143c52852a78d4a176a121c1f924e21d3412144ef89ea406427752a583f2267a951c32707354a862c38606976717a45d9529f8bea17c44f7529986824a6214bc125052d4a7653481f915594a6e3cf87b0a5330cfc58d529786820cfc58851ef891247ba94ac489091a2da28fbc50f16fd29b68fb82db14d94a4e32f8f4497c316545f04fbf86aa3efa948c34f097548ee2ab923aa4e31fbc3b1829b0526046433a927109754a3e2929080a51b0e3c1ef528b9526118a944c639223619948088662a50f1e1c37952858ade1b12696c24d1a594a0e073865904a63d12940c5e71445334614382d919a14916922875ea4ff1a541438824a4fb0d0419f8b189c1b0a1c16b8e0ca4f71f3c3f984fb0f86009a407c341067e2c4a20ac80f08291b9637287ea8f9314bc3e744cf852a1f2426745518aa212a293cc0b30fba157a93bd17d24d615ca93ac2870d2a2042939c527210149c619c85a6a4df161c304526d83f2366238ac7610e2949ae774845522f949a6227912d0811468623691a0928325043034fcd80de3f32933c033093d441614382d7220949960fc91dca4c719ac7db83e0a4c340c41cf525f8682224a92ec2712269496e2d6925980ba07fa92bc51f16494956066847ca4a7188c928c55723a5493e067826d249b411c2b986caa49704440a55249819a11fa24cc499236148169028e6c880b1134202524789321a1a922cedd0a81490e2ab82f122f93b3624685591d9949062ab86070c46474a2fdc8010bf548fe7b485ac9c1b0494706523d889a100a91dc6230d89213e092884ea47318f42388662a4671a9491952378b1616c291ac38f236d48ce1c785de802f1c7c00b5231803e00cc1b54a03940617bc4f045198a2a14645a0522f95c214445615177a2ee2a145538511152945de91791770a3a29e2917ca7d0a2e2a328bccac90a2e2aea450c019114113fe27f91790a4210845b444ffa46248bc27f523196c6)) (q (ReplayFast.packedGroup 6 0x44490c4afd88a206fc037812b0c9a03440788bb726ce3a84322c4e921a50d660d98c5f09d24b22168c3270baa0d6491e912b0c02185418582d086b301bc63e812b25ce31ac205841b18ee197c185809300de456c19481bf089a2bf4630854b225610241ac864521a603440788bb695fb31bc8ad8329037e3fd41ac923d0c6a185463482e715f93fd68698bb700a203c41e7807c86b33fd42e5806f0652024c1ac8355071e449c90c81110a8e127a893c14f224e043c81b53b598fa45ce9da9172a76f2ee463453b58b7a094c32c843127671d4c3ce8630a7631e6437790b1001201da9d7c1c7029a136c63c83b118f94eb61878c6ea757097c21a8397073212fc27484df0b6e31ec63c81b71c7f18c487287dd102936b609586530caa31dc6358265104d35362e2831f087e0e226a3d07d1ea935060688903204a111c33345198a32302e2918e3e96df146c2908b6e89bb13742698686907f20fc6058dad02be351a41fc83f02c205dc6a04c85803e320605c8e90947328e411f823b190928e6640823d1a9924d62768686926728e449a8125126528e608f8121147134be9d58d2f082231da9d5c413081a31d29d4c2e704613f760708fdd1dc54dc6218857d075611a2984c021073149463688a20a29b10347718603217f1ec43cf83f09dc710349844bdd84ba1bfa4b6c259217d250e4b6812512851fee29982008f8f044c0c4416782fe3b8a0aac7c70ff6059c5e4815517b9395e1d783a3188935de07980829a170ee472b4cf381e60202668cc9d0c6e49449b848a9851216240bf905691071a3c668485d890e14042534847908e217445488829113024c0468426910722249cf888290eb00a400d8128825721d40954cf186b645324a0c3ed128214fa673c23f047a342a64cc67f0d061762401c0390bfe4cfc40186f0992f1624246907690530ed4414412b8256224243bc87719cd324e64b8d77032e33ca608c19719312f0e87f90589783324c6784bbf978230445df823b1785304611e823f1821415633f9054a74f31942d08c70984b12cc1b74c0f9e7e0e0a095c12b1dcd2f065e08c0f048230929b2c69f0b264d92095c20d02554e9624b8554a74711cc1ab842b0b6a25bc7e54291806600c41485275891a0fb493a88090c0d15fe1b0857f20fd1276018849d179b154c5e6854ca743403459f539f8122024c7fb539d8ace3f429cdc6d10d9e2b7a9ccc6d3154d4e5e2298fbaa72b1b4453553938d9e26d29c8c54b1d2d47f68fe8a20a71f19d4149538d8b0a3c7e78f85a2a717093c1095389963e049c4ac538796461b3c59253858f221e229c1c4e926450de606d889d081e0de29c0c12712c14dfe2b79024a6fb1b4c5a0537b8a422dc24b8c971024a251a9bcc147005e089a2bdc4790cd5011e023857a9e27039c78953778d4e0b4a9bac28926e708ac17753718c6e4dbe331934b0cc94db698a90d70cc94dae2c986410c354da60e58572a6cf135c7504ce58c46339215dcefd05754d9632085d8857709bc15d821ea6c70bf467553618c8244a29afc0f103ad4d761b084b4a5b34b6401a52e788aa4b9a9adc64123a515c635085710d914d6622a844d20994d5e34f86410bb54d5624b8334a6a70184031806717d54d4606f865f264d4d3e2bc81d4a69b018406f824d0165368626a91349aa736846a9815918314d2e8e990111dd11b9624485870682168c1f686e4a693016c25a4865891a2192795c24101b23caa9a3c1070216153a8a6c48f22994d1631a904c991306640c98c88a687096c10b522f8cfa48ba7c0c5c104b63e028b4c43f22d14d0627d86b11d1627e299fc0d500ed4cf632784550d913dce13682349aff11141ce4c9fa5ca1b2217dc84305f644da648cc91032e064c64f4c91992206646bf4cf199e231ca674cce918cd33d6010807c99e334040ca8cf099d333a40ca8cf49ac731c46338c73087e076c18f83a51ee530be5f88a2f146e17945194c17945e4a944db4bf197e228b42f58a2a97e3179c2f88a3097bf013c9034731808209043988bc682b72f7c5f8815d02b630ba5f8cbdf17ce05d45f84bdf82e605c40ac8d6280bf2f7c0b9805e97bf305c0ae8bdea677418409442b7844a088415b8efca5a316349685339a55a04a2968d2d11f654cde87a8232a66b070c81e5333889a44e2671c15919c54cc629c8f04a65f43d4765532d864a10dc1c1532b8222053a5f2c44324210bb614582ec979b07140c44843839205320b3c16710850c8e1918be51799210e0e687c710861fea8a7c05d006a0d4c8a74f1384a63c4c8b942d198de317c6308c6705a231a2994c15102b631b2993c24d04f91e3e3c786fca07703d481d532583d609a410f52c9821a4b22991c44b065e0e7a990c5bf227e1cf440185f883fb17040fe8382a63f419c1c1931d8022005478c500b8756402a98dc32924794c662208632a62f04140a5531584e20892989c1c702994c3e09388c8910f037c44380768fcb09c43f25309885e11928a7c05d040d43e629587ce9fd3086c0ff4fb18d02153c2a9833724793eb622684009eeb017465b4ee19dc215026dcc5c50b7e38b26a8c24f1ee933560738fac8e0701843814ccd84da185411b49139dfa088a46fc40d1225234621884c5228122fe07a806903963ec2452c09104d2034244ec437064a0e02439c3cb1fe9) (ReplayFast.packedGroup 6 0x3f3e09585c10b7e31cc7e78c7ea83f3ee4632541d8b6e09a4634826318d609c463f8063049643cc3f086312757195463e48c384d231a4044826318d609c463f80630496039c21a865911850e4e63f8659086a039c2db824b019e12fc1c7839318be018c0d986d918ce09a463490f30fc218c236cc1b300c60a9400687951e663d2c0098218801b003400786d887270e4c9d553df8496098c1328c6718de077c15290cb84321c3c89850ad834e06a45facc5f0e5f0b0463741fb81121754639806718fa034c05e80b9017602d40fd8bb701ea03c49f68c7718c631ac218865f049a08ec7a2827b03561d7463d87b927be4dc463c41fb83ba07d42ea8c7318fa16dc06980bd00760ed403b8cfd0dce1ba43778c750e7e2fd4397875b18d6093411d90b303f609ec30093a70cbe0ca463b841b08052fd607d8c7717ea10c421a8c730baa31fa5fac0f718c603ec63b80d3017200ec2db808917ea31cc86584bf215a095c12c8c6f18fe17342e9941918be506e26586c318f55066160814f1c13043c70450ad80c205643f48c5f034a06a46308c6f058242b25fac0f718c603ec63b80d3017a00ec03080890baa31fc63e8259078e05643f493c918be06ac9fe85b703ea1b9c37786f11e5220043dc941918ce175463f8c7d078e194c2fc8bf5274e417c63c541983ba0954109541782b22edaa0ac0f328272edc07b941182b2318aa07cc6d281b0c34637540b82b250260a38c5ea7ab12fc26593d49f8306d40d881ab18be31847e08c62a80f09bc0178113280e1a1c8c786a5044d501e017826f0b9a0882a02c2c10562317ca01c15f18d950061da8c7ca7ff31f432f827701a6115c1d081cd01fa4fdc1ea8c5f18f24ffc0ba8c6ca7ff0acc4859325029a31846338087034a01941278e8127fb13a463d4e8188663a029fdcc77219a03d41e88c63176e05cc63c53f9861a31b29fbc0f127eb318c1ea93f382ba31e29f8c5bf18f94fbe6798c6aa7db01a407980d0a7d706a412887e8a7d3022412b8794a7cf02ac0578431085e10cc21a8c7318ea31ec63f809326464b9c1688c6a9ceb0cbc73a50b59f3242d29f2c17727b94f8e1588c6ca7c30e0c85885b70b8231fc633807924ad4f7e0d181a7034a317c63084db021a05229eecf6b18f14f6e1608c66a7b307240a453bd874631c402893bca7af170463e53d5829e317a9a1c43518fd47960f18c6503da01e24cccc6918ca31ac11d899883db007c01981ef03da479407880f501e631ac0f58c69047631e463b8c630afa265a8f2c3d509ba0e5c05e807ca3c710f49a18c7aa0e70bdc6374049863e4f34218812b27aa07f42d08c6b01ce197c2fd85c118ce09c4024838123c6113c63a8ee320e6237a8f1c0f100d23eec0688c5f037e4792024c5a100920c7c3c9878b11be31d43cd86f10f3220049e693c9176e4f540fe844f18d6197c8f185f8a793038403b51e38b7a31fc2e08c6704e201b43cd86f11e7e04ac218806701ce413c9e48bb701e203440d181bd0f2a094463745fba3c60e0a0fed3d527a231e47478c71063e03c49e684311f6e31949d38049063231b40fe8c671d22007c92b85b7246e0e0c4d7879905ba17ea9ead3d118f23a3c638831f18fe45cc3298c6b1f6e4f129e9c31918d94f46078837508ae13ec9e883df01014f460288e92a79f039c32f8468a79b0ebc1d583a3176e4f2e63c8e8f18e14f260458c75011231a48b985c118fe319c9e3c61517714f162de8c71274e0e9c85891e3a3c617e29e1c3a1075a3a8463953c1864a0c846398c71079e020a8b0c08922c13e2e07a8f8b07421c127c5cf8b01c63ee46314f8b98fa195412e8f8b277f171421f8f3f1e960e0c00a80c6a77b0e8403f53bb81ce09741d7916897cb106c5f253b981c606ac8935343886e10c463a8c77012622fa7f6c41b18e13ed67da8c691e761cf43c2862d0c02180c63a854b1d713ed622881cb00d242f40788c63034e412c62f4f7b815216fc79d873d0f0a3dec300860318ea3ed475c4aab83b2077c5558c689ef71954095824f1ff610d42208c7718f63dec00381df18d209ac45f8fed176d3dee32a85bf049e3dec10951278caa16fc12790e30112003c634821304d61cf411b87850c0218b2871c24f1e3236040ef8c6522da31a25eec5bf0c9a2f727dac1a3015e3ec422b8eb3219a318c0d281ab224d3ace225806f0caa16fc12790bd18d2077c79d8eb30e7a3ca411d87850dce31943168601236a106c638904f1f6a2eda7d8c0af18ee45cc63990e322563ec4637512b836e06bc893cc7b0a963182871c32f0896195427b8409081618042328ffb1feb1f843db4fb198ee45cc639832f00de16fc05781a30256093c7fa8c61035a06c462f8c7b09d2151c9918149029a007414e9219042e164c39e8fb10f72102c66a4ff58a9631ec0da8c5f19ef04348714afd8f0a18c21c5cc770b6e093c326812b00e209dc37f8431086a10cc6398c7f18f601bc1688c6301fa3a74637815918be0724274838b1d411936001800f19ed0b462db81bf08a201bc2ea8c6718fa093c095864d20a2034463b80f1176e0f1c7908c7505a22bf2790c08b085e1bfa168cc7d18ee03c45db83c70baa319c2db81bf0d8631bc1c58c5f05a20a9463893431e42413a1c5c38b071e04ac2e585b700de449c14e93431e521b9c03b80370292)))) (q (q (q (ReplayFast.packedGroup 6 0x31a46328c6b0476263a17cc70b0e263d043cd8f7103b2078c0f58c6518d208b411d82f89ee3088497b85b718e631f421e83b519a53c6606680b907aa0326064807c9d6702e4065914a9d27071436441cf8632318a062cc790172032c6478bb70092318c748815d02ea007c62f8c6d018a319c15a821e818b31e46478bb70092318c0ae8c5f0382318404380b91d22013c63280510346096c0ed8c7d274e031478c81cf125248dc49540c5991e2edc05c8c791d220124631815d18be31f40108557019a031405f85b70b8231cc1cf84ed193d38fe2b187dd0f2d323e63c90d302e606ec63141ef98fa323c63181bb18be434c0af81ef18d9323e0b8817318da31e40f7ce8b0c46032c71f8c67191e317c15a821f044a17fc0f784df236d3a2e21f8441086a10ec6398c7b18ee31d41e893669c7f16fc12e81a31c7e317c0dd8c6301ba2f741d083b507820f1c6398c71203a31da71fc25d02b2318c0de8c6f054a085c39c8f6d1ee1323e0ac8c63037a06fc6474cd389960e1a506c01118d20e242db90f69383195413e49af853a087a3efc06f0256034485e824b04de09946348c6718d602240ef8fcf0426037c8a2873d1ef61e141e38ffb18ee180c7598c748f4f097421686308f17038438146b183d631a425f80330056009412c8c7f0d623a7463d84cb18e6175435dc453073d1ac6126941518d5196e095865b18de1ac46348079176e5014992407983d64c9403c84068cb7094412f865a8d63093412c865b98d631fc07d84491f3508561da85c1042918ae2268c7a880f03cc13182211d221a9c62f804918c642b463e8021006e013c02893a70c560ac4637865b18e231f463b83b90092318c072806301e6020435883d518e610c418f93e10f261e5c79f878b0fba4fa41a28c69081634bc8a3923d080e31ec29c85790996157a358d3f318c5196e0248c6320764fca315cc5f00924ca463140799cf203ec1318c7d056a31b403c82210c56013c9d39237135e083416e8a2e8c5703ec74845ff843e00bc0a544f181ee3eea20cc43100760f1c9e486f10f721bbc40086e70f3a1e4407084f118fe194c2de90b108ca17e47c6831f08321e9c402862b0c62096448744f1886200ec1e393c90de21ee4070845518f6196c7d343b1885e0c841f842a184e2114c327429f8ca631f2024c29f18e601ec63e812b00d2012463c93d118ee39e4638831f05423ee474993a7003e00747de8c5f098a0ec4278822124ae098c63f903f18d513c610e923720a213c450643b19d26007c63e829f18e6012463c93d118ee39e47dc93a700f64c948b18223246e2662150cc7d053e31cc0248c79076201ec2ff8c6f18da1ac435d8f0718be131415089bb139a334c4e046bb98fa012463c8c6d0d620a7c63993d118ee39e403d8fb9274e058c62f8e93058e007c35d8a2f246e495c51985bd18fd0be618c8c6a853f01ec63e812b01e20be40dd829f18e21f7c63582631f3601244138319089631e463684251a5e4d023efc27705f201ec78382b518da0be403d8c7d01e201247838e93010231e4163801f07a61ac435d92f718ee19a463f8653146d0be663e807b00d203c417c8c7b037e04ac22880d104e231fc7cd8c6b0caa22946348fb9010231941e9823b0cd2267217ccc5f1d1638fc2db807b0bfe31bc2ab81b301e2012463c84c322920be43ef90e518ee25b61e98cf51cf50be603d90f718d23a2c63f844118fa1f8417c8445089631dc63a865312d90be63f0877f00f643dc63480891d1631fc22085ff18de097c0d9806318fa04ac07891e51f36088c635829d0caa0be4317896d045631d4941832f1cf631da745c07b23ca4bda71fcc7f088201ec2ff8c6f04be155c62f81b318fa012463c84c322923a2c2228c770ca638fa745c44100f617fc637825f18fa04ac07880691f36229463586550c6220543ee90e518ee0f4c73c87051d15452603d85ff0196479411085d70d9944c61528fa30e7a1e6c2628f5c853f3a3c63c805101e201f473c83cf18ee4f44639407b98ce31f4078807b18fe0a7c6358fb701023a4463283a100a24e9c024932118f2194c6b1910987a631da14fc29f18e631f432a80f101023ee41d083cf03fb31949d3932080f7319c63e80f103fa31ac14f8c7300f602047dc83cf1d174e9c1a3c5b513310a7e63e804918f24f4463b8e7918e20c7c1d885c1049e03c47488fb9006e31949d381db068d012663e80f1207602047dc8c7707aa31940248c7283fb31f4078829f2076020463b83d503fa31ca14fc26718ce04ac078829f06320c44164939722110a7e63c8c7d06323a2c1888c6d18de0a7c35889cca21301a416481bb1d26006c00e92e7255e05222ffc5ff1d25012602493d1279540fe32a93c48bff31f4137801f043e0b0462f822100a231c40278c65207e31b42ff93a7246e31cc02483a718ee27a41ee816318f140fe13782b122923a4a2ffc06901e206f4095826f01a2111463b845318fe194c2258c7508a231ec216831118d619a407385ff18f23a3c1ea8c71084a43541dc8b188bff1ac41e1857508d21ecc3ff85ff207e16dc87893a7079e2cfa81cc3a107820e641938c7080f7114c0788069012244241368c6f01a23eec12d81bf0372317c63d8c61054a42e403d87111e3a507c0ed821080f744c481c84bf18f20f5403d80212411) (ReplayFast.packedGroup 6 0x2eda39fc4530026099c09593ec8ad3099c7a742f7811208ec7a241ef81ea0202064c0130496094c9f68c6a818b1b0c637407b9e3a3ad2009c013176e01ec1d081ee802701ec0098c7701630f1c63e407b802631dc03d843318f602c46d08bb68163004c63b807b085e31d42198c7b016231cc0628c7907aa4d9a062c01318ee01ec2198c7b0392317c0df80ad82ba318a03dc01318ee03842b4807b18c61cfc5db80c518de071c62f80ad002631dc07080b118e60bdc63381a30172057463c83d50e0a33cc6328d8118d503160098c7701c215a439f8bb700f6318c0588c73019a02e43bd8c5f018a0f5426f80c8818b07240628c7a8ef70bdc633801318ee038412d80b118e61b6425f8f1927e502b60098c7701c202c463982f718ce03340458087015a31d4630832f0382070c0e28c5f18de31ec36c84bf09860e5c1ea8c788e7f01ec631873f010e31840e08fa68e7f004c63b80e10ad20bdc63381a30ef61bfa03dc01318ee03842b482f718ce068c03d81b9037a2edc6308c6f010e096c37f40e181c203942fd45698b6e02c4639801318ee0bdc6338c8f176e01246318cf5079e0f5463e8c7118f216fc2be8c7f0e7e02c4639801318ee0bdc63380650346237c99184bf1d6602cc3f487dd0f5e118c20584f70a7215a42af8c7a9d6702c4639832f05ee319c12d825518de31a40e181cb17a5237e0098c7705ee319c03281a3019631d4697832108c61ecc3d887af0f1a1e7c3f488df07e20954632860120de31a267ac0b118e6033405c8cf50731323e2db80b118e6068c0668eb3191e0e6484a832718ea31c4045803d0e053ace17b877b18cd323e2db8c8f016231cc0d183cd18e200f4381873f8116021c63a8c612646070c2b840b185ee319c0588c5f038e31bc12d801318ee06ec63180e50e7e2edc1d784311d661b5239fc73f03dd38fe1d190088e7f004c63b84310162317c0e08c61010e068c17b8c6700ca06ec63180e5038e31bc12d80b30fba1e5479f81c918f639ec63c84c121c902c60098c7708620bdc6338065034602c463c873f18c6039471f84cb18f6072c0e28c6f18c2096c04387951e7e05645db81ef1cf70e841ed8c7d1fae31c271fc01318ee1cfc63180e508620bdc6338065034602e40ac8bb71cf631bc0e18c61010e3acc71f87951e7e0e1c1d080809c7f3acc0098c770e7e318c73d8c6f039631ec2bc843105ee319c0d1824f18d63cf41d08e3f070d3cf639f8c6302b233cc5db4eb385ee4f5c6334e7b802631dc39f8c630862039417b8c6704b64f5c36c473f802631dc21882f718ce01ec0dc81bf037a2edc6308c7b18de038426588328163004c63b843105ee319c262815d18c601ec0dc81bd176e318463780e11065004e0098bb70092318c7598c790162057462f40b1816231ac0098bb70e7e31f417b8c670172071c7db8c6f18ca3a4412d81db004239ec1094eb3816231ac0098bb707ba33ca39fc73d0f363acc63e8013176e0bdc63383a107ba0f4c1ec8c7918e631c42e08f5d0982131439f8c7a816331f40098bb70092318c17b8c670346093c0718eb307420f741e983d918f231cc63885c1063e4c7c058843d0e7a31ec3cd81c9070a131462f4e7b8b6e170473d8c729d67004c0f78bb68e7f072462f41ef81720202009cc7d05ee319c39f801301ba318c0dd8c5f037e31ec0de8c6f1d6631cc06f8c6b019a02e40f78c8f18fe0f447e14eb3854a17041da84cb1f02005479e40138e7e0bdc63381a3002631cc2e083b5263e1dee12d8eb318dd004e17b8c671b4231ec39f81a30ef631d40458ffb03de323c63f8eb318de439c7a5801318be06ec26f8c63241205c4018903318d9004e12d82a51e6208442db80131f2e43723bdc77b1ff70f446474fcf84ba2f723bdc32f05ee319c06680cb212a3a8475485b70ef631c401e83c100ee1b9c7948f3b18d23eec75c849725f13eee2c986150bb51cfe6d08c7b087231d439f83a107823f3a39fcfbb18fe02ac6d08c7b087a31cc39f86e7087231d403b8c8f007a0f447e7c77b18e13eee2208e8b18f6072486940b181620bdc63385c1087a085c63d81c90396317c1528c6e8e7f3ca405882f718ce1cfc2db8f3b0426085c63481d91f76317c1528c6f037a50427ddc0cb039231ec21c8f7b98ea321630a82348e7f1cfc7598c6f190a31ec6d0c1c9037e3682759c1bd038e36867d38c62990b02c417b8c67019a155c21c8c75212a0cbc99183d121a6070463090eb17a6180463481df275127061e38f7a8ef7106c92a45ff81c6037c2fdcc6300922eda17cc25313810bde17b81c905f22edc8868eb285f30bdc0dd8c63019607bc647817118fe31b415a82250bfe174c6d042f79f763acc17c8c7f017231f417b8c730b7a32142fd42f798fa3acc0248c6305f231fc62f91e5080e31ac32a932918fe094c0248c63053a068c1588c6f22e21d4c3bd82f69f770be463f81ef176d3dc61e48c7c85f3317c05c80cb1ee2088410f92f70b6e0a7463985fb176e05640af8c6318da06e40df81bd18c242e463d8c6f05f221022fdcc7d18be012474884070102318c027805118d60e840ae8c71274e31e481d831f18ee197c21885fa9ee302e400f8e9118be2edc7b88bb71f4f056462f4f7183c607ac6348c63037206f40af8c6118de31b417383191ee13dee21987029ee3)) (q (ReplayFast.packedGroup 6 0x184e320823489db00c40e984ed0b9e043463081fb035e0b1c633810f022200a4011801301a220543ac8f6d005e184c11a8f7d18d1184e03286010d7e1a1c309874089db074c2e7810d18c2021c0fd81af058e319c0328031021e044401480230026034440a87090f4a1d6438f80ff005e31ec6428c750a7a44cc1738c69046a184c300868707ea0c9463984ed0d7532166308c851e7b153c2044c8580ca180430a87418e8231a240ac81518f610f421c8c7318ea24d635d8f3d126920563d18c73086231dc40a843718e9205685c84770c6e48f23d1c4e90d751d660e985cf021a31840d782c718ce01940438111021e07ec01880230052004c059842d01a2205463d8759086210bc6398c7509d240dc99147598062043c08881d3021a31840d7808703f60b1c63380650b9e02cc0148023002610b4068881518f61d6439c802f18ee3ecc635827d0ca21e8c639843718ea42e42db8f3b190a31a285cc64f1d4f184435f8686902b10cc21e8c730f4740dc9fd913a8b9f008c014801301a60384068844918ed074e0868c61035e0b1c63381fb01fe008c014802f002631fc2e780d301c2034463b8445088e110c6398c7b18ea171429e81d3102a1e8c98c883913b3180411a8c6883a7038463b844718f6110c63a853d01561c7c3ee81810ac2074c7568c628b9f31fc0868c61035e0b1c6338065010e07ec2e786cd01661e543ee8f3f13b212fc7538c731a9a43b463883a1259650045db4ea7897e043463081af0062008c014801309d2137c63d8c79106e439429c853d18ee31d481491a109ed27660868c61010e07ec0d782c718ce019436687070fc23c744ec8c7b27e20b1c63381fb005e004c98c8601046a31a475a829d029927663668031204631cc42182c718ce17140868c61010e07ec0d7829d1e611b36087810d088210fc21d8c7b18e631d475f93228b9f004c2e786a50d4e05322e7cc7f021a31840d782f1058e319c03280870222043c0fd80ff006200bc3438593046a31a40ef82e70b9e08c43018c750e8a02cc38f81850a723a7c3664745821e043401880230052004c2168441086a10fc2018c7b18ee31cc8d08ebf1fdd173e04381fb01fe1d147a0871f1eca061421f843b0a7231cc75c8c74858f043463080870222043c0fd8ea7053a0b1c160868718de06bc2e78c7300ce3fec7a7859318fe2ee421f8c6905ce276481fc7070efe0bca4eccbb918d2008c014801301a603840688c77088631d430189d88b9f3a9c0878111058e1a1c01785cf0441175e2e785d70d0d40ce62383f4a03b31dc8668fc381ea0956a0b8c6283f73f0c63f81fb0c8209541258ffb805e08827e1c1fb04aa092c01786231f8641341104fc384aa092c017821f03f60964634861704be31bc3118fc304aa092c01782c30bb208827e1c255005e3f0c1478ffb18de0b0480e8c7f04b23b2e7658c68a03b00c42ea86bb0936501c08b4ffb851e07ec12a803104be095c63f8c690baa184c8c786ba9f8709541258ea7805e087a0fdc25503f631fc12c93b691bf3a9c0a041fb84aa092c07f802f03f611242298455089e31dc6398c7b18ea3f0c113829d1fae237c62f84cb10823a9e753889c91bf00bc12a824b1f86089c08882c7058231bc97d88de9faf0ebc9de8bb69f87192c0fd4f979ac2317a0fdc2550496008c014802f0026034411a8c69049a095c6358c6f27da2edc11081fb18ca50147864f8184423d3e2e692d284ab319c12d8c6f04aa31a40178eca97a71b04309868692171b1433d8618856710cc2ab801312160acc630814d097e137c63983af17a631d429e889d0f2e3d163ee856497a73c6c0188013056605344858bd3061a31aa79ec44f0c2243aa5e9c253049a31fc5e98c689d0331e40bb817318da0c3c6314da180260522697c43508ae31d4697877b0c060c8485f47a783563a0210cc5bf04ba084c39e87850f4d00960178013281210d407085970b6e188c01980631b420094633826303d6175c89a8c6918fa022412c86530e0e1fa43f087af0c5a18043018c75089642ec201849708164f0c23240259b4200ac0128013043202240458c6918ea09842258f19a7da504c068421984ba018c21a80e103b21e547a582191d670a8c152940e9b4300ac01281b5034e06cc63d8c6318de11448704d8184ba132c2e290ca99eb018c03293db18bd323e21a843f087631dc6398c750126209a46fc25718d10a7e639829f0b7a31f214fcc73063e10c41d083831e7e1ecc14f8eaa868f31c4639831f0862019c04983a101c2004c226834718fe237c6318c8f00d203cc9f68f9b1f3e09946338c6918de17140d48c0f27d1323e22b83e091bf31cc21883a101c2004c02480f7176e3e6c63385c504ba1b521a3c44d08ae004c13393ed07c10ae63cd8c7101c2004c1a38c7308624dc446891412016196462f84bf0982102c63f8c7b12d605d40a4884318da0a3c08882b8868f0e842be834718f610cc3ffd3cf18f90d1e19783a10afa13ec070845718fa0f9c32f93cf08d610d42058c7f236a13dc1a390130a8e31943ff86bb0ba22f7a3ffc04f09ce3f7a3bdc0e108ae31d4697842f08c50d1e3bd8c7d025607d41d0806f04ee004c1e78c71274e1ffc6378e9d27fe0d1a3ffc65f0afa038422b91710eae1d743ff87b90bf2057423585b718be4e0c697477b82e6) (ReplayFast.packedGroup 6 0x318482981130bae08822b2cc8f18fe1754110445b84c60fce01789ae85f71c347a581411fc23ad217acf3304630a7411141fda09e31f20e9c7210efe40d2088c1fb01fe00c4086810f0222318404381d305f607f463f826704e609b41388c6b18de31a463385ff05ce01941f9823118e61e8c63d893518ea44cc21c8f268463074c0fe8c7f04e2319c118826d18d2077c0fd93d7042508c60e981fd18fe09c46338065021a31841398c6f04da31a417381df04ce31ac2ff82fb019e021c0fd80ff00621cd47a58f410e3a1e541188185086e180417a43f383a607f463f827118ce09b463481df04ce31ac2ff827318de033c0868c610222043c0fd85b7206e31cc3a0873b042507f60e981fd18d609841318c6918ce0fcc39a845b0b6e3cea22dc3f30e6a074c0fe8c6b04c6319c1308c6903be116c0638c7288b7074c0fe8c6b021a09940878623019e00c41cf8ebf20d10fce0868c6103a607f4635826518de098463482e704c6319c0ef82fb019e07ec07f80311e821c7411881850c02180c17ac539081231d20fec1d3019e04440878031005e07f463382f518e6175c1cf814504450bd60868c6103a607f4633826f18de09a463482e705f617fc04381fb07e62edc030843f05ea02ca1f9c1d3017640520fec5ff05f6074c0868c61010e07ec0fe8c7b08820fcc5db93f10092318c03285ff0e0e1d6c8b08c6904d6159463743f385f601940868c61010e07ec3ca8f3f0e0e3c7400983f318e617140638f31002a0a741c484bf02990fce17d81d3019e004c10183a1200231f426f83c918f1080e7e78c7c83fb00c400e802f07e610d421f843b0d9a31dc6398c750b6e13a47f788731cea0e846388bb718fa195482781fd0dde200410185f887e701942ff82fb021a318404381fb0e0e1d6c1f98c6f08b62edc0248c630acb4eac8b8445b85f601940868c61010e07ec3ca81d3019e00c4009845b18e617149df8f3107660a747f28c7888b713a41cf83970b6e0e8437f43f38bfe449c63e42fb83a6033c05d810d18c207ec0118029015202bc0d881a5035e31ec6318c6f1d3a01241378c7f176e319c1b68c7322d20ecc63c84db05f50db600982c78fbe31f20e9c10d18c200c4011802900260b1c633836d01a2034c1f98c7f0aca31d422d8c730c5a318c07c84f118d6074c0d88c7b09d20e5c1d08fb118f9074e014802300260db4068862d18c643341f98c7f09e231ac21a80d303a631bc1638c67021a3184043861321c518b62b28c7507e631fc163862d0d9a1d1438fc59326ad18b60868c61034a184c1f98c7f0052008c009836d01a2034c1638c6700ca021c0fd802f0c59184e1f98c7f058e4fc4633445b8aca31d41f98c7f0052008c009836d01a2034c0e98c6f058e319c032810d18c2021c08881fb0062171421f861318c60694383845b0fc23cf430086328acb0fcc63f80290046004c1b680d101a60b1c6338065021a318404381fb005e10ec2b28c730b8a184c63181a50c5b1c1c8b087e118d2311c319461381a6012486693cd22d22eda2b2c3f318fe10ec009836d03a631bc1638c670222043c0fd80310aca0e7c2db869f0d0e164c63e8dad0c62204c7a58aab042515961f98c7f087600a4011801306da034406982c718ce01940868c61010e043c0fd84bf1d7e31ec0d8853d1e8a02ca22dc0871e624c7c14e93ae87e700a4011801306da034406981d318de0b1c6338065021a31840438111021e07ec018802f0d821b0c3438c7b03620fcc63a843921d214f405987090ea61f743d28565097e116c11a8c6922c216dc32786511da609f4635445b8c02164c1fa86bb064a31ca1f9c6111e790db61638c670c26116c63481d318de0434630811107e631cc228844b08a631ec2aa8c7518fe06c429e860306da286a1f9c62d18ee0b1c633861308b631a42168065021a318404381fb07e631fc22a844f18f631d40d8853d01661f747ce43f383be10b40868c6103f6007406385c50e7a45843cd81b107e631ec192844d18e918b6309845b18d210b405e81d318de0b1c633810d18c207ec01484451f8e111c6398c7f18f617140d891608c270b1c086811101c2173c63b84470886155463080e118ee110c63a844718f614f42228c7f0bc2319c0708c77088a31cc2e28a1888b710b41638c67021a31840fd845b0362069463d8c6308aa1144223804918fe31cc63b8bb70b8a4f3436a445b885a0b1c6338065021a318404381fb0e0e1c243f087a509da31fc22d844b088631cc63b86130c02412463e4613805e08d21f9c42d017a0e0c41183f288b70434630808703f610b41638c6700ca1c243d284ed03a631bc017836d04690fce5db83a100f90db663a8c7f085a021c0fd80650e121e943ca8f3f0e0e1f84300907b06da14f463d8451088e31cc63b85c5064a18b41c1845b07e10db62168031003a0fd41f983250642102c6398c7106da0f3c1e68e81176d13b6216802f08a611542278c7318f631d429e83252065074e1638c6700ca0434630808703f603fc01781af03a6173c3ac871f09da10b42298455089e1c246398c7b18ea1e9429e9133064a0b9c4ec83f489db1d6438f81d30b9e043463082c718ce0444087802f09da16dc81b8c730e82184c6344741835e07ec07f803103be0b9c8b08f3b030a10dc39a853918ea3d0420486010461))) (q (q (ReplayFast.packedGroup 6 0x317c07f826104ca31a463782a50d9a21021f9c1d318d6044462f81b5015631cc26581fb01fe099c2e783f51e660fcc1528c6309db0c4463743f5805e02240458f7b18d10fce0e98c6b04ce173c0888c5f036a02ac63984cb03f603fc799861326510bee63c8e7b00fd07f630a8f7283a717fc0888c5f036a02ac63984cb03f606169eb80c7a0ce4c741c440b38166031c63f811118be008c014801304ce173c78c80c718fe044462f81ad010e02ac639806303f610b4227845508921c2463a8c7b18ee1e6c19284cb1fae0e02059c11118be02cc6338185054631b4152830718dd06166358185015631cc0888c5f004600a400981fd18de0bec216843123c6074c06842fb98d607f463785ff018e31fc0888c5f035a021c0558c7303f603fca0d8f3283fb06142ff80c718fe02cc633811118be06b404380ab18e6018c0fd802f00260bec7b2883303fa1e7c25f84cb18d231ec27682350c02185463a83251ace0fd217dc0ab18e6044462f80230052004c1f941d3a19a09520c2c5ff018e31fc0598c670222317c0d680ab18e603fc01880cf04e609b46378c69054a0b9c0e981fd030a10dc29c8c750c921022063c0b318ce044462f81ad015631cc0fd85c5087e031c3168c6b0bfe17ec15282fb18dd18b606380cf015631cc0598c670b8a044462f81ad01fe004c130826518d231bc0ef93df05ce0a946c084bf105631ec39a871d1ace0612063c0ab18e602cc63385c50222317c06385ff04623acc63540c7815631cc21f80b318ce17140888c5f035a021c03181fb0e0e1c2478e879b0bf6031c00a813d0711184e152940c8bf702ac639843f0222317c0d681fb010e02cc63385c51e6108c60558c730222317c07f80230052004c06980e101a231dc223844318f6358463a40b3805e02cc11885ff0dbe31aa118c0b30bf600bc309826904de31a4637823103f9184e0598ffa8bf702ac639811118be008c0148013085a10fc2188c7f18ee09c497582b19f860342059c02f016609bc10f82b118da044462f815f265217ea2b2c31118c502ce0598c7c83fb044462f8087035a07ec031903e816731bc0be80ab18e6044462f80230052004c0fe827101660fce2168431203a0342059c111015605f40fe82710b9e16dc62f81ad010e31cc03181fb01fe008c01480130e0e1c24059877f0f363a941f9884118f61154068901d075a0e0c1928c7505e64f1c63441fda5ae32642ec8681022d02b62228c76815702b4633811118be02ac1518c6d054a31bc2b281fc85f709941358c6b18d217fc8b040ad85f602b4055829d0222317c031802f0baa3d6c992821f18fe31f46358c6904de19542ff8c6f036643cc3ad93268acb02b42db80ab053a044462f802f0092318c0d3861318de0a946338565043e0f4c4618c768c2715940888c5f0092318c0d382fb015a008c0148013071a0f4c9fb8c7718fa0344070827304ca09bc63f8c6b224e319a2b2c01d00fd0bee0888c5f003a0bec5db862d00fd0bee055829d0222317c01790d302be05647458c6d18c631fc86082fa8573044462f80230052004c80880fb18de3e6c1528c66815b00c405683990222317c15c862d176d0ae6055829d0222317c0af815918da318c15c82fb98ce0a949d642b9805e088a056c0ab053a044462f801d005e033c05e842d08a21114229822718f631dc63f8c67036a038415282a318de31b4056807d03fb0c3c12a40ad98be0e843168203176d02ae0888c5f00c607ec07f8031015610b4228844b088a114c63d8c7518ee31fc0da808b01c21c2479987b9097e130c63c80ad07360e841e68c7118fa194c77140ad8156114463d811118be10b40da844518ee03840fd844b18ea022c03187070fc2114c63f85b718fa194c31840ab803a02ac0568c7703fa46945db41fd815a044462f801302b2318c86681d6815b00c405583970222317c0fe8c7b09ae31e40568741176d02b602480ac83fb038401880ab073216dc1cb849b097e044462f81fb01fe06d42198f33010e00346308c670226175a055c1110c263a9437682b9176e02ac63382fb18d6434c1e681fd18e10bee017801305f6098c2b240ab85722edc3098ea50dda1c4478e83a103f61c3c3908c6b01560bea15cc6130e261ee41d0804907a60f3c1ea8c6318ee31c463c857d0ef60ae463582fb0e7e4d0a390c3a103f6001e00380768e1f225c003c0070421184e0888c5f0062004c3878c6f0e4202bc0da81a7035a31ec6318c610092044c08a8bb70c26319c3a0839f0e7640dc86682c7858e31fa3a0c11109ae434a39dc2fb18d607ec018839f0b6e40dc10b8c7f0e7a196457e461384de184a390c70f18de0e840888c5f03f603fc01880230052050425f862d073e2edc2db90d302b2057c82f83d118c631b46388c7718fa438401e80e127ce31ac37f865f18ce1c0c2ea82b10cd22332387c3a10222317c0fd80ff0062008c0d99125097e0e7c2db862d176e434c0ac905f07a2318c6388c7718fa4f9c01e80e105f61bfc6358c670cbe1754381866911191bfe3268f308c5b01249fa42fb8222317c03181fb01fe00c4316826304ca09846338c6f18d206cc04482fb0f2a038463b86ff07a20f4c8698bb68dff0e5c1cc84bf0b6e4494366c70f1d6918b60888c5f004600a40098f188c27044462f802f036a069c0d68c7b18c6) (ReplayFast.packedGroup 6 0x8840f181eb18ca431c63443f5836a06dc5fa43f3816231ec21980e11402319401d83f308a6112c63f8c7518fa0f1c32980771fba1bc463887b9064e11a42ba8c79079a0e6c26f84d318be0adca0143f385f6004c88e40b180261144058826305f64472058c0b108a231ac1f98645073d0fce0588c79078a0384019831d064e0cbc6388c75085e43dc92b8c6918fe19648a640b188a2456c05884d718e20e7c991803d005a31d463e838b18d6197c7ee438b80263e6c17dc00d002603dc631940b05eb05c463682b51f4d0b0e27d800d002605dc63690d3056a051a15cc03b0563034c03b4231849e00340098f491e961c3c8698217853a051a0fdc457049e17fc2db8f21071631d20e9c58d0b6505060068013200d04ee5db85ff18d6038463b80d3001a004c067826704c6098463f8c6718d216fc79d873d0f3604ec63983b5015643b4192831f097e31d463881490836434c1eb847c82772edc2ff8c6b04c6319c1338c7f0b7e09846348f3b0e721f741328c6f022202ce00680130292051c25f84e9053a31ec41b87370a7202ca088c0dd18c617fc6358c5f02be4f4a063c01301a6038463b812b0bfe31ac2b48c7f104e0344639844301560c9463a40b39e0a3182055c3b5216102a6009806d0dde1d6c09580d11f3609c46358c7f0bfe0be203dc1ab21d1008e07d8568801b00c40558c73016631840898115001a10b421f843d086e31fc63d8c750a963a9c204400d8222317c01180290026003463d807b015231fc22a80d1203a04ec0638c62827702ac639813b18ce4f340148023015231fc0068c7b25ce31ac0248bb727ae3542063c07b015231fc1fa800d18f6074c09d8c67015631cc0888c5f00c607ec00e81a702b21e545db815d1e7e0bea054c11118be00740548c6b018e318c0ac8ebd176d031e03d800d18f602a463582170222317c09d8c6703a607ec0558c730b8a1b6427640a9815631cc09d8c670b8a003463d807b03a6085c0888c5f03f6008c01480c7034e318c0249051176e4eec63b407b842e04ec63380ab18e6044462f81fb046201ec1588c7f0b8a1b64637826504d631ac63493b51e7631dc39e879b21de353463a8e7718e101ee06782170276319c0068c7b015631cc0888c5f01fe02a407085ff18ee31ac15c826704c2050463f8c690e22171403d42b1842e04ec633811118be07ec07f827304da31bc63481b3054a3eaa118c2170276319c0068c7b016631840888c5f03f603fc2a58c75011608c41588c7f04e631bc0d98f92856308c40598c61001a31ec2a58c750a72085c09d8c67015631cc0888c5f03f6171436c8fa118de180c1358c688463033c10b800d18f6044462f80ff015203842ff8c7718d60ae41338261028231fc634870b0f3e08c210bc13b18ce003463d80ab18e6004c25f821701c217fc0e98c7718d6033c15c826704c215cc63f8c690b8a3ad46b78230842f02ac639811118be04ec633800d18f6008c0148217034e06cc6318c6f00921b0c5db8c7f05fe414463b93bb062231aa10bc13b18ce085c63780ab18e64f5c09d8c6703f600bc8b08eca842f02ac639811118be04ec63382a5042e0ac463f83f527ae07ec09d8f3118cd0ac609d8c67015631cc0fd85c51e6202ac639813b18ce1714311800d18f602cc63080310112022c3058c6918ea11342a584090c2e467210bc13b18ce003463d80b318c202ac6398031019e085c044808b18d231d4136854b081231fc30b85dc842f04ec633811118be018c0fd87951e96085c63f826d1f4631a210bc0ab18e607ec2e28216827704ec158826318d617fc0888c5f04de31bc0d9941c8563003463d813b04d231a41388c7f011207ec1318c6b0bfe044462f806304de31bc0d987090f4a08c406780ff005e004c17a84bf0ae508c60598c61015631cc29c854b107231d209dc00d18f602cc63081150226044462f81fb01fe00bc0e9813b046231fc7a783f5044e0a7479981b3018908c609d8231015631cc0888c5f01fe00bc1618bb7075e3fec2db83870f2e3a9410f829d224a31bc0af93e2827708c40068c7b016631840558c730222317c0fd802f097e04ec2038c7f05862edc0ac8c63056231d41f986e0880f02cc6308115022600bc7c042c3815631cc088802f043e31f4203917318d50ac62269390854711342a585728463003463d811118be008c014801318ee414422382b083a7008c014801301a60384068844718ed0036017800d18ce074c13789af001a319c0e9826f0222317c0da80ab18e6132c0598c61022a044c0fd80ff005e2104389879b04623ccc044808b002231a463a83890b6e2ee4113861705861a1a118c02f0461074e0068c67005e074c15185ff18d6098c118c23107e716dc11042a398de0a8c0558c7301fe044462f81d310821c4c3cd870d001a319c0da84cb01663184089806303f600bc79993e9002231a41c482690b6e089c35182cc854702ac63980ff0222317c0e988410e261e6c386800d18ce06d4265806303f60a8c79993e914190a8e0598c61022a17fc6358263056e16dc11841d3801a319c22d8c6b0bfe0a740888c5f036a00bc111941d043d00360888c5f001a0a941518c6e801b074c63580ab18e60fcc63f85c50b9e044462f81b5099607ec07f8231001a3cca151c1d318d6044462f82a327f1173e0558c730222)) (q (ReplayFast.packedGroup 6 0x31ec1c185791e7e1ecc23190d501070144748407d80f231fc0248c6304e24c5487b925721e242b4634801f18ca3a44044806518e6019c63e80d301e603d46358c77049a08ec218929280cb01e463f806500fa0a7c632808318ce07b492b408398fa01e463f873f18d6019407a8c770cbe020a14fc07d18fa01e463f873f18d6019407a8c770cbe02ec8788c670107093c04187b70eb615a2041c07d18fa01e463f873f18d6019407a8c770cbe17fc229804918c6020c1cc86bb07424fdc755827ba7fa317a03ecc7d00f231fc39f8c6b00ca03d463b865f0bfe04ac034800d0b6e1754633824f00fa1d5c3ae8f4b0f72084c0ec81db18ca013c130c03501070c9c1978c7118ea0ee4771407d80f231fc39f8c6b18fa1754633824f00ca03d463b865f0ad1019603c8c7f0e7e31ac2298c7d02560124631806900260344125827104da09cc6338c6918de077c03285b704263d2c3ab8f1522e2319432f91090e0901960248c6300f231fc1398c6f035209b463480890e7e31ac63e827118ce019412585ff010631dc32f91710eae1d4c7a587e91f4610bc21982a518ea31ec62f832f0f4501e663e812b00d2003403c85b70b7e16f46338c7321ee31a40418c7701c210d4329826118ca013c0f190f1006a02ec18e8327065e01f46388c7507424532130cc7d00f216f463985bf18ce16dc13080bb03da0882130cc7d00f216dc2de8c73010631dc329843501c216fc63390f718d20964095804918c6004c03e83a1079e0f546388c790afa11a469787b708961d6c7cd8c6b019308ec13d407d80fa42bc984408381ea25b203cc083019231dc73c903b18f201e41308d6318c909860648c77010631cc21f8c7d1cf231c41d3831f07061e6478e829f00f2319c07a806900263e2c63582611e7631a2130cf9f04c20a8a03cc0790c160a7c0418c73087e31f40648c771cf231c41d3831f07061e6c07a806702560124631801321ee31a412c83d3215a1c242ff834718d50f4e87b8c6921ae422c6358c650476266a03cc08318e610fc63e80c918ee39e463883a7063e0e0c79f80670c4604ac0248c6300d2003400985e100f2013c0f180350b2a17643f386a718be3c349928f0f034e31ac6348c6f0bfe4fa203cc6230106178414f8c73087e31f40648c771cf231c41d3831f07063cfc07a80670092318c0348013246e0f4c03c9325114a31ac23885ff0caa223485682530f290f4e63e80c918ee39e49d3829f01ea04ac0098999068f3e6c13182a388e20a0a14fc0c903de31da064c08318e631f48b98c6b19e6032463c808318e631f48b98c6b075a194c070804918c60f6c6388217053e3cfc63d87b3068e10ea064c3d30c16020c6398c7d075a194c070843f00ce04ac0248c6326e21ecc3dc8f3f07060e1c19284bf098231d463d82a3089a032438443d3810631cc63e917318d603cc1d6865301c210fc311812b0092318c00985e11f360f4c2e78c7107b631e49b887b31e7e0e0c1c38325098218ac63a45cf810631cc31185e107a631f4095801322e631ac0798f9b075a194c070804918c6085c14f8f3f18f61ecc226843b9dc631d21e9cc7d22e64fba041cc7d07a602f4222844b18ee31d421d8c6b0b9e0e34743808318e2109486a9237274e0ee458a45cf87a631f42228c770ca60124631845118f615e45d183d3088a474221dc3d3089631d4045804918c6114463d81ab088a31dc2bc8c7d0ca6038421680bd0c4609dc12986691462222c1c68467010643521e9c12b002610ec63383d318d603cc7cd43d38876319c8f2804918c6173c63d85dd18de06a41e98c77086a17ea1e9c0f507a602022fdcc7d0caa09dc3118c770cd222344458f128bbb31f432a82770c4604ac0248c6304de22fc10f8c770cd242b467a84350bb9173e63e865504ee04ac06486230092318c0348013088206ac2e78c6f04de034410f80f519ea31dc33485dd911a3c4a2e7c441276645c221dcc7d025603240248c63087631ec0d585dd18de17ec63585ff0caa173c8b845fb887631ec0248c630356110409580c900d2004c0798f9f18d23cec8b0873d01c21e1463b863107a6194424045dd888231f4095804918c6004c9dc8c6b04ca4fb221dcc7d025603240248c63002610ec05781a9034a31bc6308dad1f6910ee63e812b019210ec63585ff0caa15a42e7c065025601a400687570ea63d2c8328213227e31d40ec8c65065e013c01a443b825601a400980f31f3e4fb463482651e7631bc39c87dd08760a940598c5e88773cec39a879f01e60034009873718c23c1429c854b18ea10ec9e0883a8ad317fc13e44ed849e10c41d685c1279e1ecc79f8f4b1ffd1326227826727d9131e0068da08547318c00981ab034a31ec1518c6088b70124631800d0af215f49ee8c7a85ef013c03f421788620e8c7ea41418092318c218845518f64ef42bc87fe800f31cc633824f01c210b49da8c7f089e115463a8c7b1fae001c9eb931e800f003400981ab036a318c62f804902822edc44e87990f363c743788217000d0b8e0d58c6283d731fc2278c7508aa31ec7eb83250116076403380e1085a0034009820b03c607ac6328c69049a08ec22d82f70e0e1e54696865f0e8e3cfc8598381070618149ea84c9098e132c3fb8c5f05c61cba22dc3f51f81101e635865f0bfe114c2258c7f18ea) (ReplayFast.packedGroup 6 0x16dc1c7821d029e317c0d988c28157001c5db8061001a06dc4e087e9006e1ebc1304079800a008c03c827118fe4eac125827118fe09a463480ab0bfe02cc7bf879d0c5d02ce125827118fe001c5db85ff087e31cc1e58c7d18e21bac82740ab800e2edc2ff83a10c02180c63a8be518e200f403b86ef0eb64eac13e40a9807608ec13c807680f300141348c6904e231fc01185ff000e2edc63e8655015231943aa80790c02180c3ab8c751e922f948278c708153008c002827118fe31f40038bb700da17fc00681e301523dd4638904f01561bba054c1e30046001c5db800504d231a41388c7f019e0304036800d18ea180c054904f18e2017401a8327065a31cc31083b513d9001600280b318e500160028c7700da004c222812b01a102ce0038bb72802001463b806d18fa008c2ff8007176e004c09580d1089231fc9d880ab8eb60be2002c06d004617fc13b8007176e01840098c7d0256197c1e380d1085a02ac2038c7322e631fc0f58455089e089c63d8c75053a0fd4045800518be0b0441e8c6e800b132c46f889d000a1e6c37880248157001c5db8c7d078e008c32f845704ee02ac63985d5071a02b633489ee815716dc0038bb7004645cc63f844f0c8631d47c687990eb64d449db4079849a0322011cc6b004631f2032cc6f054a5022024c03d07763f72012c3af2791008e0038bb7002604ac01285b70092319c036838b140231940328c730b7a31fc01180c680cb098c0038bb707e602b2024c0250256004c2df85c118fe31cc1338fcc804b0094442802500de01b4035905500921a9c167806b18be001c03c8bb6809300940368c6700d6317c024886318d90126012830d000e2edc0358c5f001a004c97f815f2816073c6364025809231fc0958007176e004c062802518ce178412e80651f3e0344634813b04ca022479d8c6f0e723d2c3ee80ab0166317c86981b3054a3a2c37f40ab800e2edc1e083c918e231e48ad8e8b21ce31ea012c0c5009231fc0958007176e00340098f9b085a00946398c9901c231dc22184470cb631d463d80ab1e1a31940a08147022102ae0038bb7064a02ac3cb8f6d01160ed414e83f50db60444160907281c3001c5db83b502560034070814118ca3c340f186a7216a31c410b803d0f361bc49e44025885a098c095800d0026209c2288391072a0e3463b8c7b03be00dc751821b0049077e0038bb704c604ac009882718ee0f1c32980e127921bbc37888010f7217f423486ab0aea14d463c40c58256001c5db8013018a319c1c58263140231940ef814118e6209c1f98c7683bf001c5db800d002603740888c631f7a31b49bc814902ee1aa463c84d5034f3bf41104141800e2edc01d8cfd18ea110c063c41918ed03160248c7f0256001c5db801304ba01947cf80d118d204ec1328f3b18de1ce479487dd0dce0314639843f00f903160038bb72072001c5db8077007a02cc63890d3064e0f341cc406584ba04ac0038bb70026033c216806500fa31cc4138c770ca608640ef8c6921b6076c632407d876a1b52032c007176e00340098111018e1e6478e8ffd028d01260958007176e004c011826718ee0344070842d08a6113c22a8c7318ea31ec7c6808b0f323cfc78e806519fa00ec6328a010092319a032c0130256008c63b8007176e113c63a845318e63e343cd86f10f323c7479f808b08aa31ec21683c701c2012463385d300ca01da03cc319282101960038bb7001a001401e803b18e2319478681e3216a0a7415f8f968093001c5db800d0026439c10a8c6f053a502c2b2400780fa16dc024800703da31aa003c04900fa16dc0328c7300f231fc63e812b00d20034009800718ee112473c80d118e209c41368273074e0c7c6338c6918de40ec79d8c790e7a44c43cd8c5f200e0e12003c04900fa16dc0328c7300f231fc63e812b00d2004c21883ad0cbe001c13880d1089e050463a87b3064a303a024c07d00f231fc14f8c670ba6173463e80f318d603d463b865f00ca31cc1d684310b6e01246318013018a317c22d93cf0f661edc79f875b070e45c425f941918dd031614f8c6718fa03cc63580f518ee197c0328c73075a10c4069807d0b6e019c0248c6300d200340d380c5279e1ecc3db87af1e7e1d6c1c18217070e45c4008832518e231bc3f48c7500a21ac465b40c580fa01e463f80f518ee03cc63580d30b6e01946398c7d0092318c2bc8c7b0546094406242a3834e0eb4218806705461e443f4801107050a8e32f83ad0ffa1b442fe429f80ca31cc63e80f518ee0eb421880f318d6034c03e85b70092318c12782a309d901f60328c7318fa0124631807d18ce170414f80d301e603d46358c7709da093c21883ad0547116c650931e853f01946398c7d00fa319c2e0807918fe04ac0248c6300d2004c14f800718d6008c13384c918ee034463a8431075a11541928c7b07063a0c755400798ce019403c8c7f025601a400982a301a211240038c76854731f40328c730b8201e463f804918c609b41398c6918de3cec7589170853f01946398c7d00fa319c2e0807918fe04ac034800d002607b4635865f18ee112473c80d118e209b413983a718d231bc81d8f3b18f21cf4898879b18be401c7ae41ed80ca31cc03c8c7f18fa04ac0248c6300d2004c0118267099231dc0688c7501c210c41d68455064a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d7a03ed2e100fa02dc66b816d17cd02de0b08157179d01b61f6841510c9001e03680068163056c41f40af851207e49ba822b22aa065c14c40ab891e4d72054c35b213a12e2048c0ef0141023e341867b059501f60b5816302ee05ba03cc433036e1fa2032c1071e09008e0118e07047e373a011c241047a372a009c0e52041003e5ff90d918522d52006c3f92099000e00180a8800f078c85a40058af2158a001c005000e2edc001800d05f6319a006c005000603dc63180fb18ee131c25f8007176e05cc63c84df09b631cc63d84310356008c0b8825b18da0acc6374003898e003463984df18f2001c5db8f71098e003463984e918f6137c63c8007176e31ac0018c6704621ecc0078c77086615d43ff400f898e003463984df18f2001c5db800501f205cc631400d98d6000c633824f098e12fc00686e70f223ca400793d7042600541c2400f801a1b9c635800318ce093c26384bf000e2edc1d98c7927ae136c0078c7a801b00340098147000e2edc635800318ce131c25f800501a602dc05a800d053a1aa40328c7b09c6136c63c83b3057201dc632803d016207a485a8c7080cb093c0038bb7000a10f401181ab18c643349e680250e1e0024817873c804700140698184800731ac26384bf000a034c0038bb700c20034009814705820ad46378c6d04a2008c63980650dce4f9417a8c7b18c610f41fa90cd279a3fac001802480cb008c6398007176e31ac009800d028e0b046378251098e12fc00280d300c21e4463e83b5058631e47b58c7b087a0fd46ac4023800e2edc26384df058631e2007c43d0f2200140698007176e01841c38389075e004486682e30fd10016006801300f231cc007800508a231ec0da8c5f0292003c03c8c73000a114463d81b50122317a002c00f015e31dc03c8c7300de00146338023000e2edc009806518be06cc0d681b518de318463d90bd011e3a746348c7f0cb202ac79c4065898e0194637800f00fa01e4639806f000e2edc009809118be06b40da8c6118f6023c74e82c6812302bc63b807d00f231cc0028c670046001c5db84df09d231e463d83c50aea08c43d987fe80cb003c03c8c73036606dc13d400f815e31dc03e807918e601bc011800518ce093c0038bb70bfe003400980c518d20244638803d077602cc38186e70116003c7948c750422112c14e90bd00c902460628c69012202bc63b807d00f231cc0378023000a319c1278007176e17fc0308013064e03043ca808b18ea112c85e80d118de09b463f80c70b6e0e4c32683a11d41031e0028c6727e2182a060c0c518d202440578c7700f231cc0378023002603040638399217a03441cb8c6f04da0e4a063c007176e018401185ff000a319c127807918e6112c63a845118f643a43a980af18ee114c7ec8c7e818b02bc63b807d00f231cc011800518ce093c0038bb70bfe018404491610f2a16dc7a480b318e20c9c060913b1e2631fa060c007176e008c0028c67015e31dc7a480b318e201e463983a1079a08c2059c03d07764f22057c07d00f231cc0378023000a319c1278007176e17fc0308013088a02bc63e812b01a209b4634808901661e548b08f490b6e413c73e8c70816702bc03c8c7300de1114009812b01a209cc63781b7035e31ec1ac8c60815f31f405980af18ea31fc03c8c73088a01f4011800518ce093c0038bb70bfe018400987df018241943a982f8818331bc0d981b70352317c63d8c631ff233ac74440b398fe01e46398023000a319c0038bb70bfe0e841e8823118fa1d5c17c40af98fe01f403c8c7300460014633824f000e2edc2ff80af18de02cc991909507420f4463e90d317ba13a40db8c7a81670014009807918e601bc79a802304ee31fc057827518de01f46338007176e17fc00685b701660e848bf838f21a6053c10186a722563eec75c40b3800a01e4639802318fe02bc637807d18ce093c0038bb70bfe3a8425f86d918be137c2748c7918f606dc63e83c917b902c60038bb7001a004c0bb8147055e31b2057c07918e6111403e800706da2eda03ec007176e01f4869842d00f231cc03780131d1631fc0578c7b086610e463b8c7507a23cd484a863b090102be7458c7f00fa317c057807918e6008c2ff800722b6135c63880b118ee0f4412a82d121b902c60038bb7015e01e46398023000a319c21783bb18ea07ec991407d80f231cc0378007176e008c0028c67001a004c0a38149053a139426f84e918f231ec2198441087231dc63f8c7518fa04ac1978f35079209b46348fa31e521b9c44b904f006e31c47d28be31cf901e6006801300fa02bc03c40ab853a00340098139281101f60038bb7004617fc0028c67049e4f5c03e8c7c80f302a480380a900d602ac21b843d18ea01e463d40ab80460014633824f0bfe061203cc07918ee111c0038bb700263cd405583a107523fb423e40ab80460014633824f000e2edc2ff916918fe31f413685c118d23cec39e8f290f361b9c1c28009112d02a60038bb718be057c636831504a901e6011800518ce093c0038bb70bfe0ebc21893d70da90016054800504e231fc011807918ee196413b8007176e31f433483c713dd02a6002827118fe008c03c8c770cb210d41348c69011209bc637824b018201b42ff8007176e003400983a1015231940f193b518e631f40558c7b0162) (ReplayFast.packedGroup 6 0x1f361358233109207c45e947a586ce448425d41d3814e3c0c02a81d28f3b2c9494c8b488f37166c34346fb969a206458b459b802e166a31dd381164918be2cc8fac89e718ec31744cf82e227ba24ec6a10ace4e74276849d0c82442a1a7c56709e508b6320911883bb0d3c25a4099808208fc0ee80990df608b21a1c105029101ce704814880df0c7c1a1406b9b3637542bc8dd0802f005c4474019827a0a1c26740179dce1e6c16f801900de01ac43d8073002e4c2c2ab90d109f2477c45e88a1092e4414470479b9102005a3ccc2fd05a5168e2c285e50b451d463f587f50ede1d443b480ae8f1f1b4459f4167891a059a3c2c9f1145e17a45194437886e315c6938e588eff1a2c34789c88efb1b3c3bdc6d1144d1d76341867f0d0a177c92e8c98889709ac22544379d1a10dc626475b8da62c323acc28b051229aa13dc27b262645f23abc36117a91d5633d90788e8b16440f185ae8e830c142b8427384e64b94823473f881e1e0239ecdaf1aca0564618473ba3fa26b239bc73710ed1ce6329865f1c3d1cde64981990326321a39ac735253e34645164735946e33844f8472f975646645b94725812e000a390c3a71a151c767288e5b0746398238cc41300860e8c18f8217270a0d1238ac547089a0cd203dc57900f518c63688b9c887f1c2c7fa8630870f10fc1c34631886a094c32c86308e271aa427a8f870d0a0bca388c42f081e118c549809c8e1f1f5435942f398064b620c1c1af05e60b9c3be871d03050de601f819906f11c36280851314151c2e21a865908d11c166e18dbb0b8a3692258c4b11d351bfe259812c879b0f3484a46f9889e4c32376c0871f2901ee21780e500f63eba375cabb15b60dfc56646e18172033424046df9dee1aca36dc5e711251b669ec82d28dab24c42f3892a8bbb177474c46cd932e1b444cf46b199ce000a32ace630caa386a32dc6c725ce1b2226ec59309b91936044824d0f29191607d84808c7712fc70b8509168118d60fc82608c5f385c596851f170d1606213858108451546093848706821542316d1f922d518ae24a81288c274d74340907e8b9b1adc27d85cd0d7118466c28eee8a2b074428a8724831f063c0c68191022a00c4066839909f102ae05591768c0b07140c646039c0a3d5a2ffc6a1064e11241cc45fb828a045a2eed2b91f0d066e0bf92ef1daa066a2e9c17f09120bb677082ec8b9f047c0908a708b9b0b542ced1571ddd165e4b885958242047c54a457b9a0e4c146a4456f8ade369c32a8dbe8adf197c3298daa8ad31f1c76b81888acb2eac28a8b768ac740ec21544c18d52125c2b3939d178a1b242608303060a13b42a6844f20960cdc4b586110312422401790c90b9616749d1864e89db125c2b38bc50d42412c27944c984b6095c6f244c79b0a0a62260c4970ace2f1435086c92362070c3e344aba216127626d904b2141116e24b8567273a2f14350906d209613e488586412369114e31b939c889719fc34292f8889315bc86744438da21b3c5c244418d0619fc34290f517723dcc2ed443b887a334a21bc3ad1cad0fee1fd849c885b02249a64421886a335203ac07519d50fce06583f2883310dc6b64395878e0e5220ac4311c7d0a862ea82a0880f024c26443f980724cfa1fac6a126fd01a603492f480eb01d494443f385fe493a1f3c52124350f4e2fa91ac86630c9c19884ba87670164779439b887210342bc8bdb25363cda1cac03b27910e4e136861520dd06b633d868303590cf62c285e70a020cf21c8d1110cfa3bea1c5c2f11bcd0e261108a01248d0e16140857a870715ac812433d867a3b121b6c3e71fc60f921acc17d0aa50d1e38c87cc867b35ec3e0432d824e12aa0cdc12703350c662d288f904dd0c3635284f485f7190482642f98b26165c11a42f586ae16b212ec4b304b90bae02d8c2484ab095451c8c8285c7418486142d1852240c2163c4f5020a13ba161c13d036d09be1448298834f0b34167826f034d0b066d18d5502b2306a0add0470c360bc40ad42b98516208215ac43108c90ace02183430f1e026a157c1f90fda1d849c785a4854713f48dc429f89b64b2213ed27d16460cf45ab427b89b6210a13cc683051e0a3491f4275a3f21674768801f025109ce9728571120509a61ab85b484c3179c667421d8312063c0e2854c8433086410e89f684bb016c8d1836e84ab025451c8d4b0482356a11dd031072d08c6017803324620d941b7422794fe29dc1a08a78843b27cc10c833b13d1086666e89f2842b250c090811f1521084e31b91288423110c2004203887243120fdc0250862217a0f6cfa9113907ae3048d7d05d5077e2d690130b1e46aa0e7c1072579028e0758053014506de08f82d702f21c5446441ada0620e6a0c2c637208d05c60b885e50bda27a20b8c9eb0be628aa007c00f175e05c42fa85ef175905c65d78bb10b3e2ebc5d9416f87fe187206bc04301ae065437c818082731b4409c86b282d718dc36341638c6a475209cc68f027244a456a415b84520baa0a0ce211c160b9c6c6413b871e454209cc1390c721f5209cc68b172104460908125127d03860708967023e2a2a070c121024a24f2060c4210182146c2908b628193146c9bd4023804632e4654823b1969031e4c4811f15590316031806719b503062108b87084214545b440b78372)) (q (ReplayFast.packedGroup 6 0x12ac27642e9894a27ba007c9e1139e003c10689e505d2269488289e685d32aec28a8948801f0dcc00b800f099e0ba427f83f50b76144c47384a88b77005c27f83f511c612a61398477050219aa174c2e9102a12a44f485410da2292c2dd8a7c8b9b1b4455d44a99692293c542863b03f212a22e1cb3b26c62aea2ddc1f9024e3bbc3e087c50fe21da414c829b0cea475a2d1c2f11ea9150636889588a7f18dc33144cf9066089c2528b3515f21a5c2e18a828953184413744a58da6279a1f5c6d3157504c6114861a804f3a842f1400f8262003c5888b0f004e083455b40279626441453b400f93c204c4007854107d612944f28341004e12a41068abe8953005c472848909524bc45a543eb96622bcc5a2848907da168c2ab853f0fa21efc1f58589099e250489e8abc87d72d0c1f58fc88b47446c8868b43157a133e2c484ce8a831a5c31b816b23a60c66202826b10920c6499744cf85161a4c408902710124902254c58505161a4c8f08c8c894b2bbc0138af6880b1874317811c826304c458d86d11625096631c869f0b264d1427b85e2840f048c08a86628263003c1b48815050a04c434f8639223633ac89482ff04b2101417483732236155c24484a516a60fb429f87d31016081a252c489068233ac17f911b0aae18e4894823713da0fb42c3853f1c1e1f441158a3f05cb0a2c347881084b3164c9a2935909ee0964200413182620ba215dc6d1165d04c614282e506e6122415d8b53169e161c09884a50c4616ec8948ac3149e0a2c8c29106894b161c1f689412542155c404910d15860a2c34988108263161c2448341221e04c43f586890d461b741458ac285770bec24484a524be04c428086a30d420aec59444a58da22cf2172c2e506e72c943688b1e85cb084c1a0848905ca2d3c561858505161a4c3c28f1e85cb084c17282fb8bce27aa172c48905761b4459d42bb868216143458f1f0da20a2c55d4259806647a2103d107149d062e00b86370cc6048c64e890b0c32404433d816a822b005c351913720221b12007c00f16321b4c589400f906e0b9400781151066009e1f6834109121f3c27d80270f821eec4058edd2542494c29f4115822a2d443698b3c801f1ff49c3811506d2003c34f87e103162cd45a8873502630fb41a0813083171fb408a87e1031617c49be418b8682062c1f6910f06e6195c849418b8d9e2d4a098c6e524760dca007c00f02621f841a0818b166a2d445aa8b4d0912466436d418b8fda188424483410b46081c6c88259032235aa098caf715e62bbc57c8af507da0d043128372822b277c4f0883705ca0d0409882bb03161a5c0c8817d09121f3c27d80270f763b742a0855723a645f432392c3006204541cc84f90a5d0b965a386d31671062e34b935b0b26062c0e282e4857704c415d86410b261a7c36286c70396062c172d0b70d0d0aee3fe93870262003c0c883690fc20d046b582bb06822cd45a6825910d10aee0c883411ad618841a085a30fda09663f987c30912009c0ab84a8826304c418c82fb13be278409882e50576121412c89ef06821f3c27d863309490cde017926685772bcc15d8aec85cb0b949b284f705f50b963fe82e5270d0c6633e83350e2a405a172c131001e205424283690fc20d046c88207840e2d545a682e50d16161471d8f1f05fa0a2c56042bb86822bbc57c8af524f6168a12ccb310d2e1732113c2070f1e2d52103c6d30d9e2d02098c22709ee09649138401066e081c0988aeb16322c3c58a8b170bca16145238a7712aa07e40938318840f1a5c3438641235e0aec7744131a44e1004010803302622c745768a491642255c0538a79040e025c0bf889a82630fa40988b31166a2ccc94b85a30fe61eb440c8b2e82630fa409883410df62d343e784fb004e1f043f884cf10d11bee1a087cf09f6009c3e087f10f56168c37d8b3a8263489c2008021006229344ad8d250262029c39242598ffa089c27b936504b10ba659786d1166d0a165a4827d8da22ce212cc22709ee1fdc9c38285001e0da4244825915f22d545a68b4704fa1a2c2c28d911c220ba478f4259801e0da43f083411b22096440a46218d9e2d3a142c6150c2e4e1c00784890c422d545a68b4704fa0cf42c2868b16563c7c14291b08c43003c1b487e1068236447228e551ce237f42e28af504b305fc40942278f9a403c12c862116222bac58c8b0f148e2c5458b85e50b0a209c11381f9024a0c62310c621106f2cd4415c6d3165d18868078621105620ce59186d3163d20ae1a089ef104f1f3c27d80270c671f043f885a30da62cea310c69715e62c842e6ca7f0b8704942e643eb94fe13ec8f342598f9a1ff480783690fee003c3f093870c0212241a08e110fce364472483eb102a0b9c1748e3b0d86188472a85830b32096478f92b91c8a170c319932c902b2bec3ffc6d115e11f363e687ff0d2e3ba487a864904651ffe3fe87cd0fee209c0078369102a1f843ff8aed149205fc04b8d911b2632542068f2f1b291ffe24483411c7636440bf87ff05c9209e34f915c902b0da400787e1270e12241a08e3b1b22204c1724633a3d618ca172caf916aa2d34172868b2719204e36789608fff1b3c57d47fd96361b3c58c47f7966a1fb63678b368fcf394c724853d1b211f865a486cf168d1f7e5428a791502089c53f833d14f5) (ReplayFast.packedGroup 6 0xde38685ef109217fc50183f50e8204ac18180d101a6084c25284bf0d564b1c43492312122496495d803700b6014429b81251a622f5c69583b503d921a638685ef10c70fd43a0812b0606217e3f9833d0cd52126252870d0bde0fd41098741060616d42d6858f108242441cc868114061a8c355812b258e40b42b388110a6e209462581250766277c3688d31165e0fb459e484182561fcc335896f08550c0e181863f226d20f61a9883c907f0d842d6470d8d9e04ac03a877a8c3f146c2908b728bef187c45945eb936217ac4da4283819602e4141436d8a620db223fc0bb019e11fa2f7c5ef0d5637fc4f745ef8bee17bc518461d8e1a1872174c58b0d4e04ac91b836706a64834174483d8b160d9c174472f8a3a1cba2a0d2d5025616b4340867b0a81187e354858d20261a1c1af861f1ece4d54227861a90771b4449348398442495c8fd483795fe141c58048338d76198a413d18700aa4c8c21248258d524b7240cc5ad200616ba3f7c6d10fdd1ffe09587ff0b5a017428a880f05a51ffe34187fe902b04ac409c5b50b5e0d9c32b47fd8d061ff2408c2f7259616d2407c74503fd20162da85ad0d0619ec3ffc59105a6495c500866486cb16d41a883648ffb14cc2d747f78fe619aa2eec58f0bb91fce23b846f01a11fbe2f78a228fdb16244a047eb8a1e471c5b242078c6e081a252c4a50f531ea492847cd97d211343a647a98da24a021e9c27526710bee1e982fb07a627a23a6c491179a041c2a94749a0964e92389c6d10e751b6e4ca89aa894b4d8c2524635860a0c0c316463189221a1a174c2e90ce918b6238847901a118764fd850713fd173618180d087cb0f948d98e9086e70dcc33145c3a69212da2a0c3b309750c662488318898f1b445d14455a21a115489444a585da17c43bd449d8da2260220bc5210a1e2e1200bc145002d10163f58f56863347cc7ef42ed8d9e18c20f5c2f103d50b3e08282ce8547121c09384c7094d009e7788ff2801f009c106800e84fb18b491e400f804e003c42a89e704fa247a0b5c16b05fe0c0431b818506121b6a13ec9bb134a096616189e284930b4c15b82cc848f18dc18c816a844f15b48be81c317d1009e13e8b4911ce089c0078afb1682293c4b08a850e26009c1238b530b0e1d4415185a4848f258457d88e70c6e084c0b78ac3166e05fc0c28273165a1564246840505e20bb20c2c2811dd5009e57d828912c2293c58d8097048e2d4c31b8185166e124424e8027169e16148fa874d0f524554124822904ee187433383e9082d06161098ac315f614e40c242478512025c2c3822b048e12943a482ef100a05f40bf860d166e0fa4880418584b206145a78b2d0b0a1a4c2ac848d1db112962c387730eea1fbc3a7880b0b4e4554208860c880b33ac5a7858505161a542468ed9094a155c3c18b5284fb09f41138405053a084c2a086d115e2292c2e18a7d167a16142f381f90ea21692202c5cd04fa089c00787ff0da210121acc3e906b110165258b2f0eb22aec53e863503f2124416c817d24e210145e285531012009c1f487cd1679173613e82270ffe173414e82132252188c2a0817f0da2292c2e18a7d167a161414490568b9b1ffc13e82270a8205fc2e686d10c6b0a2c5258a7d05b207e42028ced1e8d10165258b3b0c6a29f20c2c6370d42123c0c286c5265e1012013c6370d3e164c01393448cf307e416c8260894b161c11584a48a130a1c13044a5a30619e21f5c6a10ace1b22113c3eb001e089c252895f167e2a0c161885516550b0e0e8850905850fae1f58227041a2b021f5c227041a0faa3f5c17f24891f8699e86c68fbf1fac402926e8cb7190432d47cd8456243a32dc8ef072e4d9202fc05f0cb6367c0b08d3c8cb7017c5fe43118622196a00cc69505ae00623e0c7c10f9a103c2068cba8f9b388c2098cbc8f8332fc71884111c491eb617e8c9b0bc91e76364921d0d8d1c4e3898a848e4b0a4411d471383f2293a139c3f504e5005e00b871285e7005c17943b3802e0eca32dc0170cb509e600b82788463005c11846fb802e2f82139c01704e51b9600b8f348dbb005c7ba46db802e350233ac0172431195e00b90708c77005c64f4633802e4d2a317c01726dd188600b92d08c23005c8a745e5802e4b922f1c01725d516ee00b89028b33005c9734551802e445228ac0171f490d9600b83648957005c7b444a9802e437a24cc01720c50ffe00b905086e7005c808433d802e3b4a068c01701a100d600b803485d3005c73742a380ea1e12057c5990931003e00782e9015e0a1619e87c8815f0dcc00782e9067a003c17482a302de273c14283ff165a2d045a98961150a049c85287c10f761f143a7876f0ed202bc52743ff8da22c9c59e8a7d090e1a342c3828927122094135c7c310b905be31b83ff02de3ddc424867b04d605aa151c37305d2003c151833d8ace446c25442a38a2a0ba44e784ff050a0a8c14e82fd19d61f7c14484ab0da2203c593833d0b8514561b482e9001e18dc22984ff0a5a0a1426785510da22c6c3ce8a4f0a2a25822a8cb13101e25645258515812e3312267cf2f014a03b433342a3899e2cb45a982a31586121c2c387c305161a5441244cf8da2203c5938b3d15764854243858705163232151cb1b165a0a8c5a044ab96362cb45a789610d2216142a844a98d42))) (q (q (ReplayFast.packedGroup 6 0x1df449a495f8d9e26724adc9f90da227d24a0c94106dd24ae3688a6292233dac36448ef91de28d22bdc53d18a10f266de83af1b750efe2bd816519c50ef61df891107920ef41e18c3e920f312c48391651255256641d8930878b2f045dd83a91922000c1e2819519dd0f1667f83a91a010efe48883c5077e0edc62b43c5988a0f147274957938a1b444e6451f8a46147c514491192ae24441dc83bb18b1244662983c11cc11e2e5aa8b1b08ba2d02356d30517e516ce2c885b28b832fcc1528c2289e7256460d416182c213ca0bbc6cf0d59058670b891082bf057c6fa81611aa9057e0bb815f1aad16fe3c5870301aa32fa2dec5bd0b7e170471745bd9bde16f46fd49599bde0ebc6f949579ca2392c1e38c4092ab1b444cb494993ce1b444f849438d9e1b445d34941864e206a49ec0bb0196075a49aca370da628a23ffca690da6299a21bc7ff086d24ae4838d289223147c2868b8692170d8423d46558caa39a470e86591cc11e663cc8c311c660ebc7164903a15243748e94843a626210c36448ef93f20fb450f445988b22d82133c2670c9d239e7178dfb0b8238da472cbb50da62ea2471cead23211cbe8cc872f1645238632b8515222d237e2bf83611b9246ac02a80a1017a03bc2048ec68e73423c39c908c91b34c8c21148cd8b124c0a1a7c4970d420d3a461c17f1dbd112e33f8f7308961b1a45fc36121191e16248929517d11c2e14986710d65112622490c88bbb162c2ee42fb85f61e12073c0e70e1517fe2ff92a2846300ac118400588660012452c0e51149228607288a0917b0b5c46c44b183860632195c32b09611126350844886a3163c1a846d789264a42127c24f1e550e2603086d684c7098c1c441fb875e07ea118c01f0461038e07193ea802706ac009400583560012452c431201522860d5934e8c434e7c310489b9c4e38b41d18e32906f146c41b47cd9c7a30e41d48e3a8e9b1d3420180cd02661f32397c6ab0e5d1ce61aa85348cab1ce432a48978a4247da42ec28b26e51ab616d89ca8a0f141c3568ac88a0f144c2838ac682871b3c0a145e7973a179c5d1449d8d9e12723bdc12710b9050e0a1877a9127111c971488f8d1a1a3c567488d850e2aca445c24f110d1ea61aa842a8e1b1a3c3458ae28d5b140456645cf8b12415a252c56d20d9050e38684a502861ea22dccbc10b8233a46448c111af115c62b885bb208d12963d4870d070a4e8c052812b04e61ab4445870d0f524e8c1b6803726da1aac29880c1006e04b4170883b1a3a33046fa8933128a173c0cb85bf0b721294145905691171ab4095870d070a09cc1b686d1160e25f4551888596e209ac5c047a986da1ea241ec68b1079220616e82db134110fe073843e90ef016401a48738a3625a2434c50f1605217e368894a871b0e342b9413b8d4a04ea252c91b134226fc25289bc908349542f1483d8d1a1a3c56847ef824e3622386c70d0fde20a636889e6902b1d34847480f845605fc48847ff90522f2c61d83b918911e666158c2d076a38a22a0c22b012e32c2299c22b195d129604b812700050db6095807484d74bbc093826b0ecd0ba608293d8806f12941b6803702870454830835b0a8104561ad85b4806f1294351803706da04542f7858b02564b542d6920b043620f208ac143094a0db435190610a66203c252836d25aa00dc08a863d025601d435182fd221a1ffc0e48572828712941b6803705d217bc40a86ab0b5e1a0c2c8811524ae1e640a181050c7a14d484788198ae64432407c6310b56150224fc6bb20461b121a8c3510b5911fe0f08ff70c8e10021b6c2fd06d90f968308f0903fe127c0f4436d88fe00dc1b683e50256418478481ff0a2a078c36cc6a30db244321f2c3e50bde00dc010805d009e3f4c01b86ab0a6111fe252836d006e11fc351910d20c207fc299821b0db111fe252858b257d0db617e84a507ca203c2f786ab006e16d41af88b304d21a8c22a87e101763a4423f836c901f416425248058b164544193920a87cb12941f2881900ba20140958279022a18f440785f69033129408a863d025601d42d686830b2220e42fb8804822b04ac33181150cc920161f284a5006e0c0c09580750d460bf48868805210607a441c88411e122062420c68310812016095880500ba0d4428a880f1083418436c4805900a072442043e5894a16bc1f284a5247204ac03a86830b2220e42fbc3030d460e1417e910d01a217ae0e482d287cb129401b812b00ea16bc2c888390d0616d418186a308aa0bf488682d30db2050c42f8ec2806f00dc1f285f70bd5212635187e1110a1b1a1f2c87307c917de42483e587ca00dc95843e5806e04ac03a921e806f129401b888106ae04ac1af834d0a2a17dc43b88690d460bf4886888b0fc213a426d80bb08fe0f92445c6a305fa411c3f0888584e20b4a440c87710d200dc25290130d460bf488690470fc202ec13885b510f60b4c27484db1f0a0f8a43dc6830b5921de01b887382561d041fa8303070a0342434c03710931a8c252812b0b160e3c9599151043612ac84b40378e1a129409585ef006e4b5442483670a2a445c2c88657107205143cc4849894a1c342f78037091e1a8c2da85ad03d21a0c41c8799028a21223ccc6a30f3121262528037091e1a8c38685ef0b6a4b5409583b3210a0bf48868f6b0ffd) (ReplayFast.packedGroup 6 0x4c944df4261a726058e64d81630be2098415cc92b03f21b4403a850884c3326c3c7859f0a0e1a3c33c82610c6e0614139871114a219c43598a41057220ba130c2870d1e326c15781f90da220bc13086b30c6e06141398075110a20da33cc16f0f1d141e64d878f0c6e061413985070ce226722f8cc9b0f1e26cc9ca868f0c6e061413987110da22a345398a970f4a2a8a0b1c5f110be0a1c0b1893903f21aba0b1c5f110be0a1c347878f0da225a449b89510cf207e40b191db0dbd1f7e3c38fae8f1f167c33a47518ea222ea38fc28911191abe6cc86d112fd19d6100818a8be31b4449f44938b2619d20c5c08f24a21df40c593630925062e047818b092627a436885f1124e265c4ea8751144a084c3be45f18e76429c51145e78066050a153c6af0d9e4e6c532878f1745082e36885f1006e050c2f38aa514ca2b7c34f871f0c8207e434782d9050e472410586c7054e1d7a3d3c6cf16121f540bb86de8cf3252c4be8679126d124e44086e48897250c47241f183e2112a0eec49303b91d563aa8efa84fb113413e474b81ca1e9a36cc2fd0db105ae64e816a81af069406b46e5811e062c3a5427f8d1e4e520c5c6ab006e050c0198c2f0fbe19042c993250c3500ce0c581230c6e09fc14086630dca0c043c1856d0065145e28b86708e971d2c412877d04264d8c4f4895503f21b444ea828924da09845d0483b845629ca412c77d0e9627a440a895503f249b43688261144a1c44511450995ba14245d04815850e0a244dc47e185c20c6a3d2c28b0b0a14023c7c1f90a111d2e04792508a0314042438bbc8e23327403a45a98a42260226cc8f90b51099e07a8d96847f0a4489641a7828a069a06dc0db0e21074e0a98d42811f074c17e808f022a08fc04786ab01820e341c2812b04e508fe82c808f1166074c4e7912908aa08fc35582670c9e24f418d82d5065b1b3c368849d234e19c4552423f88aa443435185af070a0cb492383030d0620e411a82d3047e136c0e4911e811f41640e9808f09f61aac28c85c31c2d098e2478353104a08de1b3835311c1023e82c823703a60bf42d782630626023a11fc12d1c2a37846648d39047e24ca164c9e5211908de82c874b1166074c355823705fa1a8c8868455063609f40df893d0fc213642b985c309b6421c164828d044108de45981d3139e08dc17e86a322521f8405d826d014a008c4af423783a61d2c45986ab107608dc18182fd0d46443418a84d90f1e14d44b980a5135d1e3e0e9859f091e170c15b84db05a61a0c14785b10f4a04a41a988470a2908de11b8e732589170e24790810b861e3a26cc491102a41b45e6853509b61364017828f13b120ee8c691fe8f1f47e441281288eff4aac9ec82c88e9704b435585371166273c2da82311c3a34e47818239194e24ca28fca3b10ba29ca289c6cf0f1d09161c2827283a7220412281d312e90cb61c2905d0b690916196851303a6147c3be86ab15720e1412285068ce3049c338432d8e96147c82c89cf065a0ce42da4671a206464c359432d865a20bc35986710d161fbc4a6432d8f7a0cb448d474ba72a147e4f4868f139e146c359882f0ec24c3c41d450b8b12220a0e9c1151102074a122c8cb04e5074e12281d30efa0a0436889e710fe09cc2858a0a848b25544e7877d20b21dfc359882f0e96074c13b86d1124e27d404b82450452133c512822b13a9133e31b81e083a722043be90590efe1aac4f486d1132e279c49389c513ea025c4f982e10a3e33046e981d31ce6133a4f9c9cf09f61acc4178761117927a636889ac93cb47e43a6478f8a461e3a28ec9e50a3a48aa4f2ca970a1629f24efc1c501a11cbe367872e93b320e416949cf9166050a4e0c0b92491219e21b83e1001d211e4238866937f164c32092a68e431a8c917872105a5158e78b8562937b1a8c06583050fc1266e4cd8a5a839718e40e545d9a73e17622e6c3050b99158e3998562935f32cc36649738172485a488c6a312220b4a2e0c5c118711f7e38f8bf08c8f1f7c45d45d98c92191c068422d8d3e190411686c726b24da21c6c6cf0c3d0ae652a8a5314ae47bc15c41cb8d3e446491a86c70bb2072c1c6496785fe4bca439c52110e525964b98965091a259a434c52110d126863678b088a1f1484287499d8da22b224bac6d113fd1d6e3ad8b0a92e7122424389728a1f143c4ba48df91be2b4c3488ae691bf1a4c34a8b8a917f22fc46f447188e211e41cf8f9107c5266e290850f14b1230e50f8a071262230c4ee499993121b4c4c14995a026050a4c0c50f170517261f98ec0859b125c8d8424796fa42945ca411d8d460b349ec86c88237046c2e440338316091c019867b023925c65e083b51775063680c818c841339cc10486c68f9b052c06085311a091c8624d84e3031b3c6c36440a1831a070c7494091864633e460081531a7d00ee8d580530122028421180bd233d009601d80248e3b0a2c76d46ad8d6234222c0c01b005a024c05a92df0b0211cc1b740338c6e048c33192cf00660842123c637048e1b1215cc58505710efe23987a884ab09540a98bbe876f0efc3568bd887571f341d58c33076a38e21d5c3c1074e30d21d2c3b71c820e9472783ab1c890ede38e87211c960eb472143a5876e0e9472c478b9cd61e2a4b7c6a10c8e4a124b6c6d3172925064a083bc92c3)) (q (ReplayFast.packedGroup 6 0x10cc15880d3017a02ec05a80011b4603c42788c1b1bd200e403b86f10f720f0e9e78df881b7306c01c80f91be610cc158840f2245002e7608de48003021407c8df31bee10cc15880bb078612fc220878700260184000800b183603cc6f484d31be2103c06d83f1048208f43008dc520de3792269c06118363a8499183d50d1e37e435e80371209110615880f91be6034c05e87af08c6104c2078ded1be2417c7508df5079e05cc60d43c39bee06ac04280f91be610cc15880d310f21fa493c87af0a72118c205840f08810ac607c8df3056237d41e18df8858b34440838df085630e8407c8df3017a0ac46fc83c70772306c6f680f301d203c4193905f22b637a46558da3073212fc26f84d31bee197c2bc81ab1aaa018c27982531bf60b1481b44f381f237cc219808501a6119c93c840b081e14e4220c4f71be10b161268de50c821102158c3a101f237cc2798def07464b2c6f64107832a361c0838d5e83e70d0c6aa40f981ea306c03080ef195600e404280f91b4603ec6f480b9016a05cc16081650f1637d46888343020a12fc26f84db1bde10f46fb81ab10320ac43738f490f22038c06c9009070237ac6f28ded063a0b140f9805b0069206607a8c1b01f2368c0b98df5058202e40b28d110686137c082880d86623bb2174c2c102ca136c1748d10900b3d248278df88f4f33dc6aa47a5868634423c7cc1d1a211e2e6d18c1b058205947918d108eff00bc0918a6c8ee709cc297475d9246047c4d445a3823e22f40e885a28837106c23d450d90a2048c2cb44cd8a1a13322a5c54b1f591046190841104064a1c04d46ad8d021a0c08b4331896604ba12ac25506621ab23a8c01f20350f261e48751076a0eb460447519b6e0f1c60346298c520fc2232c65308c91c969528a2e8e3f14d483c85308e3b1b9447746218da627ba2a8c02f05ae26ea227c11f03a24ba2226c22b101a3d5a1e4c3c91819051e0a48551028d0ade86d8664855b0ab43c18637089a404c3318665227215b431042ada336100c91e844f0d9509c613882b71e9e0ab43ae471181e60c6a127c1db049e4e2a358c4df02951abe01b81228d4f20cc1f043bd877a40a448346798cf20e9c1e08c06871f1c941cb42c7871e1a9416344e789ce13840f4469d88263a1410b40d981b2193215ac3a305691a3e0a5814d003a3202346c1bd037e45f233ccdb1076a3012319c6610c65191e89691bc8c570ef4951881a8c3714bc48345fb938a04f450545939a0630240a98d448adf24b448e8925122e24846ae891a859f47e40948515059d135685490dd0d890a3e1478ed6898315fc047427584ea1a1a21ecdef087a37da017c02f041a218416e889080470bec01143f78ade36f46e186591b51086e2958ef4834f1a042c786a90a2a069c01a40178276086c1c7928d2366005c2554351851e0fda017c3510c0600ba1a8c6d1005f164c0178245098109be8308f7880d311cc8ca835704d20bd41a890610d0219ec32b8069104d00be26084d504de0b5451786a322520bf4886802f0efe495c84b905920c212aa260c4c11052130426a89f0898313042fd860385ba26b22fdc6d10983130426a8a288a0b1a9c84b9059100a01747f444c18c06130430184d50a0a281c28885fb146e01d451986a307060e84509852d073a0dfc2cb812d1a5514162fd84d5146e0c0c351838309224cdc26084d5133e27742fd8a3704de28bc2678a35045601d451983a114260e74282837f0a6a384a301c4d5136e13542fd8a37133e287c03a8a332252084c31189dd126222a451a45fb8da613543678a288beb1a343458b80835b06b495185ac85e716b42d7805d05e50d660f1835889371a9c24d45a39daa068227ec17d0b450a8e27e82a28be34e64556426f89da13544db84d50b2613b44cf893103f2047c89482130c4628d44ee858704562034137459389aa13b449a44d58d3a4732198c0030d62090468a42c589aa0b1208ed1f9066100be017828d023914860398ed10291147e8fc86d68a13115440c450783f21d4222cc78b175611645aa4501a01a003a276c2dd13d1126e8ec810522f10fde24d85fa86df0b744d842f985f22ee45654359a4ae280433342e5803600b41b792de85733c04315909e854f15ac1fb427f8f5a1b1a130c5371281090e28d8521151908a610086e482472204091420b995a171466341238f1e048c0a185f50b3e003c105816b8c6e4752091c123045209fc64d812302d6161c3c7939504864e4c3688a3b127e29cc3ac82a7153609840bf877320ae0b94311848d030a09cc54b42a784861b4424882a7105e1acc27d909b09da1472153c771100e147c1ac890e84871b4441d8a3a82d7048c0b5822992aa49b43688aae82d7048c64d85870f1e167c9ca868f27261b4451d8a8d14e608ac3ac8501152e09cc0c2862302c71cec32341238246058c4a1878f12be07e436786d127361e9c584871f23ba0a9c3af85930c821dbc7bb815b0459058e9c9812382c6326c28382b90f1e05ac31b867d0cf61a2430c861b0452048c331841b096a12ec27d81190da2180c5214123848609dc09145078f1e058c4d9816f02d618dc33e867b0d121a8430d822907e608cc00f802f23521474359882f0ee21b44130c93f14d629cc38e8a9a82c7058c13086ab12861b3c368849d234e19c41538b6726d6) (ReplayFast.packedGroup 6 0x10c415883c281b7073403b40d981a602e460e809b08320b1206bc00101d203ac03b40b389b605646aa40779b460ba460d404980020ac407c8df322b6135c6f68df900ee32ac07480ed183637a4827865f0dde01244008df1264616dc2fc86af0bf901de05e80011bf2456c6f684d7056203e46f980d3082601dc6f480f701e6368c60d80d901ae37ec05986bf24c1035e21a8464816737b407c8df3082602546fc8001017240dc2e880b3084a25cc77386410d8614e42a481430596361c5ac932b158a035c09f8d5481b3368c3d886f5072a1e3a059c54712e501de000915b1bda03e46f98413012a02f46fc84d7056209dc32f807707aa306c07e80791d2e012421a8df11bf64c8c2a3903680ef42a411d89ef0ba219a2000c0f91be602f405c80bb1bee10cc00085791b4603c424c80f7183632ac6f4807700f30ac407c8df301a637e41fc865f1f0501de00080111bde02e405d80bd01f237cc6fb85791b46126465585751bea102c20784131be237b48da905f09ba0f32008c0b9017602f407c8df31bee15e46d18499195603c460d803901ee37a415880111be201e422e80771bf6094c44380970cd224ba03cc0111be202e405d80bd01f237cc2bc8da3093232ac0788c1b01ee37a42198079048208f46e28de5072641bc6fd860104a619647a68fe70f6d01e605c80bb017a03e46f985791b46126465580f11836018e158878109621bda008c0f91be615e46d180f71bd202e405d80bd093232ac0788c1b08660ac4192840f00221cfc37b86f31e7e1e1c44e855907dd004607c8df3081e0ac405d8241047a37146f2906f0c020fc425887a0800337dc0008def002232ac0318da301e2001406d8df0800b03c460d8039000a03e46f984330562448c03bc0f71bd203c460d808500ce03e46f984330562034c05e80b9016a102c209807b12d637b46f2832922720934201860100ee1d0c7a087471e923d9489780130362355402e8d87021a051a03bc23d049a019c11790b303b2371436e84b101b206c40da8d87021a3552031c08500ce03e46f984330562034c0d580630e961e5403b8c1b01e600946f44063800a03e46f98433056201e460d80f31bd209346f280630f661ec479f879f0dea02cc6f88325081e227410183ef0996361c29c81911aa902ce07c8df30176185403d8bc720de371203dc40b08261be41948dec80f306ac07c8df308660ac406980bd00ee1ecc3ed84630816103c2098df11bda110489c407780e2073407c8df301723cfc0b982c102ca37d46888105068612fc20a8031866237b2002c06701f237cc21982b101a637ec0188de901ee03cc6d18c1b000a37c4192840f08c601ec3d987b100f21e7c31440059bf600c46f480f3183603dc6d18067056203e46f980b900ee02cc75587af0fb200141608165097e1e92059c0311bd203dc6d181ab01e6306c07c8df308660ac406980bd0c4e1a746f680790f661f6c2318561081614e489c4079856202e479f8387087612fc6aa81650f4901de6d18dfb010a03e46f982b10e96194c6fc4031810a019c07c8df308660ac4069825301ce1ebc3f480790dda06d46f587a71b0d00460008def1bee00446f880eb1b4603b46f480e91836019c07c8df31bee10cc15880d3006237b4781840b08c601ec3d882510f3e37ac96d93351b0d00c6219803d081a448a012c65f1bf1004e60d80251b8900460758da3035603b46f4806701f237cc21982b101a6004437386f11e921e443dc864d0026118c0738de5063a102c37c8dfa802303b46f480f91be610cc15880110785004e15880f91be603b46f480e71bf610cc0698463081625ac234865101d6368c0d580e9183602f405c8381104612fc26585b71aaa3b246f2842d0fba158429c833508021a1c01886a3029d00460758da301d2019c07c8df308660ac406987b30f5e3cfc03b80130dda00441608d87070212fc964407781da37a405e825104a609346f58dfb1bca185403b84030d8244b203bc0e9183603e40598df2800303e46f98df70866000403b8df1065e130c65580e901da306c6f48253049a018c6fd8de50f661be47a480b3883e02cc6f644c39bee03e46f9843309861bf43dc80631bd203dc0798da309a6306a261cdf7000201dc6f8832f016a130c60d80f301e237a46d18253049a37ec6f286f90c2a102c75c8bc7183a3714688934703ca21da261c0f91be610cc2618de901ee368c269c39502ca3442261c2b100c61ecc258cf4907f1110629c8560872b368c03880b9088101de07c8df3086602e403b87b30f623d243cf86f5072a37a407680f701e632ac6d18c1b081e3074688844182e60b046fa84df06850e5615880f91be60944129824d1bd637ec6f283951956103c5e38dc503ca12c46f6805d07f2306c07884410f1e368a258cbdb0a7214f42588d86888302f405a8327079e00d41cc8ea90b964ab21cacde501f237cc0748c1b1bf20e548b68dc480ef0ac407c8df301a6118c2078cab01da0f0c6f4400181f237cc6fb84330562000465580e901da03ac6f483c3183601846d180f91be610cc06987af0dda05cc1608d87228637d2031c2b101f20f0c6f9400181f237cc6fb84330562034c05e80850002355403181b50fd21c243d787e308c6102c209840f1bda37c427b85390abe12fc261905f1be9000607c8df31bee)))) (q (q (q (ReplayFast.packedGroup 6 0x37b401280311bde10f400880092096361a004cdf7035603740ca80088023032c12580730f2a12fc79f9008801305f46f58df700c200441198de509920022018c10509be052496480bf1b0e06542088df1065e4c8c1d985db1b8a07f404c8de4804b04141988ded00e20e8477683bb09be37cc8fc8fee802700146558071039a05cc6fa80771bee06ac0b28d110582041406e8f0b208a4c5c3588d87097e37bc21e8195101a00460188d871bd600e40428df700c210448048df11e7e4fa43ca8de504be33346fd400580e207340b280051a21002617380870aba060a002c0531d6e0b02000c0b50172000433f80051b46002465580e9183605943c58d1100a60b3a004c0091bee00146d180f91be615e421982b101a6004423187b50e5a22840098d11000a368c02480b9032a019a008c0f91be6104c0088dec802703e46f980091bee00146d1857908660ac4069803f0332004c6f680112516026a008c04901f237cc05e840b081e44e46f84005800202f405c80bb093203dc6558de9004a001437b80b9017602f424c8cab01e2306c01c804901f237cc06990410e7e02746f68df1081644e2002c05b1a2202e405d80bd093232ac0788c1b001237dc00082b11e7e054c0b68d551bea043c8b78047097e37bc008889d0009016e02480091bee073c6c381b10002016c0f380b9017602f424c8cab010a03c460d803901ee37a407c8df3001237dc21982b10b7e09341198de480b702e405d80bd093232ac04280f1183600e407b8de901f237cc0048df708660ac40698dc507f216fc12086e904a6093437a8dfb1bca1cfc04e807b1be1012600480010d0a153c00080b90f8d011e08784df22dd00160028df08027104c9458ff08013011c0098da3000202e40748cab00b600246f680f91be603a4655841301e637a41588ff10dfa1ee42108dfb0d8603cc009831a8013004c6d18049183601440748cab001237d403183db22b603cc00086830cfe0ac418d8df90bbe03b44ae4063832a06646c38d11096645ea02dc1950f8e361a004c0131b46002400086830cfe02e40ae80731aa9012603880478026002400086830cfe02e403982c08027002400086830cfe02e40788c1b002637b40398d5502be054c68884b31dce14c2012c241047a37146f281e70465004e05c80bb017a126465580f1183602d42548de900120004341867f00e635540a98d110026090475d8dc4802703e46f9841300c5002600980f11b4600246f784d709d237d40ae8d54801300246f680e91956010c07c8df3082612fc20a87930f3e1bd40374013897e00246f680f91be6306c0098def007a0c7c0fd401389ae13a40af400981f237cc00484311bde456c2748013004a03cc078831a802703e46f98009086237bc274915b1bea004c012c15f183500260048df509b6355478b80011836054c688810906610026004800109f6004c60d817302be05b46d182bd1f8a3442009c4fb000219fc34282b101f237cc07980f11bd2368c2be801309ea0c9c1e792b90b6e1b0c21f8dfa8027000433f8685057a043c27484ee801302f405d80b51bd6004c65580091b4603c42548c1b1bd209440128df5008e06bc6c3816d20863442023cc1b0072021415880d30e0500966f580b5017a02ec0048da3095237a41288013195603c460d8039010a0ac406984db1aaa06cc3814009839a00243888c1a802703a40758c1b1b4600260598024800301246fa80091836000465580eb02e6368a000c009183601246fa800101f237cc05c80131bda057c0b685031a2237bc27483428027016c05a80bd000202ec0238da30952002460d80491bea03e46f980b902be05b46888343020a13ac27484e31f320ecc0098dee80b7000407c8df30816103c2098df11bda0ca498d93330012306c0248df5016a057c0b68d1100b60194082859a80cb02e405a805b020a051a023c00918360124012c1731be900260248df500020ac407c8df301a602e407480f11956368c2be80091bda104c0128199032a34446c3810700ca37c429c842f0fbe2f6a012c0e9195603e46f980091bda104c0248df501e2368c2be80f31bd20ac40698ff10dfa1ee4012846a801300246f780f31bd2000415880f91be602f419383cf25720e5c2708df9206e197c056400981d232ac0788da3009237d400080f91be6034c05a80471bda0144004840b081e37c4194871526364ccc2a585391b0e06540d28079030203fc081879b1aaa13ac9ec40798afa1c6c39581d4801303e46f9843101e2368c0748cab009237d400082b1017222943d987b11e7e1e7c37a8c1d1a2201bc0048381097e13140f9406f81d232ac0788da3183a344406980b9013603640ca853900cf01946c3404781e2368c0748cab056203e46f98413008622943d98f3f0f1a234403780471aaa12845f68d108093000407c8df301a601246f780670862035c655807901e637a406d8ded0826039c6f58df90cbe0ad43d98f3f042e03b636185bc81cf03c46d180f31bd2021415880f91be6034c12881a9004a3e2206dcf1700f3035c65580f91be601246f78431000202f405d80b51836036c6d184a91bd2039c03c40139bd237140098f61178d039e06b8c1b19560ac4258800101f237cc05a80bd0176036c6d184a91bd21ecc073845d0cd63b9c3688a3681cf03e46f980491bde) (ReplayFast.packedGroup 6 0xcf490884a4812b11cc1eb82c880d3025429586d3146d0196292852b00ca28a43698b8d0ab212342f8806915d200bc5868989018e1012034c2c3131101960328069012b14ac51440699f7e0fa41df80950a4a14ac034806b1532168c4bb406ba40a3b32034cfbf0a7214ac03480d70c0229bc06c910c80d311cc29f853908e622247df85250a56019c034851f0e4a08042048e9f1d5a4634189806a81b3147c74f40658a5601940198a3481af26cc1098a6e8193047c4c140658a4a14ac0328b5d170e0fb424680d701922b8455380d90c4618e43038ba510161a4440f82891615036635191370d8a0bc42ab8b0b0512059c4c140c981922a9a06bc52b0b06161c83c8b9e81930a1c16b8695091a0fb493a90271042188c2ab876d07161b2a032c5250a56284c29580650ab2123454488650fa21f2c7668a6f22524d8c31187ed14650196064852b00ca254a03dc0bf0a12326a032c2890192156430085390a5601944b1807b1276219411587d10fa61d8c4058293121e07d408a8984819315640e8811f0a5627e443287d70e52068477c8097148902de83f808e816700bc09140ad88a2433a051c63d0b7615b431d407980f20f9204ec4912105026e0a88bea813305940e9408392e215ba03dc98712f20fb44b14079a57e16ba03bc2b703c101ce5198a1306fe27c2038c1e5230101be8e78067805e22044db82d71399019603282db12610196017891a80c7159c8be40618cce3ba40c2846f0bc9016e3358fb70b5a498c19986a6809f39e400240498d0216ac25d4047933e28d44ee8c17258226da021c2250d3e44d201fc713182d00c600d802b03fe005e00b8f6f04d2023c4488244802f3dbc134808f12690056095801500620f6c1ec803f008e22cc7b78083017602f417080170c9e44a2018c0470b69005602385b507b60d6c1af83cf07b20054017803f008e09a404788b31ede12fc1d085af20b2012432b91971f0e28cc082810d26363c1c3998083017602f42cb80430c9e00c46994015808e16d400a804706be01262d790590e8a069c11140158e6600fc0238269011e22cc7b7813b002a020c2da4015946602ec05e80f50c9e00544fc83cf236a1f0201fc0470b6a0d7c01f4047808e013c01fc3851d2100c60218031007e082c2078b610c4a2d7a023cf630276013c74880bb017a03d402390130c9e1a8436281ff09ce4adc1ef4047a0c2013c74880b50cae03d405e80bb1f723edc7b1813b1ede0f3c1ab835b069a12ac1ed81e703ca04bc166847f0c9e44a41708049002a2204023404994660dbc10a80c91a39011e51b83f702ea1952021c5b9126100fe38280311cba34ec1bc8cca802b005400040319c02399c2e28e58802b36e44734013817e07143568034801745c407187528013135c29a40058cd63a1c2d74001800a368c0188c1b0002004c0af4001802a32ac0188c1b01aa018404280091be600146d1800103ae39fc0d181bd037637dc6f58d5500160e841e883d71bde10f46f684cb063e0e0479f879504be09442648dfb1bd21984954400b8062306c0028da3000200246f981d7127a0054655925508160c5c6f4803f0f022f1c11e800b1b8900fe0028da30002075c0188c1b037635540a98d11062e37a409684b31bda201437b4031801237cc81d80051b4600c47a18d10807b04b4094810b096900c66fa80051b46055c74a8d54802b00146d1800103ae1ccc60d8061001237cc02b8ded000a368c0d181b9037e06f40dd8d871bee37ac6aa808702a6344418b80a31bd2102c20e80df04a237c419084390e02080a004c0090e6600146d1800103ae06ec6aa80091836054c7a88d10801300c400a8d55001237b460d815f02a61bfc6884031801237b40008082804b45f436486a10a6100560028da3002706ec00081d68023187c2b24009800200241d083bb0102306a004c009000a0c5c6d140098012306c6f48cab0962104c37b87a10f661e045e38421047a37146fd8de503ca0e4c13682351be218041d840099956104c021801300360074027804d1b8a34446fc85a1002200246f48bc70e621bdc00a93108013104c0218009004a37bc3c683d50692128c6fa4025800a368c37b8ff1032e02dc6c340098826010c0028da306ea0c7c38c83450b7a1e242cc87911bee105426584bf22de3552002c001000a306c0048d5502a23e44688401380023a42004cdf90012001460d8025002640ec6f94025800a306c0008df502d2205c688401381ca4b2425f81c122863c5c14f8def1bda37dc21e83a7082a15e479f87b3279e3aac2318de90ca610346fd84071be100260028c1b0002002468881691bea405478b8ded1b0e34447b58df700220f741ea8df31bde004c0a4814b038e46ea009c193097e10543cb872d1141004600080808013001460d8001102d00160e6807102ca05cc1608d111bea041403b8df7000a002426f86b102924b2424d80cd1b0e3f8c991839d1bda37c41e8853d073637ca004c071039a05cc6fa80771bee059468882c1020a03746f780091b0e04b425084b317d237b4776803d063e04a48fc80531956065420882b3082637c420582111be5002603881cd02ca3444160810503820622002c071039a05cc6fa80771bee06ac0b28d110582041406e80610d0a19fc34180051956021401c8013053a0af41468deb0662)) (q (ReplayFast.packedGroup 6 0x2f1400b9044810b24f41ff406b80d61b4443e406b80de059c0b0806b11fe22d442d844f11b901ae0b6812102e61f3c037806b010a14ac2948168810b022c043806b0a86155c2a286770cde19cc2428e6d010a0224886816310ad02262ab87cf01160224293869b1fa244348be88d30c462304178915f0a761dd43b6880b0552183c09a88f109f225bc32080af073101ae04387d70e521de4071915f0f9e01ac46a852710a501ae045806b02c905ce3e780870116229c293852b1156228c24685591ebe01ac3e888990f960b7c2668ca50c1504863e784fb20ea05cc090884a82e7022c043906b0fa21efc427416d8f9e22b4037816d11ea149c476812511ae41f48af416d915a083446382c310b105a6043808b20d639b4475416782c2021c045890911f6059c47b848d135a15143eb89d50ef2457a0b3c7cf09f6149c4d689ff024a41d20b1c5a311890586043808510fa058445a88dd22be1dd43bb874f0f561c9c42d8915033e23cc08c908d112a0ce404580850112455448691c506c223a20b0c1611096021c042808903a20674391876f113e0bbc145820d113105860b1816102cb083445c4161908a021c0b04163908a02142d1416191b6038a059c6d10023048c2cf80b3135a00dc0fc82af105e057c008821300b60804372851b0a4614044ff40118d9e1aac1008011082e148c9d086e482bf00dc01786b30e1619b4645415d89f6170c0b04115822a26b208dc11b0b25051609182ec82130a4c4d640ed90c60fd4351815f02c6059490880ed01f7159c3a4930681db218c00b812b02c60594084816701f603bc0b4808f01ea0ce403a802f0cca16bc76780ed041a1c740ae88c281db215411b80ed133e0514259825482d301747849061046e0daa0b3c66b02560fd43a0833c82cb0fd422991392601058e095874107ea0cf4095830300ea05940b1866a82cb088487885b282c7005c095815f021203d4351887b05fa46ec16984db120e01020afc12b00ea0fd400b85ff0732163c2d640318b16072a00bc031002b0bf400a83850ae100560af858d0b1e162c34180172252443442487a309b600541f1415f802e16b2074d2251359005e074801682bb146406080e90a32005c06040e986be0d3428a86a90b560bcc34381e305fa03a20abc12316dd054e39d81d1116104f625e804d0079006609e82870586232450a875f091a1dac00c92431bcd04f609e89ab135a0744766834702f1052e1618996829316ec774414789b2499209fc6d3142904de07289d4825f427c02982b882531b4c5cc411d823a0e5a054c9a71365016e094861d09f6385c44b810306b61b3c20b90790152425c2c7847100b504a62d486ab0286143c910899b0a0e21a208acf5713a900ee28f803a81230edc048865d00c5043e02e8fde821b1b4c4d6410ba44e100a084c3f50e820c0c06841078da2275201ec03d0979040e309808e81ff1b4c4ff40fd8eba0484092891881ab121c76285890f8649fa034c67900d1018e07e89cb01aa24bc03189b5144e04b41618855142103f63be80fc80c70354106877d146e018c4e59273142226d451382c3125d018e03180d58efa28da031c063140a24bc4ed80d51ede284206ac9b5024e289c85288cf0f8a00bc3b488bd1395018e50289b5144e018c508892f024e42943e2876913b6473c9774063944e018c0e8892e80c7035450289b5024a27bc51380ff1d5a46440818a1d00c6159c1878d1f0aee346a081c9b5125e066c4ed40ff81aa03fc49740d5805e03544e540ff936a28140928a270a2233ec16f89cb1a0e0a1c45e8d890ece0f0438b40fd841a28da006c00d0cb503e641e88de81ef4e4c556400d8c860032076c35b04c503a6342872081cf18140c740e5824e12240bf8405116e351a071c11f2405035616b89b4808325243e789491dce13ec00789a50aa2247c4f380e5129221ac16f80e71376038c45988bd0b460b0c4f581d1023e27b43af87670082278c0db858920ee1b8c293813702f6278406a848b071207dc4c840e5923e07d44d280e513ce039e16a80e7137647743b386e30eca202c3fc800f1292038c4f586930b3e1aac43686d313de1f3c317863709f6188c4f68589023e07442d182c30c0e05ec401803901aa07b42e340e785be2522072c949134a247c85186b91376279c34d825881c7279c43680750c41037e16f8efe80ef01dc45940dd8a2e27fa06dc1531ae5025604a82688157036c05593930c6e133c83d80dd02de0fcc76088b281bb023c8b682ac81571b3c55280e3028626cc301893f01be2a8c34586ab14764e8c06e882f0d6613ec055851c81bb201c3b885890d16275406e875904560bbc410860d02fa05fc24283e90aa62a6a071ca3b1366180c49f80df15461aac543808f2396025c07180dd05c1038e4ea925b0a65037e91188af00e9036e55080db024503764ea9393147644a4311868b006e00bc10989b304561624304880910621acc12192210a4633c453e40db93aa00dc2cf91290c4628ec9c98213136608ac0b140af852202ba06cc87119ca4b3206bc9a1041a2c2a04fc02f045102561ab919508e6016a034cdbb1b6a0ea460640658a56019450f8069012a05bc0194095812a14ac248884d0a4a01d406b83bf0e723c447968133013e04a40c28be902121afc9d1827481af213416492390cd6) (ReplayFast.packedGroup 6 0x82464d8273017602e41c282810bfe19ac3fb920101de3e3c8158ec325da03ec02e8189011e010404586a101f608247738307031a020c1db4003805601ec0248029000a01dc2da85ad00e243fc8308f090d0219ec32b801300b2015400180bd00f201441d083bd073210dc23b92011f1e062407d83c51b063b9c183818d0add01f616c86de80a316d487f85ad0cf601e41c28040800716d487f85ad20c2195c02a867b1e1201dc001842b08ee014403cc01301a216ec33282650d8d0146009842b08ee18ec2b691aa800701242da8f090b5a19ec24f802b000a01e40208051019601dc2da80710b5a19ec00991ff21fe418432b80550d020164784802b00f6012401480050d4e11e4316863b0f5a02240df81c90ade19442cf8bbb0f9a0edc07e86ab1006000a028c0490b6a3c242d6867b093e43fc009802b000a014403c804108f2028c13f405180ee16b433d801323fe16d487f86810cd60484364855503860cf2015c0510b5a19ec015405180a239e475e866a805716d42d6868117bd00a6106802b0d4601ec3fe8029060a17ac8dd402980fa1a8c009830300520344076850509aa001403b82810a1219ac3fb88112402420c02089071d862f3203ec07b025609e491c85f680f71d14024883880570014076853080530124076802b005243fc41c85af0d061b62024cbc300e9004e31e809c800f046c1db83c9078e0eb404d8bd0800b01241b0835b000e19ec00985af1d0e099c0024013800e19ec2d7869f0d4601241b0807703ea1a841ad86970d120d9c0ff906100f6004c4f8871f0c55004e92a814f0ea2004a03dc14301c9004e29a82e100f9001e024836106ce0d6c03b800700260fd442a92130412116c0539207011e022a009c0770092001c1b08367014e0d4c1ad807b00ea004c3c28383027e412c10e8187067a1d3409c820920da044c3328d970cd616ac31f86c301ea0924027c2551316263448b814b1325004e0248367000e0d841ad804f00f6032c00982fd060202d405880a1240e16bc32b88430d5902c6140866b01ea0c0417e84b3200a0c1c05840b581a216ec04ec8930cc5004e024835b06c2013c003835306ce1b1c364863d12e615cc6cb81c91aee481c2d78591002612cc18980b080f7213403d404f809e02d4061884d0f5a1e72027c3110cca19ac31f8840800f0d6c1b086810d0a483c247809d092a0cac2d7807b000e1b64027814906161e720a4d24b05c2055209fd1bf06120ab209cc36106a61e1431883830226484c10e405980b2481a024c5b50b5a01242c8881c81cb016c27680cf93d21b7c08340cb8196033c17f863f249902be28289e90b1600444178761005e02bc0fa8f53020d004636886cf006e00bc008870f082e148c4f78a65002e02cc5ce40118da200dc017821326c6004402d85f50d6500460769363020e1b4488689ad0512159c00886a3006e1aac017822923fa0a4c3b387c301ca40340ae86df02be1a2c5cc40e5935a27fc244812501ca21cc253410f83d2043c82d84b880d727744eb80b3131d002e035800a824f01ac792410d80d6119a078c06b0e0d03860358f32804f26b401389d480732754368875a806300641d080310d2e167c3e782010db603c40708039017e02e4066868d0c760724855810d0cd640ec6a9410d874218cc6ee8ddf19e60ebc60c40398062083401c810d024e49aa01cc031016a02ec1408ee70fee00e2093c3071dcd04363d68c9b029103c60188ceb060e329201cc307007249da070c5e9143102f605c827281534be419b8234812f11f495a890080f30e8430d4039803200c442a89fd067e1b6c2cf82010f9e334416a84fb07420da49148dd9052e02a2018c13f1439006605e803900322e5c4f78a9d0f9e14a42958b7b16d601bc0184019817a00e400c800f143e3b9c34b8f6f1df60b544d58a0913fa00c68ac89d280330104095838504e6025491c87ad014a03c43ce80190eaa2e5452f897916b60f9c04b806503a2328a00cc0f1006201e42c1810d041a1adc8e784fb01c2249450480191385043654f8a3312f22df45828b6d23da1a4409393030f76091a03cc0790b5d03c633d86a30d2e16bc83c8a9f172a25e456b8b7d03ea2db414382a280730aec47e810d02c20e149d18033031607d401880f104e6016c01c835920c21fec03786d9027100e60868161274600cc1c2827300b6062c0fa80f1007244a4037813982720426368882f0ec2042201cc10d02c24e8c019838504e6016c91c87ad031601c48e081f5006203c431f85bb0cc200e431d879d03920c6c16a90f1027220bc3b081630b5a1a0c16986d10211058e1eb83d91ae900e6330867b0d4616b43f283d707b2380c70a8e1d1992316411e803911150586368801081e303c42f3410d8da22e4a03bc63700ed00465c7801114b903c60b58142817b02f4367896c817b043405e882b00de1b4c4ff87cf0a522de48ac89d4817b43e4415401f817218ea000c161010203c46d780f31c3202f405d804b198601fc17b9113041e007c0108dd71a420e642db824f0002054410f8d65057e13942eb4161810203d4965889b008104d65098931140e049c46790a5156a46243e24109935a2abc08441218ad615b419e40e38d9e131a057d18b011d022e498899f13f223bc51a854113b9022622389de810f13ec0608519069e))) (q (q (ReplayFast.packedGroup 6 0x17b40204031800200c201bc623089900c650f8a150062285c00186d31439009e08889fe804307e43ff40198002006434b89b680331a5c03386970d461a8409a8a28802f03244d6401580ca14c2008c0db18ad003e369873a80130c5477340018002009c0078011002a00240148017005e00640a18c0b007500260008003004e00040078011003200240104019917e09bc01b4009801e005401380090742403400c806f0d561b4424e91a7026e4e4a01dc6ab065900860a18082802b000401085af0002162c00a800100121a0c340803b004e003c01080a119360d944218116802b00440008027002900ee000800f004e0044010812d006f02dc2608361007500860fa801102860004010800300e500860088001004e02bc00ac029137a1422008c00100ee1df2007c0010006009c0108001011e1724784847f028607d400a807302ee00441d08019006e003c2448974806f259c8a9813a8043009c000808f0b923c2423f81f50012001400a802102ee01c2010d06121fe13ec02d848f03d2016430884b8802b009c000808f0b923c2423f90ff03ea00bc038805b002a144a008c72f00e1003e04781f50d564e4c225939b0a16038a004c0010d3e002403b88b320c21a843518011029e009c2e481e10bb219ec784847f001e1b0403786ab004200dc170873c806f03cc3f040218002002403b88b320c21a843518011029e009c2e481e10bb23c2423f806f0c924e7c33e86ab26be0c5407585e30042373429840118002002403b802711663c242e4847f00de4184350867d0d5600440dd83151f720084298853523e246a2010d35d05c60e349164011801200040138077116617240f082830d821a8c35587e0801f0bd42f740098d3e1a843448001004e002400286d1135a275430189ff00b6050c3598671105a25944be88cd12fd00263518177004e1a8434f86a300b6050c34486b3105a1aac36886cf2726112c9cd80e30886325c5c9400180020024109800e80031dfc00880270042050c00083a10032048c386803700f6062c8068713009901ee0fa804d0d42149403d403782461dfc35581570a1a1acc41787610f7a2ac401b4011802220bc3b086d10e7626b47a989d4809b050c02d807c806f3bbc54740218042000431c91d50ce9008604d8ceb001f1b4436782ed01662992000c00100131b440918a20800300243558037221a04ac000808503de003c010815d181500861008dc102a63782007c2010d5614d426d87131aa50006355809f00020084007851f00fe0982000c00f001211543558399000201fc965804d1a260e92000c00f005e00dc22a800907321aac000809f025644a488682fd0d46009c40d88670a6a134429b82eb01ce09c41b183510a2a2442000c0010f3100260048123193601d417640098d3e003c01386ab05fa4434894936326c202ac050809d05424ddc0f885230012029a04ec027001e02ac886936126c644a417e8967001e148c97e8037005e1a7c35580a105f2029c058827102820272053c037014d02c62688534815744349b0936305fa115401b8967004e064475781c905f215cc26d8523014f2dd404ec6d101ad01ee247810e809308fc20440278092009c2b6805100f62134090809d0d7e18fc18c87f703150276028802700f62134090866480f701ec0c581f500a2179c01385670092027431b863900b61b444d689d50bea1dfc36f409d809201ec0c581f500a2179c01385672252048c44787eb00fb1b4403e89ac80f7009c2b3804900f644a409186d1135a2b644ea89ff12f62dfc16c826a80f7014401380490ada05bc2c0856707f6102c32886bf0b761b0c31c8e7301a611dc811805b0d5604b4298807b0a42345c66f8d231a6a03146958257036610c4368810c810f1b1c0c285e480a301240a280490efe08a401385670d5600444178761010e014439c4087810e0042028c11900a1026e17e8144804f4434091804901361b4417689ad15b205bc31b878305b2062c36282f103ea19ec09880268137012404d867480fb2b6403e89d48137026c053809d0c461b2c36281850cfa0a9c3d640a7a21a048c024814317d22f1402d86d1015625ec56c89ff05b219c204ec09b22364434091804902fa1b445cc8a61173627543ac85ce81374434091804905d9022e1aa842481131a8487d80fb0f8e11241664087905e021c24e407380b601ca043c7bd0d56110c8d3877b2725020e9cd86d10d9e4e4c24e82d901ba27ba038c1430faa033a024c04900f60124355808700e207d436880ab13fe0b7414d916722061da419c8835132a1aca03dc6d1015604944ff407180921aac4e7808f010e04b42da83570a6e22cc1188d39128a08e44998e150456041a024c0050092273c04781030afe13ec08c806f00e21c3a024d1f300924cec84740498d5601ec024908c80f747cc99d407382ee04243874071905e1d84028c6d1022901261ad836108b614d2003c007008100ae33286c706e61b12009c56d2375000e0018005002600ac34b8ee70d6e1f241eb886e805700ac03780030026025403b8049005203e419c8005018201440a1808f03ea033a028ca33142627345038a3501aa26da015c04100260124014800500ee0e840d687c909fe14b41d0806705c238d4715814300e5004e001802b0ffa01ec0248029000a01dc35083f51f32) (ReplayFast.packedGroup 6 0xc035400d802a00ec00683d71f910036002801500b6149c2568035088e00ec34c8e790dc211ec20d84810c8a359c05d800d00260a7c97c820d00ad016e00a8fc9007500d600a803b00b6329200ac005002a01ac39a4015800a00ec22b8339002a0f5c1ae834b079600d403b80ab016602d403c855900da01ba03cc07b07ae12dc01d8005002a0f2c4e0813300f6004c9b28be4806b04ac24786a5061a420408286fb006a3bf491940778da602ba037d36500f900ee002803b00d630ba01dc0050076018a035c35b121500ee328806b0076007c23d8361025101ae1eb87ce8037272404189c68013002402a801a80830ddc020406987460102030c3ad0081017e230804080a70ea40204049875e0102023c3bb008100de1e3804080630ed4020402f87720102016c3a7008100ae1e080408053117c020402386fe010200fc5f30081006e2a780308027154c0184009892e00c2002c005041a0022005c069008100260058005005e002406880308017004c06280b1000a1a8c1048003001200c4017836d014202540bf800b1b15004e10980048017000436a806b02fe011a004c0050d460e0c004884d001602e4001833d001200144268207001602e418187f70d460db40698013000a46ec248827d1799004e17e800480171a8c1c1830300250026002802900120014351802b06060db4104800b273a1d0487e83eb0cc21fcc316807901de080400d86b70d72022415586468037008c366400b8256002400286a307060c0c1b6801b237615b43f9862d001601e200dc00506060db418285cd0c6a1fcc005c0f5008235fc1b4861a8013002c33580090241002e88680048013001435180290cd60e0c1b6801b005a023404990fd073e109c1b8886700363af2002c0050d2e1ae418380050d2e007c3e780090a4e1ae401b805319a20124774917d12e639cc18987cf0a4e09ec1b686971df6240c04093530006080402086510cd6025c02b842900d20eac79681530646002c02f8c150132343a02bc20100ae09740274037861e1e72004c009000a1f3c64d807708e611dc3b94009800a000c01b800904020da410c80fd025a34340a98cfe806f001400f80cb19361a5c7b78ee719a202a40298037017218ec189800304021f3c13d866b025a02942ad804e806f0014773801f1ede0c1c93b401f9936001434b8037003e0e0c03084790b76179477440618cd6007c002869707060cf200fc0050d2e15b41c180bf003d00de00287cf06da001434b806f092200dc0308087010a000c2b4855280df0db40028697006e0184043806f0a5d02160028227010901be9ce806f01f5021e34b823f02150216142800480c3000c04280d500ee11dc00286330d2e028c03040778cd601dc0024085800a3f2c03bc3131dcd01be168913a806f3344002403383f23d4c3b2875f10161dbc14480d880330a24143809e800b0db49b6803306da031c00280770c6e080401f802b0cf6006430c8015212a0bec6ee8dc70b8a378a002c08f06da031c03e8589006600dc00a800505f600040648c8b01ad00de1b680c70b1200cc00c8cd90136255c40a86cd010a08ac4ac80cf01b6021c03780370d8d021e2ab82f10d86174c04383830061036e36286c90c4607aa02ac567006100ce4ad8003007e00041b680c70b0a036c3b287f11016429c2d382fb06720d0404d808500aa426401980310d9a441c03e40db811e035e04d806f1ea5035642682e481a7125414740d1815e026c22789588003000451740178002005a067c0010b29011e00080468193000439240c7800228ca062c0011479030e00087fe8183000494e40bd8002116205bc001018d02d60008b8c816700045b040b1800229d2057c001145102ae0008baa814f0004570409f80022ad204ec00115d1026e00089dc812b00044a3408f800226da045c001129d02160008a06810717a4020407d800228d203dc491006100ae31b8c9d0055004e2e6801301a101c6038891880eb47c41024073a11a00c2038cf57123901962a6803080bf0dec1be8a0e80b70c1c8be40538d2e49ac449863d1dc9014619d8040807b07e414d402197ee14f461e401587220004010801500ca0d5425a909f007a1a048904021877e01940974015a01a017c0108065045a005484f4021a01a017c01885f100a2016c037899900421ffc3ad880f089500561aa80530f5200541ee813c80a7014c03282b8802b403400a807080bf015484d405b95522b945cf8b890586261202ac00100c90146028846d08ea0d54806821b00aa016c84f909b096a19f409e88750b9a0804284910d00021e740e48c1700bd016e10d900d00e501561aa807500b647cc02a81de80eb0d542da405ba01a07fc830828d03c61b62028c05b00ea426c028806480eb403403a8095040101d61aa85b500b6213484683bf0906014c351807507a5016e02d912880e7000400a405b80b64034039807b1eb2142203dc05b06aa0f8475c842280e70d5480684bb0dae19f4342849524d2022c39983e10d76175436c405b86aa40343d484230e66016c1f0936b2645016e0398355097619f425e84230c2e18543d487331ce2176c02d407386aa108c96f87a907fa1ccc02980731e02124c02dc05b07c101ce3d48355095e014c01e407183ba0d548068fd280b70d5480683d111b10136222811c8077)) (q (ReplayFast.packedGroup 5 0x14ac01986b505be12cc256800112ce210c0218013002217842ef864b1d9e0c4c01e80052596000400180070d1a12640274011807a1f3c01986b500160004056905e801f00f400587cf0a5600cc96586b505be12cc00080051086003c001c00311c60eda007c03d00161f3c25680330d6a004c16f8001108614ac95192cb09660044003893d0d1a003a009c05d240d00461898032801f00f401982df0f9e00040a6852b00164a8c96586b5096612b4003830f1d5a1264002804f21ea08d445980110035002e01e87cf0a560004005804b222601fc81d808122ea083c17b8073003a02e499884bb0d0216c40028063001e1cdc009801f1251004e6ed8ddf00d23772005c03d0d2e00f43e7852b041a1ae418a80290026005c002847b001620fc2da87570d020162005c00b0402054c0118d52802f000402640138002008400c80cd1d42114400b903d002500a60009317249612ea011c03b005600b460a4021871e006600c80210046393a010c021005600b46244019803200dc01780611875006600c8c4500d23132011ce5900a6315a010cc3f1ad205646d940138026008c01080290056016c5fc40299c8e14f46c74021806e00bc0104023804600dc0178c42804731540158e4c8027004c3f3804700d9006602380491c89004603192a302e2006400880290bf5006e9a98913000200d4011801b21ea308c5ec8bf30b82315c61c807502021bac21881b304b6306402f80e1008a076c020812680474d4c01a801b18462f645f985c118ae30e461381010dd610c40d9825b00be03c40708f1d00463ad200dc01b00c2308461b82a517dd00d66268beb183e30d4152801a80673b9c01e40199ae201246b9401780f60192004c055001213f436440158da6003600280628003215400b803f0002001439a400190aa005c000805700ce003419c8c5d0232001407480390d42006400a86cd0ebe00cc01a876f00fa160c2c2815b0c82031a006c005002e2154033800100ae01ac074800d0d9901ae00b885500ae000403580e909b2030a008cd7304ba34dc00881511d1e36f2036cd951cca14f472f401790aa015c170803f10aa019c0368fdb000a02f423d80171a3501b6137806d007e16d425985dd0b5d01b602b901f020a204a01fc005091e015c01f928f0a4a0b1a01fd28f023221540638cf1000230bc2c288550002015c01f85a50fea1da4035c0010d9a03a40fc806b05321b4c14380a680d7000406080f72386027202dcc4f0a7a315202bc0df007b00144b04017802e1b4c05b403b9b3a304c0ac8d4e806b07e4645803c802b006414a401398b615ec5fd400d823e051c0454003801a) (ReplayFast.packedGroup 3 0x1a000407f8005007a1f3c0018032800b00f400080330da6009c16f82d5000a1f3c27d89f5138a38341438a0b000e3622001c5630005001e7b78050800b00544d64003807a00043e7830706260c54001852f025a1ad416a84fb01fa00140038923123200240384007807a00043e7852f0d6a0b5427d8007135a04544ff80098ebe16743b78008800f00f400087cf03a2341c5e4802b006233fc680915b0049001601e800101fa04b416a820d0f9e13ec4ea891d13a2268c0e888151a0e2f2401587ee800700f47b7803d000204b43e786b5041a00144218090800300f4007800b0f9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30287 : (runProg 6 (evenMask 217) (s30287,get4 s30287 0) p30287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s30287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5151 u20 20) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1919,Z6782,Z1919,Z1919⟩,⟨Z2719,(R Z7625 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4166 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1228 96),(R Z5358 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2081 u112 112),Z6903,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R Z4654 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R (R Z5544 u93 93) u112 112),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2245,Z7075,Z2245,Z2245⟩,Z3384⟩,⟨⟨Z621,(R (R Z5039 u78 78) u112 112),Z621,Z621⟩,⟨Z1787,(R Z5797 u112 112),Z1787,Z1787⟩,⟨(R Z2476 u46 46),Z7300,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z6813,Z1963,Z1963⟩,⟨(R Z2771 u125 125),(R Z7739 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4266 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1347,(R (R Z5397 u90 90) u112 112),Z1347,Z1347⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1666 1),Z5666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u12 Z2261 12),(R Z7135 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3447⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1818,(R Z5843 u112 112),Z1818,Z1818⟩,⟨Z2576,(R Z7409 u116 116),Z2576,Z2576⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3911 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5225 u86 86) u93 93),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6859,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2862 127),Z7798,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4331,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z5451,Z1384,Z1384⟩,⟨Z2194,Z6997,Z2194,Z2194⟩,(R u127 Z3255 127)⟩,⟨⟨Z519,(R (R Z4946 u78 78) u90 90),Z519,Z519⟩,⟨Z1729,(R Z5691 u112 112),Z1729,Z1729⟩,⟨(R (R Z2318 u46 46) u61 61),Z7192,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R (R Z5093 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨Z2623,(R Z7484 u116 116),Z2623,Z2623⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5292 u86 86) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z6885,Z2048,Z2048⟩,⟨Z2914,(R Z7844 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4482,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5492 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2226,Z7050,Z2226,Z2226⟩,Z3328⟩,⟨⟨(R u12 Z555 12),(R Z5000 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨(R Z2425 u63 63),(R Z7246 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3564⟩,⟨⟨(R u1 Z830 1),(R (R Z5128 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1867 u116 116),Z6751,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2664 u116 116),(R Z7562 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5157 u20 20) u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1923,Z6788,Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),Z7648,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4176 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3018⟩,⟨⟨(R u65 Z421 65),(R Z4667 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5569 u93 93) u112 112),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u12 Z2249 12),Z7083,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3390⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5054 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1791,Z5805,Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z7332,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1023,Z1023⟩,⟨(R (R Z1975 u110 110) u118 118),Z6831,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2838,Z7749,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),(R Z4276 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1364,(R Z5406 u90 90),Z1364,Z1364⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6957 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4915 u20 20) u78 78) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1692 65),Z5675,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2276,Z7153,Z2276,Z2276⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,(R Z5848 u112 112),Z1822,Z1822⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7442 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4058 u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5248 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2866 127),(R Z7806 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R Z5466 u112 112),Z1388,Z1388⟩,⟨Z2206,(R Z7032 u116 116),Z2206,Z2206⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z541 u76 76),(R Z4954 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1738,Z5696,Z1738,Z1738⟩,⟨Z2334,(R Z7200 u116 116),Z2334,Z2334⟩,Z3527⟩,⟨⟨(R u71 Z749 71),(R (R Z5097 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z6733,Z1838,Z1838⟩,⟨Z2635,Z7508,Z2635,Z2635⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4142 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5310 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z6889,Z2055,Z2055⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7851 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,Z5506,Z1464,Z1464⟩,⟨Z2233,Z7055,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u12 Z559 12),(R (R Z5014 u78 78) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨Z2440,Z7267,Z2440,Z2440⟩,Z3570⟩,⟨⟨(R u65 Z847 65),(R (R Z5132 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6756,Z1871,Z1871⟩,⟨Z2669,Z7578,Z2669,Z2669⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R Z5162 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6795,Z1931,Z1931⟩,⟨Z2757,(R Z7665 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5377 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2115 121),Z6924,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),Z4699,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1640 96),Z5655,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2253,Z7097,Z2253,Z2253⟩,Z3428⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5061 u20 20) u84 84) u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1803,(R Z5818 u112 112),Z1803,Z1803⟩,⟨(R u121 Z2542 121),(R Z7375 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5184 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z6846 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u63 63),Z7754,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4294 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R Z5425 u93 93),Z1372,Z1372⟩,⟨Z2171,Z6976,Z2171,Z2171⟩,Z3091⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4919 u20 20) u78 78) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7159,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z5860,Z1826,Z1826⟩,⟨(R (R Z2610 u116 116) u122 122),Z7461,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4082 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5268 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z6872 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7813 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4374 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨Z2216,Z7040,Z2216,Z2216⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4972 u78 78) u93 93) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1744,Z5702,Z1744,Z1744⟩,⟨(R (R Z2345 u110 110) u125 125),Z7211,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1849,Z6741,Z1849,Z1849⟩,⟨Z2656,Z7526,Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4152 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2062,Z6893,Z2062,Z2062⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z365 71),Z4575,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,(R (R Z5525 u93 93) u112 112),Z1553,Z1553⟩,⟨Z2237,Z7061,Z2237,Z2237⟩,Z3359⟩,⟨⟨(R u12 Z563 12),(R Z5019 u78 78),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1763,(R Z5769 u112 112),Z1763,Z1763⟩,⟨(R u127 Z2446 127),(R Z7276 u116 116),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3591⟩,⟨⟨(R u65 Z854 65),(R (R Z5136 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6760,Z1894,Z1894⟩,⟨Z2677,Z7591,Z2677,Z2677⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5167 u20 20) u84 84),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6804 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7695 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4255 u90 90),Z268,Z268⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5388 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6933,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z440,Z440⟩,⟨(R u96 Z1649 96),Z5660,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u12 Z2257 12),(R Z7116 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3439⟩,⟨⟨Z663,(R (R (R Z5067 u20 20) u84 84) u86 86),Z663,Z663⟩,⟨Z1814,(R Z5838 u112 112),Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z7399,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5198 u86 86) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1992 7),(R Z6854 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2856 127),Z7769,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4315 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,Z5444,Z1377,Z1377⟩,⟨(R Z2186 u122 122),(R Z6990 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z499 12),(R (R Z4933 u78 78) u86 86),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1712,(R Z5687 u112 112),Z1712,Z1712⟩,⟨Z2295,(R Z7168 u116 116),Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1830,Z6714,Z1830,Z1830⟩,⟨Z2617,Z7470,Z2617,Z2617⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4091 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z5278 u86 86) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z6879 u116 116),Z2041,Z2041⟩,⟨Z2888,(R Z7825 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4396 u93 93) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1398,(R Z5488 u112 112),Z1398,Z1398⟩,⟨Z2221,Z7044,Z2221,Z2221⟩,Z3321⟩,⟨⟨(R u12 Z551 12),(R (R Z4995 u78 78) u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1751,Z5723,Z1751,Z1751⟩,⟨Z2402,(R Z7225 u116 116),Z2402,Z2402⟩,Z3548⟩,⟨⟨Z811,(R (R (R Z5111 u20 20) u84 84) u93 93),Z811,Z811⟩,⟨Z1857,(R Z6746 u116 116),Z1857,Z1857⟩,⟨(R Z2660 u116 116),Z7540,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4161 u20 20) u84 84) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5353 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2075,Z6897,Z2075,Z2075⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z369 71),(R Z4596 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1579 u63 63),(R Z5529 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2241,Z7071,Z2241,Z2241⟩,Z3376⟩,⟨⟨(R u12 Z569 12),(R Z5034 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1768,(R Z5789 u112 112),Z1768,Z1768⟩,⟨Z2463,Z7294,Z2463,Z2463⟩,Z3596⟩,⟨⟨Z882,(R (R Z5146 u20 20) u84 84),Z882,Z882⟩,⟨Z1900,Z6774,Z1900,Z1900⟩,⟨(R Z2689 u20 20),(R Z7595 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5152 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1920,Z6783,Z1920,Z1920⟩,⟨Z2735,(R Z7628 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4168 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5360 u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2082 u112 112),Z6905,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),(R Z4655 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1597 127),(R (R Z5552 u93 93) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u12 Z2246 12),Z7077,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3385⟩,⟨⟨Z623,(R (R Z5040 u78 78) u112 112),Z623,Z623⟩,⟨Z1788,(R Z5798 u112 112),Z1788,Z1788⟩,⟨Z2507,Z7308,Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6816 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2825,Z7742,Z2825,Z2825⟩⟩,⟨⟨(R Z295 u78 78),(R Z4267 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1349,(R (R Z5398 u90 90) u112 112),Z1349,Z1349⟩,⟨Z2151,Z6942,Z2151,Z2151⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u12 Z455 12),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u1 Z1669 1),Z5669,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u12 Z2262 12),Z7141,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3451⟩,⟨⟨Z705,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z705,Z705⟩,⟨Z1819,(R Z5844 u112 112),Z1819,Z1819⟩,⟨(R (R Z2581 u54 54) u58 58),Z7413,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4050 u20 20) u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5228 u86 86) u93 93) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7799,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨Z2196,(R Z6999 u116 116),Z2196,Z2196⟩,(R u127 Z3257 127)⟩,⟨⟨Z531,(R (R Z4947 u78 78) u90 90),Z531,Z531⟩,⟨Z1734,Z5693,Z1734,Z1734⟩,⟨(R (R Z2319 u46 46) u61 61),Z7195,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R (R Z5094 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z6720,Z1835,Z1835⟩,⟨Z2630,(R Z7488 u116 116),Z2630,Z2630⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5294 u86 86) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z6886,Z2052,Z2052⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7845,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4488 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1458,Z5494,Z1458,Z1458⟩,⟨Z2228,(R Z7051 u116 116),Z2228,Z2228⟩,Z3337⟩,⟨⟨(R u12 Z556 12),(R Z5010 u78 78),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1756,(R Z5754 u112 112),Z1756,Z1756⟩,⟨(R Z2426 u63 63),Z7253,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R (R Z5129 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),Z6752,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2665,(R Z7566 u116 116),Z2665,Z2665⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R (R Z5158 u20 20) u84 84) u112 112),Z917,Z917⟩,⟨Z1924,Z6789,Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7650 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4177 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5374 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z6920,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5570 u93 93) u112 112),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2250,Z7084,Z2250,Z2250⟩,Z3424⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z5057 u20 20) u84 84) u86 86) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1794,Z5809,Z1794,Z1794⟩,⟨(R u121 Z2535 121),(R Z7341 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5178 u20 20) u84 84),Z1032,Z1032⟩,⟨(R (R Z1976 u110 110) u118 118),Z6841,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2846 u63 63),Z7750,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4279 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1368,(R Z5413 u90 90),Z1368,Z1368⟩,⟨(R (R Z2162 u46 46) u58 58),Z6961,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),Z5677,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2282,Z7154,Z2282,Z2282⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,(R Z5850 u112 112),Z1823,Z1823⟩,⟨Z2596,Z7443,Z2596,Z2596⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4059 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5251 u86 86) u112 112),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6865,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),Z7808,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4344 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2207,(R Z7036 u116 116),Z2207,Z2207⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R Z543 u76 76),(R (R Z4959 u78 78) u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1740,Z5698,Z1740,Z1740⟩,⟨Z2336,Z7203,Z2336,Z2336⟩,Z3528⟩,⟨⟨(R u71 Z751 71),(R (R Z5099 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1845,Z6735,Z1845,Z1845⟩,⟨Z2651,(R Z7510 u116 116),Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4143 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5320 u90 90) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2056,Z6890,Z2056,Z2056⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4555,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5521 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2234,Z7056,Z2234,Z2234⟩,Z3353⟩,⟨⟨(R u12 Z560 12),(R Z5015 u78 78),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1760,Z5765,Z1760,Z1760⟩,⟨(R u127 Z2441 127),(R Z7270 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3572⟩,⟨⟨(R u65 Z849 65),(R (R Z5133 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,Z6757,Z1873,Z1873⟩,⟨Z2671,Z7588,Z2671,Z2671⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5163 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6798,Z1937,Z1937⟩,⟨Z2758,Z7669,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4228 u86 86) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5378 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6925,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5656 u112 112),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2254,(R Z7105 u116 116),Z2254,Z2254⟩,Z3430⟩,⟨⟨Z653,(R (R (R Z5064 u20 20) u84 84) u86 86),Z653,Z653⟩,⟨Z1805,(R Z5820 u112 112),Z1805,Z1805⟩,⟨(R u121 Z2544 121),(R Z7386 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5185 u20 20) u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1986 7),Z6848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u63 63),(R Z7761 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4295 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,(R Z5428 u93 93),Z1373,Z1373⟩,⟨Z2177,Z6978,Z2177,Z2177⟩,(R Z3095 u58 58)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4921 u78 78) u86 86) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1701 65),Z5682,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2292 u76 76),(R Z7161 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z5866,Z1827,Z1827⟩,⟨(R (R Z2611 u118 118) u122 122),Z7463,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4083 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5269 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z7815 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z334,(R Z4383 u93 93),Z334,Z334⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2217,Z7041,Z2217,Z2217⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u12 Z548 12),(R (R Z4977 u78 78) u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1746,Z5703,Z1746,Z1746⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7213 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z773,(R (R (R Z5107 u20 20) u84 84) u93 93),Z773,Z773⟩,⟨Z1851,Z6742,Z1851,Z1851⟩,⟨Z2657,Z7527,Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4154 u20 20) u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1175 71),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2068,Z6894,Z2068,Z2068⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u32 32),(R Z5526 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2238,Z7068,Z2238,Z2238⟩,Z3372⟩,⟨⟨(R u12 Z564 12),(R Z5021 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1764,(R Z5771 u112 112),Z1764,Z1764⟩,⟨(R Z2449 u112 112),(R Z7285 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3593⟩,⟨⟨(R u65 Z856 65),(R (R Z5138 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,(R Z6762 u116 116),Z1895,Z1895⟩,⟨Z2678,Z7592,Z2678,Z2678⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5168 u20 20) u84 84),Z958,Z958⟩,⟨Z1951,Z6808,Z1951,Z1951⟩,⟨(R (R Z2767 u118 118) u125 125),Z7723,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R Z4256 u90 90),Z269,Z269⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5390 u90 90) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z443 12),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5661,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u12 Z2258 12),Z7132,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3441⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5068 u20 20) u84 84) u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1815,(R Z5839 u112 112),Z1815,Z1815⟩,⟨(R u121 Z2551 121),Z7401,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R (R Z5201 u86 86) u90 90) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,(R Z7774 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R Z4316 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,(R Z5447 u112 112),Z1378,Z1378⟩,⟨(R (R Z2187 u110 110) u122 122),Z6993,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u12 Z500 12),(R (R Z4935 u78 78) u86 86),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1723,(R Z5688 u112 112),Z1723,Z1723⟩,⟨Z2308,(R Z7172 u116 116),Z2308,Z2308⟩,Z3505⟩,⟨⟨(R u71 Z736 71),(R (R Z5090 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1831,Z6715,Z1831,Z1831⟩,⟨Z2618,(R Z7472 u116 116),Z2618,Z2618⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5283 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z6881 u116 116),Z2042,Z2042⟩,⟨(R u64 Z2895 64),(R Z7828 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4403 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1404 12),(R Z5489 u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2222,Z7046,Z2222,Z2222⟩,Z3322⟩,⟨⟨(R u12 Z552 12),(R Z4996 u78 78),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1752,Z5730,Z1752,Z1752⟩,⟨Z2408,Z7227,Z2408,Z2408⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1859,Z6748,Z1859,Z1859⟩,⟨(R Z2661 u116 116),(R Z7544 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1205 u20 20),(R Z5354 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u112 112),Z6898,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R Z4623 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1584 96),(R Z5530 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2242,Z7072,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u12 Z572 12),(R (R Z5036 u78 78) u112 112),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1770,Z5793,Z1770,Z1770⟩,⟨(R u64 Z2464 64),Z7295,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3606⟩,⟨⟨(R Z887 u20 20),(R (R Z5148 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R Z6777 u116 116),Z1902,Z1902⟩,⟨(R Z2690 u20 20),Z7596,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5154 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1921,Z6785,Z1921,Z1921⟩,⟨Z2738,Z7639,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z415 65),(R Z4665 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 Z1598 127),(R Z5564 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2247,Z7078,Z2247,Z2247⟩,Z3386⟩,⟨⟨Z625,(R Z5045 u78 78),Z625,Z625⟩,⟨Z1789,(R Z5799 u112 112),Z1789,Z1789⟩,⟨(R u57 Z2509 57),Z7309,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5174 u20 20) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1973 u118 118),Z6818,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2826,Z7743,Z2826,Z2826⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4274 u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1358,(R (R Z5400 u90 90) u112 112),Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z6947,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z456 12),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2270,(R Z7143 u116 116),Z2270,Z2270⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1820,(R Z5845 u112 112),Z1820,Z1820⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7421 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5233 u86 86) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6861 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,(R Z7801 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),Z4335,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,⟨Z2198,Z7012,Z2198,Z2198⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z535,(R (R Z4948 u78 78) u90 90),Z535,Z535⟩,⟨Z1735,Z5694,Z1735,Z1735⟩,⟨(R (R Z2320 u46 46) u61 61),Z7197,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z6731,Z1836,Z1836⟩,⟨Z2632,Z7491,Z2632,Z2632⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5295 u86 86) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z6887,Z2053,Z2053⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7846 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4500,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1459,Z5497,Z1459,Z1459⟩,⟨Z2230,Z7053,Z2230,Z2230⟩,Z3341⟩,⟨⟨(R u12 Z557 12),(R Z5012 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1757,Z5755,Z1757,Z1757⟩,⟨(R Z2427 u63 63),(R Z7255 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3568⟩,⟨⟨(R u65 Z843 65),(R (R Z5130 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u116 116),Z6753,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2667,Z7568,Z2667,Z2667⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R (R Z5159 u20 20) u84 84),Z932,Z932⟩,⟨Z1925,(R Z6791 u116 116),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z7654,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4179 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5375 u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6921,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),(R Z5584 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u12 Z2251 12),Z7087,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3425⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5058 u20 20) u84 84) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1797,Z5814,Z1797,Z1797⟩,⟨(R u121 Z2538 121),(R Z7360 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5180 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1977,Z6843,Z1977,Z1977⟩,⟨Z2848,(R Z7752 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),(R Z4283 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,(R Z5415 u90 90),Z1369,Z1369⟩,⟨Z2164,(R Z6969 u116 116),Z2164,Z2164⟩,(R u64 Z3089 64)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4917 u20 20) u78 78) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1695 65),Z5678,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2289 u112 112),(R Z7156 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3472⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z5854,Z1824,Z1824⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7449,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4060 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5252 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6867 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2869 127),Z7809,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5474 u112 112),Z1390,Z1390⟩,⟨Z2210,Z7037,Z2210,Z2210⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z544 u76 76),(R Z4961 u78 78),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1741,Z5699,Z1741,Z1741⟩,⟨(R (R Z2342 u110 110) u125 125),Z7204,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3530⟩,⟨⟨Z758,(R (R Z5100 u20 20) u84 84),Z758,Z758⟩,⟨Z1846,Z6737,Z1846,Z1846⟩,⟨Z2652,Z7518,Z2652,Z2652⟩,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4144 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5321 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6891,Z2057,Z2057⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z363 71),Z4559,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5522 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2235,Z7059,Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u12 Z561 12),(R Z5016 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1761,Z5766,Z1761,Z1761⟩,⟨(R u127 Z2443 127),Z7273,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3574⟩,⟨⟨(R u65 Z851 65),(R (R Z5134 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6758,Z1879,Z1879⟩,⟨Z2672,Z7589,Z2672,Z2672⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3822,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5165 u20 20) u84 84) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6799,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,(R Z7683 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z247,(R Z4247 u86 86),Z247,Z247⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5380 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6930 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),Z4703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5657,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u12 Z2255 12),Z7107,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3433⟩,⟨⟨Z654,(R (R (R Z5065 u20 20) u84 84) u86 86),Z654,Z654⟩,⟨Z1808,(R Z5821 u112 112),Z1808,Z1808⟩,⟨(R u121 Z2547 121),(R Z7390 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R (R Z5188 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1987 7),Z6849,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2852,(R Z7764 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),(R Z4307 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R Z5429 u93 93),Z1375,Z1375⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6980 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3107⟩,⟨⟨Z493,(R (R Z4927 u78 78) u86 86),Z493,Z493⟩,⟨(R u65 Z1703 65),Z5684,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7163,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5085 u20 20) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,Z5869,Z1828,Z1828⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7466 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5271 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z7817 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1394,(R Z5481 u112 112),Z1394,Z1394⟩,⟨Z2219,Z7042,Z2219,Z2219⟩,Z3318⟩,⟨⟨(R u12 Z549 12),(R Z4991 u78 78),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1749,Z5705,Z1749,Z1749⟩,⟨(R Z2347 u125 125),Z7217,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R Z782 u32 32),(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1853,Z6743,Z1853,Z1853⟩,⟨Z2658,Z7528,Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4156 u20 20) u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1177,(R (R Z5338 u90 90) u93 93),Z1177,Z1177⟩,⟨Z2069,Z6895,Z2069,Z2069⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z367 71),Z4591,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5527 u93 93),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2239,Z7069,Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u12 Z565 12),(R (R Z5022 u78 78) u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1765,(R Z5772 u112 112),Z1765,Z1765⟩,⟨Z2459,(R Z7288 u116 116),Z2459,Z2459⟩,Z3594⟩,⟨⟨Z864,(R (R (R Z5141 u20 20) u84 84) u112 112),Z864,Z864⟩,⟨Z1897,Z6764,Z1897,Z1897⟩,⟨Z2680,Z7593,Z2680,Z2680⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5169 u20 20) u84 84),Z961,Z961⟩,⟨Z1954,Z6810,Z1954,Z1954⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7728 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4258 u90 90) u93 93),Z270,Z270⟩,⟨Z1341,(R Z5394 u90 90),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z444 12),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1659,Z5664,Z1659,Z1659⟩,⟨Z2259,Z7133,Z2259,Z2259⟩,Z3443⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5070 u20 20) u84 84) u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1816,(R Z5840 u112 112),Z1816,Z1816⟩,⟨Z2556,Z7403,Z2556,Z2556⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5206 u86 86) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2859 127),(R Z7780 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z5448,Z1379,Z1379⟩,⟨(R (R Z2188 u110 110) u122 122),Z6995,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u12 Z503 12),(R (R Z4944 u78 78) u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1724,(R Z5689 u112 112),Z1724,Z1724⟩,⟨Z2310,Z7188,Z2310,Z2310⟩,Z3506⟩,⟨⟨(R u71 Z739 71),(R (R Z5091 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1832,Z6716,Z1832,Z1832⟩,⟨Z2619,(R Z7481 u116 116),Z2619,Z2619⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4124 u20 20) u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5285 u86 86) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z6883 u116 116),Z2044,Z2044⟩,⟨(R u64 Z2896 64),(R Z7832 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4415 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u12 Z1410 12),(R Z5490 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2223,Z7048,Z2223,Z2223⟩,Z3323⟩,⟨⟨(R u12 Z553 12),(R Z4997 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1753,(R Z5736 u112 112),Z1753,Z1753⟩,⟨Z2412,Z7232,Z2412,Z2412⟩,Z3551⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1862,Z6749,Z1862,Z1862⟩,⟨(R Z2662 u116 116),(R Z7550 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5356 u90 90) u112 112),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2078 u112 112),(R Z6899 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2956 121)⟩,⟨⟨Z386,(R Z4624 u112 112),Z386,Z386⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5539 u93 93),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2243,Z7073,Z2243,Z2243⟩,Z3380⟩,⟨⟨Z599,(R (R Z5037 u78 78) u112 112),Z599,Z599⟩,⟨Z1771,Z5794,Z1771,Z1771⟩,⟨Z2472,Z7298,Z2472,Z2472⟩,Z3608⟩,⟨⟨(R Z888 u20 20),(R (R Z5149 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1903,Z6779,Z1903,Z1903⟩,⟨(R Z2691 u20 20),(R Z7610 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5155 u20 20) u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1922,Z6786,Z1922,Z1922⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7641 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4174 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5366 u90 90) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z6918,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4666 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5567 u93 93) u112 112),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2248,(R Z7080 u116 116),Z2248,Z2248⟩,Z3388⟩,⟨⟨Z638,(R Z5052 u78 78),Z638,Z638⟩,⟨Z1790,(R Z5800 u112 112),Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z7322,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5175 u20 20) u84 84) u112 112),Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6827 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2832,(R Z7746 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4275 u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1363,(R (R Z5401 u90 90) u112 112),Z1363,Z1363⟩,⟨(R (R Z2159 u46 46) u58 58),Z6955,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z459,Z459⟩,⟨(R u65 Z1689 65),(R Z5673 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2271,(R Z7150 u116 116),Z2271,Z2271⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1821,(R Z5847 u112 112),Z1821,Z1821⟩,⟨(R (R Z2585 u54 54) u58 58),Z7439,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5247 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6862,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2865 127),Z7803,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4339,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1387,Z5464,Z1387,Z1387⟩,⟨Z2200,(R Z7020 u116 116),Z2200,Z2200⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z540 u76 76),(R (R Z4950 u78 78) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1736,Z5695,Z1736,Z1736⟩,⟨Z2332,Z7198,Z2332,Z2332⟩,Z3524⟩,⟨⟨(R u71 Z748 71),(R (R Z5096 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,Z6732,Z1837,Z1837⟩,⟨Z2634,(R Z7499 u116 116),Z2634,Z2634⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5296 u86 86) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z6888,Z2054,Z2054⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7848 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4508,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨Z2232,Z7054,Z2232,Z2232⟩,Z3351⟩,⟨⟨(R u12 Z558 12),(R Z5013 u78 78),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1758,Z5758,Z1758,Z1758⟩,⟨(R u127 Z2439 127),Z7265,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3569⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u116 116),Z6754,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2668,Z7572,Z2668,Z2668⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z5160 u20 20) u84 84),Z935,Z935⟩,⟨Z1928,Z6794,Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z7661,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4182 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5376 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6923,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z427 65),Z4695,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),Z5653,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u12 Z2252 12),Z7088,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3427⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1799,(R Z5817 u112 112),Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z7372,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5181 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6844,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u63 63),Z7753,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4288 u90 90) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,(R (R Z5424 u93 93) u112 112),Z1370,Z1370⟩,⟨Z2166,Z6972,Z2166,Z2166⟩,(R u64 Z3090 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4918 u20 20) u78 78) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5680 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7158,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7451 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5256 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,(R Z7810 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,Z5475,Z1391,Z1391⟩,⟨Z2212,Z7038,Z2212,Z2212⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z545,(R Z4964 u78 78),Z545,Z545⟩,⟨Z1743,Z5700,Z1743,Z1743⟩,⟨(R (R Z2344 u110 110) u125 125),Z7207,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u12 Z769 12),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1848,Z6738,Z1848,Z1848⟩,⟨Z2655,(R Z7520 u116 116),Z2655,Z2655⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4150 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5325 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6892,Z2059,Z2059⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5524 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2236,Z7060,Z2236,Z2236⟩,Z3357⟩,⟨⟨(R u12 Z562 12),(R Z5017 u78 78),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1762,(R Z5768 u112 112),Z1762,Z1762⟩,⟨(R u127 Z2444 127),Z7274,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R (R Z5135 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6759,Z1893,Z1893⟩,⟨Z2674,Z7590,Z2674,Z2674⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z5166 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6802,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,Z7693,Z2764,Z2764⟩⟩,⟨⟨Z267,(R Z4254 u90 90),Z267,Z267⟩,⟨(R Z1312 u58 58),(R (R Z5383 u90 90) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z6932,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z436,(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),Z436,Z436⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5658,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2256,Z7114,Z2256,Z2256⟩,Z3437⟩,⟨⟨Z657,(R (R (R (R Z5066 u20 20) u84 84) u86 86) u112 112),Z657,Z657⟩,⟨Z1813,Z5835,Z1813,Z1813⟩,⟨(R u121 Z2548 121),(R Z7393 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5190 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u7 Z1990 7),Z6851,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2853 127),(R Z7768 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4314 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R (R Z2185 u110 110) u122 122),Z6988,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4930 u78 78) u86 86) u112 112),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1704 65),Z5685,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7165 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z6713,Z1829,Z1829⟩,⟨Z2613,Z7469,Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4087 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5272 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z6876 u116 116),Z2030,Z2030⟩,⟨(R u64 Z2886 64),Z7823,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4391 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1397 12),Z5486,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2220,Z7043,Z2220,Z2220⟩,Z3319⟩,⟨⟨(R u12 Z550 12),(R Z4992 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1750,Z5714,Z1750,Z1750⟩,⟨Z2401,Z7223,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1855,Z6744,Z1855,Z1855⟩,⟨Z2659,(R Z7529 u116 116),Z2659,Z2659⟩,Z3741⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4160 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨Z2072,Z6896,Z2072,Z2072⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z368 71),(R Z4595 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5528 u93 93),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2240,Z7070,Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u12 Z566 12),(R Z5027 u78 78),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1767,Z5786,Z1767,Z1767⟩,⟨(R u64 Z2462 64),Z7293,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3595⟩,⟨⟨Z869,(R (R Z5142 u20 20) u84 84),Z869,Z869⟩,⟨Z1899,Z6771,Z1899,Z1899⟩,⟨Z2683,Z7594,Z2683,Z2683⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5170 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z6811,Z1957,Z1957⟩,⟨(R (R Z2770 u118 118) u125 125),Z7729,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4259 u90 90) u93 93),Z286,Z286⟩,⟨Z1346,(R Z5395 u90 90),Z1346,Z1346⟩,⟨Z2131,Z6938,Z2131,Z2131⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1663 1),(R Z5665 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u12 Z2260 12),Z7134,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5071 u20 20) u84 84) u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1817,(R Z5841 u112 112),Z1817,Z1817⟩,⟨Z2560,Z7407,Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3903 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5210 u86 86),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2860 127),(R Z7792 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨Z2189,Z6996,Z2189,Z2189⟩,(R u127 Z3254 127)⟩,⟨⟨Z509,(R (R (R Z4945 u78 78) u90 90) u112 112),Z509,Z509⟩,⟨Z1726,(R Z5690 u112 112),Z1726,Z1726⟩,⟨(R (R Z2316 u46 46) u61 61),Z7191,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u71 Z740 71),(R (R Z5092 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,Z6717,Z1833,Z1833⟩,⟨Z2620,Z7482,Z2620,Z2620⟩,Z3710⟩⟩,⟨⟨⟨Z88,(R (R (R Z4126 u20 20) u84 84) u90 90),Z88,Z88⟩,⟨(R u7 Z1149 7),(R Z5290 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z6884,Z2047,Z2047⟩,⟨Z2897,(R Z7835 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),Z4474,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1427 96),(R Z5491 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2224,Z7049,Z2224,Z2224⟩,Z3326⟩,⟨⟨(R u12 Z554 12),(R Z4999 u78 78),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1754,Z5748,Z1754,Z1754⟩,⟨Z2423,Z7241,Z2423,Z2423⟩,Z3563⟩,⟨⟨(R u1 Z823 1),(R (R Z5127 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u116 116),Z6750,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2663 u116 116),(R Z7559 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3755⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),(R Z5357 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2080 u112 112),Z6900,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,Z4643,Z387,Z387⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5542 u93 93),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2244,Z7074,Z2244,Z2244⟩,Z3382⟩,⟨⟨Z609,(R (R Z5038 u78 78) u112 112),Z609,Z609⟩,⟨Z1773,(R Z5796 u112 112),Z1773,Z1773⟩,⟨(R u64 Z2474 64),Z7299,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3609⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5150 u20 20) u84 84) u112 112),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1905,Z6780,Z1905,Z1905⟩,⟨(R Z2692 u20 20),(R Z7616 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30287 ok30287)
