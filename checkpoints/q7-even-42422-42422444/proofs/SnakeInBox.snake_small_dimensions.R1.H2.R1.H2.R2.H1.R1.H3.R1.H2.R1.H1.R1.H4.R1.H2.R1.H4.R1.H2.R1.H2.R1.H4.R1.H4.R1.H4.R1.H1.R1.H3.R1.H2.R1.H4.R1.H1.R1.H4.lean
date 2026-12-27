import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14630469696) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 1008926171352268890) (lf 15235113123) (lf 15235113123)) (lf 1777863) (lf 3211529)) (node (node (lf 352267) (lf 85768752594972) (lf 352267) (lf 352267)) (node (lf 11879686309) (lf 7969660049559096819724) (lf 11879686309) (lf 11879686309)) (lf 1513262256791076880) (lf 3473717)) (node (node (lf 1543675923) (lf 954857684640202796) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 7674755343157132083220) (lf 65425170161703) (lf 65425170161703)) (lf 50033349713947) (lf 3285391)) (node (node (lf 18143888236557) (lf 1144016568389730362) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 6789167522324991524902) (lf 34638576148527) (lf 34638576148527)) (lf 110621361574202983892762670) (lf 139647305891904))) (node (node (node (lf 1335429) (lf 14228062292) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 6493884492663606050824) (lf 56628540203047) (lf 56628540203047)) (lf 58829174317131) (lf 3326223)) (node (node (lf 6346382602072256233604) (lf 954857684640038952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 7010483400919983849484) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 3227973)) (node (node (lf 29139004465157) (lf 1144008871808630828) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 6272613645666841002010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14698602655) (lf 3187075)) (node (node (lf 10537312397) (lf 963886874261880896) (lf 10537312397) (lf 10537312397)) (node (lf 1144019321196232862) (lf 7969849224932702535736) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 974899) (lf 139648446742556))) (node (node (node (lf 2483134469) (lf 15033368672) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 6125057697579801018376) (lf 31339370061861) (lf 31339370061861)) (lf 44535388921925) (lf 3293467)) (node (node (lf 1695889) (lf 102262634922024) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 7674737324360576057356) (lf 11879702701) (lf 11879702701)) (lf 1531272257522515988) (lf 3260753)) (node (node (lf 10256632915856606773254) (lf 954862085102796852) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416630964) (lf 8781623041275036631066) (lf 12416630964) (lf 12416630964)) (lf 123709555343520) (lf 1106040)) (node (node (lf 12819095703) (lf 119853613269056) (lf 12819095703) (lf 12819095703)) (lf 15235326147) (lf 7986798679) (lf 11543543852))) (node (node (node (lf 73735) (lf 774704904660156444) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 7453367386077380771848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5302214727) (lf 3408169)) (node (node (lf 5435957257) (lf 119854821228584) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 7969714097152671875092) (lf 1482805) (lf 1482805)) (lf 16577650887) (lf 3318163)) (node (node (lf 50031738740763) (lf 100063611715638) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 6494001601647080685604) (lf 105015911211163) (lf 105015911211163)) (lf 1925227) (lf 100064887242806)) (node (node (lf 123156108132508) (lf 128650914381888) (lf 123156108132508) (lf 123156108132508)) (lf 14295801989) (lf 1040449) (lf 12214337590)))) (node (node (node (node (lf 548869) (lf 15704342592) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1053965465221382240) (lf 55528357437477) (lf 55528357437477)) (lf 1712325) (lf 3326217)) (node (node (lf 1400971) (lf 7896161312436369653788) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 6272568601973985820684) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101206735) (lf 3359035)) (node (node (lf 10403094675) (lf 94566053576748) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 5903651740395191353366) (lf 105015777091735) (lf 105015777091735)) (lf 14698569931) (lf 3359091)) (node (node (lf 1279039888305635340) (lf 981886981401952314) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251527134608856825886) (lf 7453277330577507614758) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 17114718415) (lf 10469310492))) (node (node (node (lf 1204363) (lf 14362116182) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 5682263782215928414216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 99740291233317385788735498) (lf 3277077)) (node (node (lf 7527046286980775231620) (lf 819754091852234792) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 6789149493632830849036) (lf 11745452199) (lf 11745452199)) (lf 14430150867) (lf 3211591)) (node (node (lf 10182981059645083369476) (lf 819754092523339828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 6125057707475405668378) (lf 1515577) (lf 1515577)) (lf 1008926177661403294) (lf 9060024331)) (node (node (lf 2214846487) (lf 116555078336576) (lf 2214846487) (lf 2214846487)) (lf 35738356228129) (lf 1666396739890462770) (lf 524328))) (node (node (node (lf 4630814725) (lf 15704457322) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218145828) (lf 7305649318299359805448) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 114912724082885) (lf 3211553)) (node (node (lf 1302663) (lf 119852807749672) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 6125012668180596998164) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 3473749)) (node (node (lf 84023517546408279781031942) (lf 1008905279289163828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515700) (lf 7969732118148251156512) (lf 1515700) (lf 1515700)) (lf 7181492323) (lf 85771236081692)) (node (node (lf 35736342749213) (lf 123152013983808) (lf 35736342749213) (lf 35736342749213)) (lf 14161633475) (lf 17114783927) (lf 102266661453876))) (node (node (node (lf 1122439) (lf 810733702887145500) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 5682263784414951669772) (lf 26941055131685) (lf 26941055131685)) (lf 14027448519) (lf 3309867)) (node (node (lf 9731940489) (lf 8053882920) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 7969732111551181389844) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1777753) (lf 3424613)) (node (node (lf 120407060603027) (lf 9371927874227233570870) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532077) (lf 7453232293481722200100) (lf 1532077) (lf 1532077)) (lf 1630361895557480490) (lf 102263910498362)) (node (node (lf 1335331) (lf 981896877006602316) (lf 1335331) (lf 1335331)) (lf 12027664488512300269574) (lf 3162371) (lf 139650191573046)))) (node (node (node (node (lf 548875) (lf 123158993305676) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 8053899364) (lf 99517413499043) (lf 99517413499043)) (lf 1613961) (lf 3260685)) (node (node (lf 80999653353768227677749252) (lf 981870488727535644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 6272586616372495335436) (lf 4228259887) (lf 4228259887)) (lf 14027432081) (lf 3162431)) (node (node (lf 12013723795) (lf 963864884968865836) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 6272631657866327261206) (lf 105015642841239) (lf 105015642841239)) (lf 15101288663) (lf 3539315)) (node (node (lf 88521223397517) (lf 1053944575440011322) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 7305739406784581795878) (lf 105015911309471) (lf 105015911309471)) (lf 1144045712696787118) (lf 10469507100))) (node (node (node (lf 1597603) (lf 139652339056726) (lf 1597603) (lf 1597603)) (node (lf 100067236438150) (lf 6789068426640514777096) (lf 100067236438150) (lf 100067236438150)) (lf 129206375243971) (lf 3227927)) (node (node (lf 385055) (lf 98964099989544) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 7969759128750899150860) (lf 16040452263) (lf 16040452263)) (lf 14698602707) (lf 3342663)) (node (node (lf 117110136283269) (lf 954862082686713908) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 6789149501329412243482) (lf 35737953558569) (lf 35737953558569)) (lf 1144034166482518174) (lf 12080734260)) (node (node (lf 4228112407) (lf 981902372551442496) (lf 4228112407) (lf 4228112407)) (lf 35737953509409) (lf 1859795) (lf 983080))) (node (node (node (lf 13221568645) (lf 85766202261532) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 6789149491433807593480) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 114362968260804) (lf 3326241)) (node (node (lf 7600842271574581133446) (lf 8053588008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 7010456383720266088468) (lf 12550840499) (lf 12550840499)) (lf 117112082825364) (lf 3227993)) (node (node (lf 963870385950048390) (lf 1144013269855305780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 7969741125347505913888) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128658095751330) (lf 128652189450280)) (node (node (lf 10625756950164884652048) (lf 1144037459110920256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11953940565911115702338) (lf 2089087) (lf 119858847760436))) (node (node (node (lf 1122313) (lf 7527109337371195686940) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 6272559594774731063308) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1695947) (lf 3178801)) (node (node (lf 10805715081) (lf 810742495222071340) (lf 10805715081) (lf 10805715081)) (node (lf 12148056213) (lf 6789194534027151147028) (lf 12148056213) (lf 12148056213)) (lf 66526963769429) (lf 3359079)) (node (node (lf 120409073868947) (lf 918836583665762362) (lf 120409073868947) (lf 120409073868947)) (node (lf 1417373) (lf 7305703376888051138596) (lf 1417373) (lf 1417373)) (lf 130857656139978) (lf 123151745286151)) (node (node (lf 11208532131) (lf 981901275053113428) (lf 11208532131) (lf 11208532131)) (lf 98531217821735768159698950) (lf 3252619) (lf 123157785346106)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123159530176596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 5682227753418909384712) (lf 810742502000967812) (lf 810742502000967812)) (lf 1777801) (lf 3211535)) (node (node (lf 95118293082253) (lf 1053928082765594652) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 6051252709085342334988) (lf 7449468971) (lf 7449468971)) (lf 1843409) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1008900881376870444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 6789149499130388987926) (lf 135802505322647) (lf 135802505322647)) (lf 15101255839) (lf 3449251)) (node (node (lf 10537361549) (lf 112157031759936) (lf 10537361549) (lf 10537361549)) (node (lf 140200551833759) (lf 8781478932684030279718) (lf 140200551833759) (lf 140200551833759)) (lf 1712305) (lf 10469802012))) (node (node (node (lf 1409359877) (lf 139652607492186) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7969687068957837836296) (lf 22542605918217) (lf 22542605918217)) (lf 8634004080183119200394) (lf 3162395)) (node (node (lf 1187979) (lf 1144014369366392872) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 7453313345080875483148) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8043744303020015894674) (lf 3342667)) (node (node (lf 954862087049461892) (lf 98962757910580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 7969849208440028119066) (lf 66524816023605) (lf 66524816023605)) (lf 15101272273) (lf 14228185172)) (node (node (lf 1319071) (lf 1053959967663112256) (lf 1319071) (lf 1319071)) (lf 5033746499) (lf 2023543) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 774704902110019612) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 6789194527430081380360) (lf 129205167038635) (lf 129205167038635)) (lf 1695823) (lf 3227943)) (node (node (lf 3288473613) (lf 1008922871206674472) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 6125039689778361270292) (lf 12282388643) (lf 12282388643)) (lf 14564384967) (lf 3391835)) (node (node (lf 32437673631771) (lf 963870381587300406) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 7969849211738563002400) (lf 12819325083) (lf 12819325083)) (lf 1603336999258325028) (lf 98960341893131)) (node (node (lf 123705863954589) (lf 139646433263680) (lf 123705863954589) (lf 123705863954589)) (lf 14295802051) (lf 17114718399) (lf 128654940913716))) (node (node (node (lf 1188972292932182022) (lf 963856087936139292) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11879686315) (lf 7231790286609372577804) (lf 11879686315) (lf 11879686315)) (lf 1958095) (lf 3309873)) (node (node (lf 14027071633) (lf 819749698234925100) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 8781478922788425629716) (lf 34638441930775) (lf 34638441930775)) (lf 14564384981) (lf 3441003)) (node (node (lf 8043618171440365453450) (lf 102261292793914) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244511) (lf 7305739405685070168100) (lf 35738356244511) (lf 35738356244511)) (lf 1957999) (lf 9328951360)) (node (node (lf 11476983971) (lf 1053958869091172436) (lf 11476983971) (lf 11476983971)) (lf 13356277897) (lf 3326211) (lf 139650460008506))))) (node (node (node (node (node (lf 90117) (lf 15033172032) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1144034160576233562) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564253833) (lf 3227913)) (node (node (lf 614411) (lf 1053928081825726492) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8781316788803793485836) (lf 97318390243469) (lf 97318390243469)) (lf 1513262256791060496) (lf 3506485)) (node (node (lf 1812111379) (lf 1008900880973955116) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 7969903248337021779988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 190221619183690) (lf 3309935)) (node (node (lf 15944730714125) (lf 7822338323837052616762) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 6789194543922755797030) (lf 69823216705591) (lf 69823216705591)) (lf 17114718443) (lf 112159515148364))) (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 7231754255613330292744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 58829979623499) (lf 3178773)) (node (node (lf 7526974222789667537028) (lf 1008900880973791272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 7969714092754625363980) (lf 11879702695) (lf 11879702695)) (lf 5839167571) (lf 3260741)) (node (node (lf 46732801187861) (lf 1053936877919060012) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 6789122479731647971354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114554575) (lf 3219847)) (node (node (lf 720662262378037388) (lf 981901273039798336) (lf 720662262378037388) (lf 720662262378037388)) (lf 1144019320927797406) (lf 811091) (lf 12080021544))) (node (node (node (lf 4630618117) (lf 139653010145376) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 6272631650169745866760) (lf 26940786647049) (lf 26940786647049)) (lf 44535388921869) (lf 3326235)) (node (node (lf 1302667) (lf 112155286831144) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 5682272796012252938260) (lf 11879686289) (lf 11879686289)) (lf 1531270608053633044) (lf 3342673)) (node (node (lf 10256777031044682629126) (lf 963869283015376948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416630964) (lf 6125057710773940551712) (lf 12416630964) (lf 12416630964)) (lf 1859683) (lf 983051)) (node (node (lf 1302679) (lf 1053962166686400576) (lf 1302679) (lf 1302679)) (lf 13624729795) (lf 7986798647) (lf 11543560236))) (node (node (node (lf 188423) (lf 8633850931400998748188) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 7674728314962298044424) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 7449731147) (lf 3162411)) (node (node (lf 3288604689) (lf 123152013983784) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869924) (lf 6125057704176870785044) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14430036119) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 1144014369366474806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 6789149506826970382372) (lf 102816351084699) (lf 102816351084699)) (lf 61030076604459) (lf 102258876825611)) (node (node (lf 1008894837821505680) (lf 1144042956669141056) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 117111747289221) (lf 991329) (lf 12214632502)))) (node (node (node (node (lf 155655) (lf 983104) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 123153356210272) (lf 55528894308389) (lf 55528894308389)) (lf 14027366537) (lf 3178765)) (node (node (lf 1663115) (lf 8043735265026314502172) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 6493929530858903093260) (lf 1433647) (lf 1433647)) (lf 1712335) (lf 3391803)) (node (node (lf 12013707411) (lf 1144008871808335916) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 7969687076654419230742) (lf 101717107859607) (lf 101717107859607)) (lf 14698569883) (lf 3391859)) (node (node (lf 1279038238836817932) (lf 1008908579166224442) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251527134608588390430) (lf 7969786164642314584102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114718383) (lf 94568469331996))) (node (node (node (lf 1335435) (lf 14362132566) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 5903624711100845686792) (lf 819750800901554310) (lf 819750800901554310)) (lf 113813212455107) (lf 3326229)) (node (node (lf 253969) (lf 98960341893160) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 7453232280287582666764) (lf 12819226795) (lf 12819226795)) (lf 14698586323) (lf 3227975)) (node (node (lf 117108525670547) (lf 819754096281436212) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 6493992588950267789338) (lf 35737953558581) (lf 35737953558581)) (lf 1144037465285902494) (lf 10470088732)) (node (node (lf 4228128799) (lf 1053958868151468096) (lf 4228128799) (lf 4228128799)) (lf 35738356162593) (lf 2023651) (lf 14362001448))) (node (node (node (lf 9463472261) (lf 139653681234026) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 7453223270889304653832) (lf 58827831877675) (lf 58827831877675)) (lf 114912724082829) (lf 3244321)) (node (node (lf 1433759) (lf 123151745286184) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 6272586620770541846548) (lf 3959857203) (lf 3959857203)) (lf 119311307415701) (lf 3490133)) (node (node (lf 118209782145171) (lf 1008905280631341108) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 6494001599448057430048) (lf 1531963) (lf 1531963)) (lf 6913024035) (lf 100059182333963)) (node (node (lf 53328528793629) (lf 123152148201536) (lf 53328528793629) (lf 53328528793629)) (lf 15235375299) (lf 16577650871) (lf 12080119860))) (node (node (node (lf 1237127) (lf 819740898383806492) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 5903624713299868942348) (lf 26941055131661) (lf 26941055131661)) (lf 1712335) (lf 3326251)) (node (node (lf 10805715085) (lf 139646433263656) (lf 10805715085) (lf 10805715085)) (node (lf 12148170901) (lf 6789149498030877360148) (lf 12148170901) (lf 12148170901)) (lf 53332287348821) (lf 3457381)) (node (node (lf 120409073885339) (lf 1008906380142968886) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532061) (lf 7969741127546529169444) (lf 1532061) (lf 1532061)) (lf 131407411962059) (lf 112155286831111)) (node (node (lf 2617548835) (lf 1008918474770874444) (lf 2617548835) (lf 2617548835)) (lf 12027736546106338197510) (lf 3187075) (lf 12482773050)))) (node (node (node (node (lf 286739) (lf 13691191372) (lf 286739) (lf 286739)) (node (lf 98967590576290) (lf 128650914381924) (lf 98967590576290) (lf 98967590576290)) (lf 1777873) (lf 3293453)) (node (node (lf 81000833945388945089052676) (lf 1008892086491807772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 6789095450437302304780) (lf 7449485359) (lf 7449485359)) (lf 15101206733) (lf 3244351)) (node (node (lf 14161207443) (lf 981879283478380588) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 6493992586751244533782) (lf 100617327796375) (lf 100617327796375)) (lf 17114603739) (lf 3252619)) (node (node (lf 10805813403) (lf 1144016568390189114) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866551) (lf 7453313359374526644262) (lf 140200551866551) (lf 140200551866551)) (lf 1958097) (lf 116558702215196))) (node (node (node (lf 7158066364012550996100) (lf 123159932829786) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 7969660047360073564168) (lf 819750800901554310) (lf 819750800901554310)) (lf 129207314784459) (lf 3277079)) (node (node (lf 647199) (lf 1144013269854748712) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 6789194529629104635916) (lf 16040583343) (lf 16040583343)) (lf 14430134419) (lf 3162443)) (node (node (lf 810733704834072708) (lf 963869282075672628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 7969741122048971030554) (lf 66524816023607) (lf 66524816023607)) (lf 1843297) (lf 524295)) (node (node (lf 10805829787) (lf 1008923970718318656) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 1859763) (lf 17046683688))) (node (node (node (lf 10000375941) (lf 1008892084880736284) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 7305658325498614562824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 114362968260748) (lf 3195173)) (node (node (lf 1187857) (lf 139646432968744) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 7305604288900155785236) (lf 12148170915) (lf 12148170915)) (lf 118761551593620) (lf 3277145)) (node (node (lf 963870386419851398) (lf 837769594302578742) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371814629402) (lf 7969759139746015428640) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 195719848542276) (lf 94562295316491)) (node (node (lf 87046201075363972919820304) (lf 6845923392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11953868503918561476612) (lf 17114783983) (lf 123157382692916))) (node (node (node (lf 9740061023700435124228) (lf 837755300651417628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351104630041640972) (lf 6493920523659648335884) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 16040714443) (lf 3211569)) (node (node (lf 11879456905) (lf 8264952087519248678956) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 7969786154746709934100) (lf 828761849185206420) (lf 828761849185206420)) (lf 1549291054346977364) (lf 3457383)) (node (node (lf 6862900449933387776138) (lf 954865381221597242) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102266662387868) (lf 7453277329477995986980) (lf 102266662387868) (lf 102266662387868)) (lf 130857656139946) (lf 123151745286155)) (node (node (lf 11476967587) (lf 1008922872817385556) (lf 11476967587) (lf 11476967587)) (lf 963883583311200390) (lf 3260675) (lf 12483084346)))) (node (node (node (node (lf 1106053) (lf 14227898452) (lf 1106053) (lf 1106053)) (node (lf 98967590576260) (lf 5903588682303826657288) (lf 98967590576260) (lf 98967590576260)) (lf 972891882010476680) (lf 3244303)) (node (node (lf 112710479126669) (lf 1144000075715772444) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 6125039685380314759180) (lf 4228243495) (lf 4228243495)) (lf 15101206673) (lf 3547567)) (node (node (lf 1220629) (lf 1008900882584829996) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 6494019608349008805910) (lf 135801968320663) (lf 135801968320663)) (lf 17114603727) (lf 3473785)) (node (node (lf 88521223348365) (lf 1053954470104891456) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 7969786166841337839658) (lf 860289795624386718) (lf 860289795624386718)) (lf 15973613744) (lf 10469818396))) (node (node (node (lf 2483101701) (lf 15033204832) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 6051252706886319079432) (lf 31339370061863) (lf 31339370061863)) (lf 8634058124478226456714) (lf 3195163)) (node (node (lf 1187975) (lf 102258876825640) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 7969822179145682452492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1744981) (lf 3178833)) (node (node (lf 7822230220957683957892) (lf 98962892128308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 7969885237237047148570) (lf 66524279119913) (lf 66524279119913)) (lf 15101272225) (lf 14228217940)) (node (node (lf 10671579287) (lf 117655797940288) (lf 10671579287) (lf 10671579287)) (lf 13356277955) (lf 8121147495) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 7527046286976412385308) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 7305703361494888349704) (lf 129205167055019) (lf 129205167055019)) (lf 5436465227) (lf 3260711)) (node (node (lf 5435957261) (lf 116556286296104) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 6272613642368306118676) (lf 12282388627) (lf 12282388627)) (lf 14564384919) (lf 3440987)) (node (node (lf 32437539397651) (lf 1008906378532094006) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824091) (lf 7969876233336327274528) (lf 12550824091) (lf 12550824091)) (lf 195719848296484) (lf 98965375156276)) (node (node (lf 123705863938193) (lf 128649974825024) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289283) (lf 140204243271870) (lf 12080578612))) (node (node (node (lf 79174032212100) (lf 981870486714056732) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 7305577262904345001996) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 3375413)) (node (node (lf 14027202705) (lf 837764092986343468) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 7969849205141493235732) (lf 31339772698647) (lf 31339772698647)) (lf 15101272277) (lf 3457387)) (node (node (lf 8043618172539877081226) (lf 102261427011642) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956091) (lf 7674674287159932289060) (lf 69823350956091) (lf 69823350956091)) (lf 13503516619794991923246) (lf 128649974513675)) (node (node (lf 12013854883) (lf 1144030862041350228) (lf 12013854883) (lf 12013854883)) (lf 14564335815) (lf 3350935) (lf 13690830912))))) (node (node (node (node (node (lf 155653) (lf 819264) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 123152148234336) (lf 1351717) (lf 1351717)) (lf 1630345) (lf 3260681)) (node (node (lf 1155211) (lf 85769960554524) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 5682272791614206427148) (lf 11879686285) (lf 11879686285)) (lf 14027448525) (lf 3522869)) (node (node (lf 1812127763) (lf 94564711399468) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 7969930269934786052116) (lf 101717107957927) (lf 101717107957927)) (lf 190221619183642) (lf 3342703)) (node (node (lf 18143888187405) (lf 918836586618650682) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 7010555472807673069606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040943823) (lf 119856096542810))) (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7453115184498247565320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99739700883462732043010058) (lf 3195157)) (node (node (lf 7527046280383705464964) (lf 94566053412904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 6789140486433576091660) (lf 12819243183) (lf 12819243183)) (lf 6107603027) (lf 3342661)) (node (node (lf 10182836931262867980292) (lf 94566053888044) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 7010483408616565243930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114554527) (lf 3416479)) (node (node (lf 1302559) (lf 1008922871206674496) (lf 1302559) (lf 1302559)) (lf 9371806279240076607646) (lf 811059) (lf 12214255656))) (node (node (node (lf 2483200005) (lf 983140) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 6493992579054663139336) (lf 31338833158153) (lf 31338833158153)) (lf 42336231399437) (lf 3440925)) (node (node (lf 1433739) (lf 116553870213160) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 7969669061156398088212) (lf 97318457409680) (lf 97318457409680)) (lf 119311307530437) (lf 3375445)) (node (node (lf 10256777044238822162438) (lf 981883681524891700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416630964) (lf 6493992592248802672672) (lf 12416630964) (lf 12416630964)) (lf 6913040483) (lf 1138808)) (node (node (lf 1564831) (lf 119854821228608) (lf 1564831) (lf 1564831)) (lf 14161600707) (lf 7986667575) (lf 11543707692))) (node (node (node (lf 319495) (lf 774704905868115996) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 7674755336560062316552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449731143) (lf 3195179)) (node (node (lf 5436088337) (lf 123152148201512) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869908) (lf 6493992585651732906004) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 16577650839) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 954863184614424630) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 7010510435711887654948) (lf 855786745484361882) (lf 855786745484361882)) (lf 1630363545429098570) (lf 102263910039610)) (node (node (lf 123156108132496) (lf 139646433427520) (lf 123156108132496) (lf 123156108132496)) (lf 954875284410613892) (lf 991297) (lf 128655075131446)))) (node (node (node (node (lf 155659) (lf 17046683712) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1053965466160939104) (lf 55528894341157) (lf 55528894341157)) (lf 1777861) (lf 3195149)) (node (node (lf 1155085) (lf 954848890963263516) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 6051225687487578062860) (lf 3288719403) (lf 3288719403)) (lf 15101206733) (lf 3506491)) (node (node (lf 14161191059) (lf 918828888695078956) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 7969714098252183502870) (lf 135802102669479) (lf 135802102669479)) (lf 14698504347) (lf 3424627)) (node (node (lf 1279039888305586188) (lf 102262635266106) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96114251522628260181950494) (lf 7010591501604692099110) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140203773485263) (lf 100066027552796))) (node (node (node (lf 1335443) (lf 128657222615126) (lf 1335443) (lf 1335443)) (node (lf 95668720124038) (lf 6051198663690790535176) (lf 95668720124038) (lf 95668720124038)) (lf 120410416455883) (lf 3162391)) (node (node (lf 647185) (lf 981883680853491752) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 6789167508031340363788) (lf 16040452267) (lf 16040452267)) (lf 14295916739) (lf 3260743)) (node (node (lf 117110136283283) (lf 837768491032854580) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 6789140494130157486106) (lf 31339772813353) (lf 31339772813353)) (lf 1144037465285836958) (lf 10470121500)) (node (node (lf 2080595991) (lf 116556286296128) (lf 2080595991) (lf 2080595991)) (lf 4362592305) (lf 2023635) (lf 15033172008))) (node (node (node (lf 10000343173) (lf 17046683768) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7969732104954111623176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 112713566560397) (lf 3277089)) (node (node (lf 1695903) (lf 6711410728) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 6493947549655459119124) (lf 3959873587) (lf 3959873587)) (lf 118761551708356) (lf 3539285)) (node (node (lf 819742003734659206) (lf 98964100382772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 6789149504627947126816) (lf 34638576050203) (lf 34638576050203)) (lf 15772442819) (lf 4295294987)) (node (node (lf 53330676293661) (lf 1053965465221333056) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 8120901689) (lf 116560312827956))) (node (node (node (lf 1368199) (lf 819740902141902876) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 6051198665889813790732) (lf 24741897609229) (lf 24741897609229)) (lf 16040730831) (lf 3457325)) (node (node (lf 11879456909) (lf 128650914381864) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 7969741118750436147220) (lf 12416622757) (lf 12416622757)) (lf 66526426882133) (lf 3506533)) (node (node (lf 120407194820755) (lf 100063612010550) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482925) (lf 7969759141945038684196) (lf 1482925) (lf 1482925)) (lf 131407411962027) (lf 112159514787904)) (node (node (lf 2885984291) (lf 112158239932492) (lf 2885984291) (lf 2885984291)) (lf 12027736550504384708614) (lf 3195139) (lf 116560715481146)))) (node (node (node (node (lf 548883) (lf 117661971955796) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 1144042956669255786) (lf 94569074278532) (lf 94569074278532)) (lf 14564335753) (lf 3326221)) (node (node (lf 81000834017446539126980612) (lf 85768752889884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7010456379322219577356) (lf 3154468903) (lf 3154468903)) (lf 123709085556881) (lf 3277119)) (node (node (lf 12013756563) (lf 981879284820557868) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 6789140491931134230550) (lf 105015642742935) (lf 105015642742935)) (lf 15101255887) (lf 3375481)) (node (node (lf 86322065875085) (lf 1008918473160097856) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866543) (lf 7674674288259443916838) (lf 140200551866543) (lf 140200551866543)) (lf 1958065) (lf 117658213859356))) (node (node (node (lf 1089541) (lf 128657491050586) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 5903651732698609958920) (lf 26940786663461) (lf 26940786663461)) (lf 129207314768067) (lf 3293463)) (node (node (lf 647215) (lf 100062269456424) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7969786150348663422988) (lf 1450033) (lf 1450033)) (lf 14698569923) (lf 3195211)) (node (node (lf 954848892909928580) (lf 981883680853590068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 7969759136447480545306) (lf 66524279136297) (lf 66524279136297)) (lf 53332287299617) (lf 1105984)) (node (node (lf 10805829783) (lf 117654455763008) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 1728691) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 85768752398364) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 7969741112153366380552) (lf 129204361732267) (lf 129204361732267)) (lf 112713499443340) (lf 3162407)) (node (node (lf 1140957193) (lf 112158239719464) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 7969687075554907602964) (lf 12148170899) (lf 12148170899)) (lf 1761367) (lf 3342681)) (node (node (lf 7896026205551422750854) (lf 918834384642506806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 7969786161343779700768) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 195719848542244) (lf 94567328645164)) (node (node (lf 10625756967207516225552) (lf 128649974808640) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 11953940561512599404548) (lf 140204310388927) (lf 12080414772))) (node (node (node (lf 1188959098322862084) (lf 918820090991345692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510409228) (lf 6789068428839538032652) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1695943) (lf 3244337)) (node (node (lf 14026940553) (lf 810742498980167724) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 7305739396888977145876) (lf 1499191) (lf 1499191)) (lf 1549304248486510676) (lf 3359083)) (node (node (lf 8043492070650799079562) (lf 981886979388473402) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 7969786163542802956324) (lf 1564735) (lf 1564735)) (lf 130857655943338) (lf 123154631229504)) (node (node (lf 12013838499) (lf 116556286427220) (lf 12013838499) (lf 12013838499)) (lf 14027382981) (lf 3293443) (lf 128655343566906)))) (node (node (node (node (lf 1138821) (lf 14227914836) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 6051162634893771505672) (lf 56628003282983) (lf 56628003282983)) (lf 1663051) (lf 3260687)) (node (node (lf 112711552868493) (lf 837764092583575592) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 6272613637970259607564) (lf 7449468967) (lf 7449468967)) (lf 1712273) (lf 3178821)) (node (node (lf 29139004465171) (lf 1053936877919043628) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 6051252716781923729434) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114603679) (lf 3506553)) (node (node (lf 10805813397) (lf 112158239719488) (lf 10805813397) (lf 10805813397)) (node (lf 1144019321196298414) (lf 7453313361573549899818) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 974947) (lf 128653330300956))) (node (node (node (lf 4630585349) (lf 15033221216) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 6125039683181291503624) (lf 26940786663433) (lf 26940786663433)) (lf 8634058124478159274122) (lf 3244315)) (node (node (lf 1302673) (lf 954865381221548072) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 7969849200743446724620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 48933972254741) (lf 3211601)) (node (node (lf 954862087519248516) (lf 98964100087860) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023593) (lf 7969903251635556663322) (lf 66524816023593) (lf 66524816023593)) (lf 15101206689) (lf 835595)) (node (node (lf 12819095707) (lf 1008926169741606976) (lf 12819095707) (lf 12819095707)) (lf 13624713411) (lf 8121147479) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 7453277314084833198088) (lf 129205167022243) (lf 129205167022243)) (lf 5436465223) (lf 3309863)) (node (node (lf 2214731785) (lf 1008923970718318632) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 6789122476433113088020) (lf 12550824099) (lf 12550824099)) (lf 14430134471) (lf 3473755)) (node (node (lf 50031738724379) (lf 100062269538358) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 7969903254934091546656) (lf 12550758555) (lf 12550758555)) (lf 61029808136231) (lf 100059853537291)) (node (node (lf 88521290514576) (lf 8053899328) (lf 88521290514576) (lf 88521290514576)) (lf 14295867589) (lf 1040505) (lf 139650057355316))) (node (node (node (lf 106507) (lf 1008892084880932892) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 7453151215494289850380) (lf 95119232770189) (lf 95119232770189)) (lf 12396644407632502292496) (lf 3391797)) (node (node (lf 7674638256168252833928) (lf 837764096744439852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 7969876226739257507860) (lf 34638307680295) (lf 34638307680295)) (lf 123159866687700) (lf 3539307)) (node (node (lf 1286173) (lf 1053944574500143162) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 7969822192339821985828) (lf 35738356211759) (lf 35738356211759)) (lf 13503584176538449985582) (lf 128652189450304)) (node (node (lf 15235080355) (lf 981902374564741206) (lf 15235080355) (lf 15235080355)) (lf 1712327) (lf 3383707) (lf 14227767360))))) (node (node (node (node (node (lf 286725) (lf 835648) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 123153356193888) (lf 29140078370853) (lf 29140078370853)) (lf 14564335813) (lf 3293449)) (node (node (lf 1269899) (lf 1144000075715313692) (lf 1269899) (lf 1269899)) (node (lf 11611185293) (lf 6051207673089068548108) (lf 11611185293) (lf 11611185293)) (lf 14027448525) (lf 3408183)) (node (node (lf 10134659219) (lf 94564845617196) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8781623037976501747732) (lf 105015777091751) (lf 105015777091751)) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 1279039888305635348) (lf 954865383637680186) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96114251527134608856891422) (lf 7305703377987562766374) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 16040943791) (lf 128652189565034))) (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 7674476113383164837896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 99740291179273090748661770) (lf 3227925)) (node (node (lf 7527046286980976582794) (lf 1144008871808172072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 7969732107153134878732) (lf 16040468655) (lf 16040468655)) (lf 6107619411) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 1053936878858616876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7969714100451206758426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144037465285902542) (lf 3383707)) (node (node (lf 2214846491) (lf 116554944118848) (lf 2214846491) (lf 2214846491)) (lf 35738356228145) (lf 679987) (lf 12482723880))) (node (node (node (lf 4630683653) (lf 983142) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 6789140484234552836104) (lf 31339370061833) (lf 31339370061833)) (lf 44535388872717) (lf 3178785)) (node (node (lf 1695883) (lf 117653516058664) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 6051225691885624573972) (lf 1466419) (lf 1466419)) (lf 119311307530389) (lf 3391829)) (node (node (lf 10256777044239291965446) (lf 981883682867068980) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515702) (lf 6789140497428692369440) (lf 1515702) (lf 1515702)) (lf 7181475939) (lf 85766202163211)) (node (node (lf 1318945) (lf 1144034160575987776) (lf 1318945) (lf 1318945)) (lf 15235342531) (lf 17114783959) (lf 100067638165556))) (node (node (node (lf 581639) (lf 810733699129049116) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 5534689831825006821388) (lf 1417261) (lf 1417261)) (lf 14027448523) (lf 3244331)) (node (node (lf 5436219409) (lf 123153356161064) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 6789140490831622602772) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9076770979996205891734) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 963870382661222454) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532085) (lf 7305658340891777351716) (lf 1532085) (lf 1532085)) (lf 1630363545429098538) (lf 1053944576715079738)) (node (node (lf 123156108116112) (lf 954875279242330188) (lf 123156108116112) (lf 123156108116112)) (lf 1630279) (lf 794689) (lf 12214796342)))) (node (node (node (node (lf 286731) (lf 117661435084876) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1144037459111116896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14564237449) (lf 3244301)) (node (node (lf 42334217805837) (lf 8043744272225569259548) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 6125012663782550487052) (lf 3288719399) (lf 3288719399)) (lf 1712333) (lf 3522875)) (node (node (lf 10403111059) (lf 918828890037256236) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 6125057705276382412822) (lf 105015642841255) (lf 105015642841255)) (lf 120410617757850) (lf 3506547)) (node (node (lf 88521223397525) (lf 102262635282490) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 7231952430489609371686) (lf 105015911309487) (lf 105015911309487)) (lf 140203773485231) (lf 102265050841116))) (node (node (node (lf 1597587) (lf 14362280022) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 6493920521460625080328) (lf 100066766635142) (lf 100066766635142)) (lf 120410282221763) (lf 3211543)) (node (node (lf 253963) (lf 1008905279020367912) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 7453250294686092181516) (lf 12819226791) (lf 12819226791)) (lf 14295916691) (lf 3293511)) (node (node (lf 117108525670533) (lf 918833285130879028) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136309) (lf 7969732114849716273178) (lf 66524279136309) (lf 66524279136309)) (lf 1144037465017401502) (lf 12080701492)) (node (node (lf 4228112411) (lf 1144030862041055296) (lf 4228112411) (lf 4228112411)) (lf 4362592289) (lf 2023603) (lf 835624))) (node (node (node (lf 11074084997) (lf 819740897712603164) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 6494001586253917896712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 114912724033677) (lf 3293473)) (node (node (lf 1695919) (lf 6845628456) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 6789095454835348815892) (lf 12282405043) (lf 12282405043)) (lf 118761551708308) (lf 3178841)) (node (node (lf 963857191810515078) (lf 1144013269855141940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 32439015923739) (lf 7674593220167616217120) (lf 32439015923739) (lf 32439015923739)) (lf 15772442787) (lf 9328967720)) (node (node (lf 10625612834976808796176) (lf 123153356161088) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 55531042086981) (lf 1693419988264353848) (lf 117659824472116))) (node (node (node (lf 1630343) (lf 837755296893321244) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 6124985642184786214924) (lf 26941055082509) (lf 26941055082509)) (lf 13893198023) (lf 3522861)) (node (node (lf 14026940557) (lf 139646433427496) (lf 14026940557) (lf 14026940557)) (node (lf 12416622741) (lf 7969759133148945661972) (lf 12416622741) (lf 12416622741)) (lf 66526963769431) (lf 3539301)) (node (node (lf 120409073901723) (lf 1144014369366933558) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482909) (lf 6789194542823244169252) (lf 1482909) (lf 1482909)) (lf 131407411765419) (lf 119856096297024)) (node (node (lf 2886000675) (lf 963886876543598676) (lf 2886000675) (lf 2886000675)) (lf 12027736550504854511622) (lf 3227907) (lf 117660227125306)))) (node (node (node (node (lf 548899) (lf 119860995244116) (lf 548899) (lf 548899)) (node (lf 98967120789636) (lf 5460866824533992112136) (lf 98967120789636) (lf 98967120789636)) (lf 1712265) (lf 3162383)) (node (node (lf 112709673787525) (lf 85769960849436) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 7969687071156861091852) (lf 4228243499) (lf 4228243499)) (lf 14027432081) (lf 3309887)) (node (node (lf 14161240211) (lf 1008900881242652716) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 7010501420816051503126) (lf 135802505322663) (lf 135802505322663)) (lf 17114603735) (lf 3408249)) (node (node (lf 10537361557) (lf 112156897542208) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833775) (lf 7969822193439333613606) (lf 140200551833775) (lf 140200551833775)) (lf 16040730801) (lf 123155772080156))) (node (node (node (lf 872488965) (lf 14630715482) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 6051225685288554807304) (lf 31338833174565) (lf 31338833174565)) (lf 8043708269824413548682) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 100063611633704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 7010591487311040937996) (lf 35737416605737) (lf 35737416605737)) (lf 14698569875) (lf 3244363)) (node (node (lf 954862087519248530) (lf 1008905279020466228) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542185) (lf 7969786158045244817434) (lf 35737953542185) (lf 35737953542185)) (lf 6510223393) (lf 1138752)) (node (node (lf 12819112095) (lf 117654589980736) (lf 12819112095) (lf 12819112095)) (lf 5033730115) (lf 135255098540210) (lf 11543248940))) (node (node (node (lf 13221601413) (lf 85769960357916) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 6494019600652427411464) (lf 129204227498147) (lf 129204227498147)) (lf 114362968211596) (lf 3211559)) (node (node (lf 2214731789) (lf 963886874261880872) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 6051252713483388846100) (lf 12550856883) (lf 12550856883)) (lf 48934106488855) (lf 3359067)) (node (node (lf 1269787) (lf 954863182198341686) (lf 1269787) (lf 1269787)) (node (lf 12819325099) (lf 7969822190140798730272) (lf 12819325099) (lf 12819325099)) (lf 1603336999258325028) (lf 94567329103916)) (node (node (lf 10625756967207516209168) (lf 8053882944) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 11953940565911115702276) (lf 17114783935) (lf 12080431156))) (node (node (node (lf 9740061023700435124228) (lf 954848888547180572) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 7010429357724455305228) (lf 97318390292645) (lf 97318390292645)) (lf 16040714439) (lf 3260721)) (node (node (lf 11879587985) (lf 9371756731943835041836) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 7969822183543728963604) (lf 34638441930791) (lf 34638441930791)) (lf 123709622509781) (lf 3391851)) (node (node (lf 8043618172539944263818) (lf 1008908577555349562) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 7010591500505180471332) (lf 35738356244535) (lf 35738356244535)) (lf 129207784521898) (lf 6711410699)) (node (node (lf 15235063971) (lf 116556286443604) (lf 15235063971) (lf 15235063971)) (lf 1630405) (lf 3318163) (lf 12483231802)))) (node (node (node (node (lf 1204357) (lf 128657088397396) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 6272523563778688778248) (lf 56628540153895) (lf 56628540153895)) (lf 50033081294923) (lf 3293455)) (node (node (lf 112711552966797) (lf 94562295316520) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 6789122472035066576908) (lf 7449600047) (lf 7449600047)) (lf 15101206673) (lf 3195205)) (node (node (lf 46731190509587) (lf 94566053871660) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 6125039693076896153626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114554583) (lf 3539321)) (node (node (lf 10805813389) (lf 1144026463994478656) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196298398) (lf 7453313364872084783152) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 974931) (lf 10469965852))) (node (node (node (lf 1409392645) (lf 128657893703776) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 6493974564656153624584) (lf 31338833174537) (lf 31338833174537)) (lf 1679437) (lf 3277083)) (node (node (lf 1433745) (lf 1053944574500093992) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 7453367388276404027404) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1531272257522516036) (lf 3244369)) (node (node (lf 47832447049751) (lf 1144013269854847028) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416630964) (lf 7969930273233320935450) (lf 12416630964) (lf 12416630964)) (lf 123709622460577) (lf 983047)) (node (node (lf 1302683) (lf 119853479051328) (lf 1302683) (lf 1302683)) (lf 14161584323) (lf 8121147447) (lf 123156845821996))) (node (node (node (lf 7231862348606289805445) (lf 774704904525938716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 7969786148149640167432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449747535) (lf 3326247)) (node (node (lf 3288473609) (lf 117655797940264) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7010483405318030360596) (lf 12550824083) (lf 12550824083)) (lf 14430134423) (lf 3490139)) (node (node (lf 50029859659795) (lf 100062403756086) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015911276699) (lf 8781623044573571514400) (lf 105015911276699) (lf 105015911276699)) (lf 13208400242012121219110) (lf 100064886784054)) (node (node (lf 1008894837821505680) (lf 139646433280064) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13758931077) (lf 1040481) (lf 102266795671606))) (node (node (node (lf 221195) (lf 85768618377244) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 7674512144379207122956) (lf 11611234445) (lf 11611234445)) (lf 1513254010252525584) (lf 3424565)) (node (node (lf 1204243) (lf 918828887084367916) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 7969885233938512265236) (lf 34638307581975) (lf 34638307581975)) (lf 1794139) (lf 3162479)) (node (node (lf 18143888236565) (lf 102262634971194) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 8781478931584518651940) (lf 69823350956087) (lf 69823350956087)) (lf 13503584176538181550126) (lf 139646432968715)) (node (node (lf 12013887651) (lf 1008923972329013334) (lf 12013887651) (lf 12013887651)) (lf 14027382921) (lf 3178761) (lf 14362001472))))))
set_option maxRecDepth 524288 in
private def p24719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5320a9c06b02a5055603581548147021405140a1810a0282053c085014d05460358150829f01ac0a74bab810e2eaa0bac08702e905ce043817282f3021c0bc4ba580da2e92602c06b180931ee63d807299ab01fc081817f02c5334e2a6803299a31a04336c7070cd9320e11e8c82999f01ac0da814c8ce70a4407183ab057119963398664995b01ac0da8cac980b012c6024bb98a7a2ee2666c1b903b9332e0dc853b03bd332614882bc998f14ec0f043f380de0fca662c1b90a61330e296852f198312c428746978dc21a5a35cc6990d7132fe24784508c731c8431c465d80fa03641378041012117d600c85f50cb932f601783e49977021c0df8cb0845b01b41164cb9836a034262ecc5d04a52ebe0448bae996f0ab42c8461d88d6166a05bc61d016d196e02580690cb532d60278bb49967013c5ed446981f611a40684cb181f601ee23580d0804f009c010807a8bf717ec04a4cad995a0532657c06b029e32b600f8c048c531c043144cab8756073a654c08118a530a635385fe8c2f02dc61486168bd7018404185eb1929329e1dc8c8e987330e405b4c0b852a302a652c6a90d6b1c8c35a4ca381120a84068443b811610ea61dc2c301a11aae05b8c3b0285186e05b86170c361c8438985ff0d5601d400483e8887b022c21e4ca180da0a8c0684c9f98aa075264dc1af00fe326a64ec2ff1839326e0828c9985fe314a64bc0370129325622d806107720faa649c06107d519e63708679057d188631080b6992301840a14c8f8ac610a2646c6030d7d322e30b80b68e4b3034112470b8e4a1c2c2d44c898a661202643c061047200ec03946758c0619d2642c0dd047a0a3c60e4c8387560afa60ec06118861b8432e82230026001c60e4c4380c2181c31a8c42987330e411346958e021a52610c0b718420752640c2670589309661e863c8bdb006405b8c250bd919a6370866898ff01ac0e184db029d1a8638986a08d631a6435845fb8bf602da30cc619016d309e1a680b7184e058a63ec03900c203740bf80750c4a049263dcc55039d08ae0f8822a98f3018406a809100ea31de301860e849b0d341264c7581020932345c7250d1531ce034804d180931c636186990c29312e04280ed0506312a40fc7d9103e048c3ce45f58dc217d236cc7250db1187e30f80b68d8f1c943634c6f85960b92636c2cb06a531ae249859a98d30b2c1714c67837a0e9250ac5e51429301e0758c068c4b1894391860098cb11b40684c6388f214b22fbc0e90bed31860ae8c50981f01ac0e08c0e98bf03c40ee4c518596314262ec0b7184a1992331c7210cc5316e2f2890a98b314e42734c5783de157411446598e26196262ac64b0c071c4c3014c5380c602dc61d814898a30b8c5fc83528d131c9c3444c4f93c217744f1460d8e461832626c555182716a460986e4989701540504c498e46199261ccc390cb118c603286308cab069c0c0860b816e024c2fdc6170e42182a2fbc085009602822f5c6b1016e17ec31040778caa19742f585f70bfe1abc03b4c338c3602da03bcc3300ed311e38986aa988b197437086ae8c6307bc11245f180c6037c12380b70c2e186c2f585f10bfe18c4621c073000a0502339c7230ce53106026807a987f022c23380d0986f30dc05b4c3d8e2618c261dc63118731c4c30d4c378c3a2f240a04c358bee19e2619c00907d5301e042819b180d18b6390862c9863018c01d80dd185f01cc604c0b7181217fa115c2af00da0c1c115463f8e0218fa60ccc190ca930b60d6814098571c8432a463b8e4618ea614c5eb0d7611fa353c7210d4d309e31d8c258e461862611c64703a13086604864682ef021c0bb4c1f817a0b1232dc0e900f518ce31987010cb530760a08073183718b460cc7210bfd305e3248c158e461892609c7270e11086e044821a9787022c5e14c118bee197237bc7250ded303e184814c981b197405b85f70c3d086e15582628427084c010821a82f7021c0bd4c0b83de088a0bdc10f02f519c615c80b70ce230263908616980f014c0504c0581e201ea601c08702f50e7e23a8530873b0e7c065839c98030f742664bf997f21a225ffc1fb03fa16da5fec09b08ad061e0ae81868cfb1c9433e4bfb978a00ca5fcc7270cf52fde25284c08e1b1c342d446d7892e166a2fec5fd0dae140a36fc50506a61a3636f86e30d192fd63628bf38e4e1b5a5f8c0f705892fbe2828bed8b521b6c38c870c97d72fa42db467f8e3219fa5f4c02d005e15425f3c201055a09825f2c2ab04bd2f8e154826097c310cc2284bdf894612fa5eec4e309ba04625edc06901e601ea295c3c30a552f66045846f078610f25ebc10702652f56099802d042d2f4e32a87210ce12f4623a81c309c614a2348c7210d212f3e06080cd03bd2f3600480050002117426b83e902862f2e3568bc98e0218ca5e3c1b9176e171c2964bc583ea07dc2db4bc388e210f25e0c0f1177f06d40ee4bbd88f203425ddc10d09712ee62358bb7837214a25dac0f1176701a403d41e7820e04d20f0c1e7017a0782295c08b08de10da224c08b077a1122293c52b019a149a5d8c1b90a7a11ac29644498892119c21b4baf855a098a5d6c1f904bd1b9e39286e68937108c28344898912126c0684bab822e05d25d4c4ad095e00ca5d3c2cd06ee0d425d2c1f9055208ca5d1c4a70a05) (q (ReplayFast.packedGroup 6 0x2a8454a4abd95f6060c55e4aa19b9e2b7c0c18aa08d0f1a2c3434a95952a2c923bac5e30ee9375601b807518ee1c0a6e9cabb03022d5a6e8c5830b352cb6552818116592a5656881851529373e0bf818114ed2a8e0c18aa29b9b0aa46e5c1f9045937261518dc09b8f015c0524dc583fe08042db4dc381020a3430f4dc183e208b26dfc371014536f623083b907e232942144dbb8a7614ba6dcc463077215741f843ef8aba0fba6dbc0ed04f602926dac1bd06c205ca6d9c0f7036e03426d8c0f71b5f06e40684dad854209dc6d5c1f304bd36a62a385589b2b110c2208a789a1f36540db8d0e9a8f351c1f440198d7200626d3c0f901d629fa6d2c0370886024a6cac1b70736365405f81e49b4706b408281629b430a941cd4cd9808e33626cfc08905560342312c4bd0c4a01d26cec11506be300c28f839c9b3704040828a688c4b18940934d99822a300a355c0630d55365e02e80329b2b145c1ce4665851a0ae43328c749b270a340f68269049d36460de836105560e6a6c7c36117c936362a285549b171bc43724d898dce1552626c545189904f60848172826f04f400f81369b0f0f742694c01895630026c2c4ab0999360e2a986e90df1360607780a49aff1a141714d7d8956133a2d1c6c70dce154c2d184be9af712ac2684d79893215026bbc4a9099d35d616782f29ae72fe46374d7185560e8261dc2c11875076e2c580d083b3076c0ec80d09adf03dc0ee4d6d8246062a6b5c66f04e535a612c85729acf0b2c1aa4d6583e609826b1c083010235820c4c1cd031135862a385689abf12942834c6785560d846334d5d80ca1abc6238c111866003c1124d5b8106118c3714d59810a03ac0684d5780ae028a1c6c34d0719355621d843d077a115a0f1c0f903c5354e1f58c2900e5354623a81b309ba350428581db0a51353e0dc80f900f5353614883ab0709352e14883ab0c3e1a5c1c24d49807a0fac6a3cc2900e9351602580a29a8706ec08781729a83142c5d54d3f8b8e176a676c09119da074269ec11505a205ca69dc1bb029934e60d882ff028134de1f2840d099d34d608481b3031e05ca699c36f042534c606d8043088e025262bcc570c69334e2a78cd299f700bc1f943c799f607721e2c3c7078a16da697c6b107d1309e0408297184d31760408297069a3172696cc4904a534ae17f8101181618cc0a04d298952133236dc6ff0db6140a693c2a5058934962528502977f03dc5df4c1983d6321c60c82229a4711d41f94d218052053268fc06b0382034268ec53d03c9346e01b84471a3301d468bcc770125345603a86090d861202689c1c302993446223847e9a1f0dac0ee4d0d981e342e00f8bb2984718b46114d0983820a94184839a9a0f160c2ba4d0586d60e8265cc06b1971340e06581dc9a030a6461941e38a7a078a67fc1c5073533f61a681af02c533ee1b882c499f30a940e28cb0977b07145de4cf789f212a46004cf58a6a11f2679c3b507d133c62c280d099df1a642bd4ced8c1a19225dec2b3177933ae313860e99d318e40b24ce78c0601d2672c2cb06a1338e223809299c314d40e845f382862f242f94cdf81d60772628c6e30c4217fc3588c5099bb2f1410a4c5180e600241f4412598a2049266dc6e318451a3e34785a899b312f40934ca7828630940b24c9b87760fca10ccbc50431325e301807298fb037c63e4c93876a0faa648c6bb08f9323e2ec82b30745322e1a5839a878303bc22780a4877f0f041df85b6990b01cc60d8c2c98fb117c23f4c79809a2eca622cc45029d315e61a82ba988b172c18f4325833e028218ec31d0b5e0c92620cc4507d517ee03e85fa8e4b01943924c3980ca30e232ac0d70ca917ae23085ea80ef019c03b4c31835230c2126c08104992f56070847c8e4f020c64747238106329a390c29b19351c660338c568e27040c63e471180fa31e2387c05917a911a603784688e1b06a4648470783523212382c45d19251c0e03e8c9680e70184039407580c201d203cc06100f1058e03f816284470194111409580fa0252127c081049d059603f816482cf01fc0b343ed80ce0fb21f5c06707d5024603e8090884f020c21343e980ce0fa21f8c06707e10fbe03383ee84530194114422580ca0892113c065044d052603181488287018c0a1414580c605120a3c063028d05060318140884b020c212409380fa024a129c08104a510a6041842884a30204128470180d6310237fc7190e191ba638c86e88bdf1c4c2f746d18e261b42313c7130c4d1b8e3908c8a8bd31c842f446b38e421bfa34dc7210d651a3e34d868e8d0b1a6c342466f8d3619ba365c6e30d951bee38386fa8de71c1c37946eb8e0e1baa2fcc7270bf11bd639386f48de31c9c37846998d321c1236ac6990da91b0e34c86c28d4b1a6435246e18dc21c0a369c7010da51936380864c8d3f1c8c34f46538e46194a2d4c7110b511c2638785a88bf31c242d440198bf200622f9c5f3003117be2f780188bd317a400c4c7b81ba018463d4cd7869a06bc14b8384981701946054c2d820a018c6164cd5834e33525f3c08917cd2f8e0448be297cb02245f24437811610da054c0850151029604280a48873022c21c423380da08ca117c06d045d08c6036823084cb0224132425f8112097a130c08904c1098e0448262975b02245d6414d80d6) (ReplayFast.packedGroup 6 0x3a6275fc8930bce22126b3c4671acd3af61e78bde9d770acc2cd4eb98b8e16da75bc1cd10753a6e37c86e91bd9271e4e385e10bba27124e3c9c71d2b17945014e8f8d1a0d524d7c9af0bc23a524d7c9af0bca27ea627ce8f1d35285662785e11429283e5078eb58bc617942ee89d0941f3ad42f085e7141d3ad64f285df139d3ace4f085e714193ac67588e898bca3a22758c9510bc224f2757ceaf0bc6179449b4eaf9296179c49e4ead837a0e82755c6fb1ac13aa601182169d4f30ec2cd46ed8d961bb2752c1bb021e05d22d3c7170cfa1b1c17285a709813a8e09187a097772eec2db4d5f80660b7c25985b697eb12946af8bf5097d221e2ee88869d43048c3c84d6788e6166a5fccd6717f231a2347c5490d1d3a7e33f82e49d3b06cc0684e9b93e617944d24e998bca273274bc32f06761e9274ac5dd13593a4e2ee89d89d2307e415482649d1f179c3fe4e8d821204ea40ac4ef10293a2e65b859a9d13177449f4e878366077a69bc05d1a6d33b606b8cec984f06bc6134c5d835e317273bc0471ced3a160708e689c33038470c4e0380fa380a15fc0e7057d3a0e06e81d09b3b07146ce438d852e0e32695c1b11a5533ee23b8cfa8bd703842f54e738b6639ca5d3c041174d387611f8e1c87df11941f74ce381b6338a6d9c2a51b6536ee0dc8dba9a37036c68d424d852e0932393c4630e4d1c8e23087228e330a6438c4711806e1c42738c1fb1ce1398e02e8e6297c7116c5f14e5b837e396a740c1bf1c9538ee01f8e3a9c0306d40a74c8f838a323a69dc10f1a75078e0dc81e29a1b03cc686470381aa1c0a6b5c1bf1c0135060df8d4097cf15b45f34bad85522eb25b9c55d00ed297623c82ad01a1292e52e8a4b047a2dca52ec23504722972139c20d04e5358e0f882328dfb358c1068d6b0df939fe16b831e89f313e42664e7d86ea381273dc2a3046139e637386609cef12f40944e75805a007c10b461b8c36000c0088d469ce70d941b48be6864b03ac1924e71860a08ba737c1f1045d39b607780a69aa709a433940779aa601da721c479038a17642964df783de37da55ecabd16712a8e7218aa3164d39ae2e584e306450e7e26e839e9c03045c7004e698a6a1202733c1eb0536088a6a2c0e91a89399602681e690b7216c42f83cf10b9398e13b8e6183e6085209ec1bf0279397e06d845f0bf52f8e1db844108492dc60fc8be296cf2d9c11e8b709cbb03740394e5b88e2143429644318a9a10c42b843c781ee0f1a18dc08b00d60c6c1898bff0b6e0f2c0194e598b5616c45ff8e57854608b2612cc2502cd395602b80a09ca701fc08281ad0bd9383e2ae8e0e9ca306440514a6583d62992727c5391c9b13fc2944e4b8a1a05d2724c1a901c61aaa6e1cc750cd2370a723c2f51b21391625c85b69c8706140bf8a969c830da41624e3f8b5a16d41934e3d8a7607925b8c23916e138ee0c280d701250326064802503260d640b94ceb807e035c6754e3985fe1c1a5d3c26f0129289e1258ba68037009400d836d144d38de0f787248c630a543184c1984723062532c2351c2d289e1b881328e8329942228a268e6b1d042f287349c6b0dac0ba4e338d5a311c5e48c33001a050a32ac07f0ca938c635a86569c5f0a6c64e4e2d8cfa0ba2675c18519d538ae2198570946b027c22b4a2b8772109250dc36b1805286650c8a2b142e06045144a199432286c0c18a34943306140bf8a1899d7024c67581269aa7005c0038d529c5317641934e278a8a154a6a4c6c308fd321e64385ff04421b8a5c3c3b51a912d9e5b38243170d38961058b6494bf08d411c8a5e96cb2d946c64c138592082c2a28d8d0b86304a711c69f07a504e61b781389c4308a431981489c3f09dc1624e1d847a08e45b74e1b976600841194e198c0a1ab41f4800900e935360d58d4c9c2f0a3c392407780ee089270ac5b10b6a080a709c26506d20982708c1eb1c1f0a741124c97992e1afa706c0cd01820792705c0c1017e17642c84e09889a381e1de84369c0b17242ed4e03852603646194e018a16300a6ffc36b014137f60d68105029137ee1e585b69bf314342954df7852a08a2677c24f19de19aa6eccdd90af537d62db881b88e615ac1e584388dbb1bec36e47d59aaa114a39cc6f50cf51cbe3ea87990246206a395c72b0e72048c3974df380da08b401580d097df0b340ae8bee9be312a46f7c5cb0b6d37b62a385528b3f167c2d08dce9bd706dc6cf4d838a8e360c2b24de980662ea4267812b03b932f600f8cbc9bcf015c0544de597022e4c2b18b989aff151c2aa8b659afe1bba17cc2f916c9378e045808508a52b761dc85ec8e131c2436584be959f08346344a9d843e2cc254acadd159e060453a4a85953a2a541a68a849bc313ec2664ddf8aaa377637586809bb713dc6bb4dd98dc2187a56dcad7030229b2542c085010e2a1454a4acb811602142498452953b02245658a9d0302060c56d4a9d959602140448a7102fe2a72584c5470496159a39dc4230a051cc6045808716111cb6396873102461cea6ebc5470496108c2b44dcf89820b94366c6850d992c26255850e950b373c17f8ac3161206145424d21818634826e7c085010e2c7c5648185151d2c963758552964308246c64acb810a02240438a91164206145654adf8a8e1552550c08b0112341a54ac085010e))) (q (ReplayFast.packedGroup 6 0x50a7eac4090a813f4e6e2825e9fa311c42868e069f9f11c47034fcd9b8a2f9233ac67505713f2e12180729f93135c2794fc7806e01d21a9c2cd06a53f160df81729f87070c0a94ac188be1194560466583da09a4332467181020a341348670961f102c2a042f7962a0bdc5874fc18d4a1852670c0e519c13dd60878f749f7f11bc1e183f29f7b35741f587258022005c3924fbb877a3c627dcc4330a1d054608381509f6f0ac41184fb588b611fa7d9c5b10a1e0f2c78c4fb188e210da6b3cd670b0a15c2558c05d15611a3634685049f5f039c23f4fad832a05d27d5c061185d3ea601c810302fe03740b28f1500e939c673883f3078a00c4186822e9f4f117426b8cf280f703d403481c500f53e9607885409f47022415480d09f4311841dc83e89f3f040c0d381649a33111468c426384c6097c10085709f3b043c7404625807218927cdc3b5097a0f4a7ccc0ef08ce112c0518023086d3e5e2c185729f2b037c0394f938ade10e262ac0dd039e315403a45f9859617e2733c40d09a10c0e1668377060517d60f585f51ccd386622e8e18857f0a4c15f438d835e0e325d3c0d9174d3e460838e00990f01946434c3780c630da6a5c1ab1a9538ce0318e329f1f15746208e0e9f1b06a47b84f8b807a01d26a3ce1917921c3400a80051a8d3e260278bfa9f0f048c6374c6581f231920edc58903b53aee1528eba9f0b0a9c6d84f83810a022c22a4f81810e022c2874f678b5a16bc08c4f1781d202923c0c5dd0bca1e0278ac63b0c011f7e1bd87de93cb07141d04993932627924a3cf150f473d9c78b87a2866f0cdc4a34f7f926a0cec4644f738b0e3de42cd4271849609c27a8c5dd1ec51ce639c8566973710ec76d8f5096db124c22b4ab5836e3d740f24ab181163dca553caa717362ad41368b74954f2a9c134826f15612a9e553826b16d90b6616c8dee9efb02e406282c49ef70a841314def896237ba7bcc2a1054e15ca7bbc2a104bd3dd60dd814e983f032c60f4ce38086338a7b9c3bd00653dc608081429eb703b47ad4f6f8ac6093a7b6c3c9086d3dae191831f0382053a79dc0bd1e753da6157822c9ecf3c5c3e54f0b9e16143a7b2c2b30b21264e4c9837712dd1e9e1a687a68f670cf43d94c45988a0c7245cc33d066622e279bcf190a1d27f679b89fd13e13d466b3843a9dab020c2318ed49d2f3d4474b4f638bca203270ec1a90d5529664c0824b13c5291e52c8a471c3a2d8a7b0c3231ebf044c2db4f5d817e02f41d04f598aee161c12f42d585a60b5401942d985b23d627adcf4f0b350f0602b83c09e9f02fc060859094b33d3c52c4f5985b600ca7abc2b104593a5e4bf838312c1252e74b894a9e9f090c11a8a509e233d3c40549518b9612cc16d85b68cff2034788867f12a13c4619c8f109eab0ddc3fc4a599706387452c461b80ce186a78ac7db1e2a202a3d1c33d0f453d4e40587e706621ec27a8c37f06f6254a789c10b021a16da74bcf13139e0cec465494b929622bc19e893698bb07bc62e48a99d2e22a27a7c7fd09da1ffa6aac4930a8110ae2298d5508562f0a7a6cd1309cd3d2e639841a9e9317844a84f47817e02f41d14f458a82146c0ec4f438a8e15925b7ca47162a2d8c5b78b771c722d1a7a0c2c91e553cfe38b85ce9363129425189b09143082c4504f2d894612fa13acf2d04e93cf635a86bc9e7703042984f39872a162c2ed4f37894a129c4f746dd8dba126a414c4ef105136a66d482e2997f0f7465f48ef87b6134233fc8ef13c91566374867f05d20b8c08d85a50ab2134219bc9c5066e238276cced90dc93cd6638847c9e5f179c4844e9b9d363cba6e1c28d1b851b36276882689871b342614f1b9e3619ea453c20d114d36a66ee8da88bfb17f43724f338592171437f48a7914e23da798c5450e1515661e685589e5f151c2b34f2d8cde1bba795c20d1afd3ca610f855e9e4f11c42944f2588e637ec21e4f238dba1592790cc7908351bb626186ed1bd93c7e1068ed69247154c2a28922878b0f141f94dcf859212946e74f1d883a0f342284f1b97e6141278cc471087122a645483330f9522a6454833d12513c5e19c833b0f513c5619b87b09d833b043e387cb06661f6a789c339066e239a785c4710a5d3b0674b8f0b1d811f3e3e984ef0f9d3c4649f833d11653c3e060852885bb0b7416f80329e1b16fc2de89589e170ce419587e69d833b044b0480f905a108c4074f09824e305c0e84f0780a60282764c20d1d913c1646885e711cd3c0e2f389c49e0300bc01181329dff014c07680a09be30b5c6f84efd8bce224a77dc99f011e242a77cc5e710813bde2f287ca9deb014c22b4ef39bbe0ba2778c11b1af93bbe27484ce9ddb12ac775c05d00b2134273cce7904913b467688ade9dd30ad42cd4ee785ae0d92772c5af06c93b8e25289fd894627f2770c20d0416227a76fca070bce275a76ec5e30bca27225fac3cf17e9168e1e785a29d9f0f3c25fcecf0d9212fa76dc0c1019e0b12768cddd1da13b6625185f8914f082c4534ed785920b8a76ac1011c91212e2ee884a9da7178442648ef866e23ba768c2c906560b8a767c6eb1bd93b3602a80a89d970b2419782e29bf70f246fd4ec98416228a62dc5dd18b53b1e02a80a29d8b178c2f2887c910f17944434ec38416234a760c32d11a13ace7598e998bc6) (q (ReplayFast.packedGroup 6 0x1b47e5807314da00d40f8803d00660efc53c502f874e06c453a830b14cd40ae072806708b6020c8178a731b9640ac35f8c330352069c5338a69021e39a4818cc7f150140be2088d9514f203cc072845b08322ecc540801f19ea1afc6238fa11f4e1354533902d8386053a815cc471f42135481581a9034e299c7ba8a68a057372c033808308b6039437186bb0832039422d8a8119ea10446ca4dcb85160a341478a711b9629ba814ca730486039c1498dcd0576409e1348a709ca703c46d38a170486384601d90208ca70554533420f88be2a0a0a2ccb314de0a3c033841908222a0453c83b5028a32d45da8a6d006a105c0f5823514fe11740738fa71ca61aa43578a691892194c608822305ea0bfc53b820f1b2229c20a2c28f04760bec20b8a7f1f4e1ab43578bc91822051400982229967007454180f10562009e013822c803b15e400e8a67196638445394cb3882229e42328caf19e61abc60880f119662ecc53680211cae29bc14e855d03d608a417f8a77054a06de0db83c69c2303c45d980f1082229e4657846500d2008c0278a6d1c2229bc20b8cf314fe1aa462380e718921afc23f843f160206e42388f191f4640962b08d9314e1384611a8c6d0aba1abc6088e10803b3d5454180f1082206d41f3902514e632cc5da8a6d003a409c06783c6a04f01a46508ca314de2a7c0eb8a70a04b2a0c2328caf01e2104453c83b507d2311c35f81b501ce120429981e4995f13548128a67036a32ba812c4d720471064540502181c201ca80fc2ad08e615bc21c80311c2540761348235057533be14c8ceea03711c47f84e37810238da80cc2f5202f29c46c88a68a02b08d411e8a6d142e3fae6678f55882e29fa667c55d08ca039c6b98a17083232d45408a6b1cd21afc62383eb0772333c69bcd3714f93cbe2ae8465188e19641f580171c1d35ce073829d047a2dca03dc46108ba29f453f808b00f52f662868bd89a7729ac07e81ab177a29da64ecc9d14cd286e0dc850d14363a0269bc1a50352069c69b4d2d887e06946968a77035e06c469bca6914ce14347ce810f143534b623880ab016206942ec8f65074215842b7834b08fe29c469686bc999f0ee453e83b514f200441d9829301ce117403386210c3e185c34c8669087e333c2bd855d14de3f3c2848d3714da364c687cdcd14e134361218a6c999f10fc1dc8a7d0766158478c4c41875629da560c5d90745290e0d28a4314d6333c087815314d206bc53b8d0f017e3d1c1cd851706d60782521c1a71a7629a20ebc41114f2101420b8a7b158215741da8c41082229e4040829d00ca157438c8465076a0bd46568a6b03ae29d46868a77082e0fac5218a7e83af0bd46568a6b082229e41da80650662105c20c8a7f15020fac29a80e50d5a311c32686bf1866075c67a81a702fa2c047ce8a6898db15741da846507e1083e0f68269041e31d46b98c6c8c3b03440ed861c8f271e4c3cb84f10f3d3b7e4208b138bce202a557c5e31fd52a5676e8ede92373cbc48d4a9395262a52545c7910bca1e7a543c4dd09c22ffa3f4c7df1eaa20323efc7df0fd1264e74b8992839f03740e7426d950e09b41348a8a950f2a1c1358b128f772abc41147b58f761e2c09187b4a02715142814b01a0262c042228a7ea027111c2208a7c992f038464b8ada9a2311746884fb588ee3d5c01883f29cd311747344f8f88be2b5a791c19b1d45375606a8dd49d47014c09d4d1588822b6c2b18b1d8d7a1ad42134add80b604ea56dc4411f692b5e0708d14958f31c423f46ab8d5638cc00a83e88fbf1f7c3f04aaf9d461f72551c7ad0f5207343c44a9b822a05ca548c8ab1dc223323bac5e50ee91d9e125808b010a0224043808f155e2a44211815d0ecd1e065518f8e8efb17943c08aa10ef92a6627d8d78805700740158216944313ec267450388463c8c2814a1f95b62b1a2f6ca99163a060c56b415b88c22b720acc15902b617b250ec1831535031650f80c5143a09a451040c584d609b452240c3818a030c1cd50118112021c1c98ee6a01f022c0448576a01b12a427b84e69e6706040e84a57988e0faa521c6b11fbd287e50f8a4304de295a37cc4a708463ccc37c8564a01700bc25a8fc59f8a143a804cdcd1cb215ca764c50d176d2526080814491e722bc4a4820911e5245e7648917040e238a803c5a505c530a66148fa0a00b13cc2f184f4a0071a9c34e444f889e355a800c1b11ee13ffe0708f8a9ffb1f6c1068844907b13c441e4f9b808e3e6a7fdc2cb04960d5212ec25904ba0852794c5c31e513fe60848e809fef07142944ff584160cb41648d7e9fe70e640a74ff18792142421e4fef827a143a7f6c05301513fae2f288029f0b03c40ef4f1788f23e1233acfcb048619d2784c10103523c223fac04b1e2d17f61a685630fe9154e2528547079e154c21185fc9fcf376c27b805b09990d461c182cd06a11cee253873a95273f9c5498183164513e625484f89fd3124c2284fe7830a2a4a547c18502fe2a3a7f2c5dd10193f8e157823296e711945b94fe189ae3e327efc1ab01ca18827eec2ad04c90c0e2e1821f06052b6656c8a6e9f1f2a0456a818115c12b66564818115b12a7e53c8a6f14f611940f583b51f1d2a4e54f817f15253f2e01d8fca9fb700ec03a4fd9846208b41868bfe812300dc0484fd7820a) (ReplayFast.packedGroup 6 0x29c47ca8d5f187609826afca6f052a29c414d8a771f6a0d840178029004a007c16e8f95053a2a0c01680270ada3f2c2598d5f09ca04627e5c5d9208212dc2984fb594de009c14d8a77052a29c414e8a830bb235c27caca6f053a32be23c8a8298f7009c0a74c43829e299a349ca870d252c7622f847b14fa2c0482e8563076e2c72349c0311a4511a62b18a70870f117c232846314fe29ec53e808b08d101c62e88a6b03520bd406980b914e60ac4013807101fa0e1c53a830714ee32bc1d5838b0d26180c7ca438783520bd41588027048e0ec46218697070e31ec0a08bc90c0a3e567e58f8f9b8229b263dc1a901fe00146cd903b18f539660d88063044239647c785ff0c0618b40a3814109aa003469d8a831f6a29ec22e90351a1d3e3e11080749cb300ec71ecdc914d934ee22f829f18652efe0328a71010217fc371819394ee06c453381af14d206ac5358193177d295e11e8f9480bf29e453d83b508ba019c0458221004e11c42ca8a831a7629ac02f806901e60ea46508ca3054a29bc5388a770aba06ac52b903480bf022c2388595150629ec53c8027142e38f42ae8a6f1b920a8c6508e5914da017c6e68e7b045a29c40168c3120a60c6c5334e3d88ba08845c34d3b88f6009c00e80f71c7a106a620c221188239a453d4c4194f214d42028c41142e2a0c01e8f8e988314d40e3822108f601bc15a840507ee285c07e8a791f161814304864d0d8641740458d3b177a31040ea505d844211ec53e8b0108b611f282cc0dd00e9415e6e6822d14e207a47b7c2991edd3fc62ae8e339b9a29ba70dc0bf08e215bc7a78ff10ba637147094d539c660fa20decc111bed009e82b8a7f0442417453d802714de070c0e281bf14ce29dc53482ff037a285c6168d3997921814290c3f71f1629e20ded05d14f606f42018a80837b009c537905714fe06f40e28a770386299c0dc8a6b037e366c82e8a7b08b629f41e1845f1506088429a8d390c6e1b0c241843f0a56148423b41bd9aa6415c53f8221037a41840138a6f00ca415c53f82211c36069414d8c330cb20bfc1148013186d386e03f9058990b29cc3d3c5951505088607080e51c3506f682e8a7b037a101450b41bd837a009c537829b0442087453b8c850f4d06f682e8a7b037a0fdc53c41bd804e29bc03281a5007a3e2c0de85ff043e18b4371807f001a29a40a081bb14cd417682e9060a0bf00f453c505da0ae29fc22e802714de06940dc8a6b01ca07140df8a7714d2366c14d82ff20b9415e82b8417142d415e6a9905720c1416e2c98a82a0af009c5379057047a414282bc02714de069471780df81be41462cc8a72837b009c5378065034a30bc03f8a69037606f464e8a769ce3038c06f8e1b94d6007450b47a7838206f482b8a66870b037c1d382910cea0e14133826914e20d2c5d640278386009c70d87a71506299c202905e804f009c5334c859792181403c47a7a0a202f40108bb30f4d22765388a6d14e60a24134889c804f285c01380cb037e06e45348a6b01ba370482d8c85007629b270dc0bd0196386a013c0271ce1417e53d82f5003a29ac7aa80e520be354a013c0bd0196009a738ce7120c3070c5334e71838a06e47388a6aa0a3032c11647a78f4e354e0e28a768f4f285c0f8906103f229c40fd83751aa629ac0d98a6906ca1e9a6a9c1f914e2285c0f8906114da00ec06e80730c0e30d46a99050a0c329b41219050a0b70bd406582309ce3032c73882f5046139c650b80dd14ee0334065905b14da090c1228a7314ea1654541905f14f608b45438e70a0bf069414f8465037e29a46cd905d80fe30da82dc0cb1b8141660df8a68a0af30b45345055974a020453850538ae63fc265acbb3142d11de23b83f2996707040aa4caf85220a7c5398a8301f611b46504cad8b3229fa54fc45b076e109a0a2c01d14d603941f3841908222a0453c8a9f1cd201241da80e508ba019c35f86c3188e3e9c6798a6709aa37340e18a71010207b414c85ef0c4203fc8268154803b101453d801d1506414400e8a83028a11742c98a7e828b104453c8cb314de00745418dcb195e33cc0a286af14ce304465682f5196a07ac111823520a316545394cb5996a29b2827c3ab03a940761a681669c4306c403182ff1c4230cc6298659002608a2710c00d001e38825e9c0e705160abc1558a6f14e2333c80a8a6d0c622f4c80e463385160a8c1528a6f14ee07bc17f82290c6637f2826c1a903563d7e533831514ed32260888f5e986303cc50b80f714d603ec53f80d3017e30c45378c89209208b2825cc1b028d322606980f3142e03ec53f80f714d630c453780bf191229ec825822c991303dc53580f3142e06a4040806101f629fc06980c1017a351c7ed84d50bfe182430186e30d8640d414c8a7715061764644852ea097034c0798a1701f629fc07b8a6b186229bc01880c1150e0fca824c45b08ba29f453d8a871f7d30c604081a9052a08e460c8c311c5e0bd422f8a77208f323c5414c8b829a299a63ac28d04d2322c63a50458c5a2e9417a8315028e299a821c3fd14fd41060e285d90ade143c298503f880a40ac53d43a980d203cc06843878ba20bd41a5839314ee0ea41c3503d869640ee0be8172a07306ac14886e2a06f29a41a58172a06b020414b8c32a06711b42ec85390a5d365e1df8d96806b)))) (q (q (ReplayFast.packedGroup 6 0x46450b84b7096601c479d46418bb23cea31fc06514ce06b403f8d5f01fe30da2eac0250052009c6084163875e29ec0328a6700fe06b407f8d5f18a6135c54080630c3218ec6a5816314d605f46634581875e29ec0328a6700fe06b407f8d5f18a6135c54080630c3218ec67e834d02fa352c6638a6a8a430a941558a7314e239c411e8e368a03019453380250052009c28043af875e410a280ccf901f629dc65082ff14dd0ebe0328a6708f608842028a17075e02cc0d68a6907ee29e47c586090d8611fc21f8df9160111de01e8221192e11fc53e843f1bf10ebe017847507e601942028a170442135453380ff1a72050a1d4c36114e10e3673885208713314c126c2f5045d037e158823307e60bd426a8dfc816f190434b86690c7a19640f782ff049a088c15b8cd680cb00bc06f8a8300ca30e453d407783ca29aa032c07701be2a0c1588a6f055a29c40f7801f017e0a9c5398309021e29a41598a77069a04441b280b701fe00b444e806502ce1904334838880cb007c03b80bf01be2a0c1588a6f054e29cc6af8bb3142e019473880b7021e29a403f84ff071a180430c846108ba29f453f8a570892417a1c6c07701be2a0c15382b30222043c156836514d229dc538834d003e02fc53982b114de0c2444e81ef005a31241c4c24d04ce0852184c23d1969037e03b80df14e60a8c537810f14d20a9453b82a114e20d340888365061229ec2ae87f2861301dc06f8a73054629bc03280b7021e29a403f8d5f06122f7430c822120850c260878a6900ee037c53982a514ee0a84538834d054629bc0f780b7019e357c07f802f189218ec12981670ac2158c27f843d14f9037e0878a6900ee037c53782af14ee0aa4538834d0612285c0168111071a0d941c48a75074e22ea1c4c02d07110e361238a7507130c2c117430980ee02fc68540df81be08f480a8a1705fb101453d420f9ce215745328feb14d9037e06f845f08ca29fc0ebc3fd14f5037e73880b700ca043c534807f1abe30cc03b80cf005e037c7978a7a816f01dc06780bf021e29a46af802f004a00a405581a7035e29ac53b8bbd003a36cc1578a83142e29cc537823d01be2dcc53d4077805e01dc05b8a7b01bf138c1f940b781be2a0c05b8029004a009c03b80d101a63ed4537810f14d2357c2ae846503ae29ac0d38fbc83af034c0c6c01d16e6285a06fc0b700520094013807701a2034c0c68a771f6a29bc032810f14d201fc08981111abe00bc10782fd0ac20c2453e80df190616dc2b683a314e20bd40a581ef1816195c32c8c490d6a30cc129816103ad037e013818d01be29da184c56b01be16da17ec20f00ee06347b28a76841f06342ec8a7683af15842148477077229ea05bc029004a009c03b80d101a6063453b8fb514de01940878a6900fe357c05b8a7b07ee0ff42028a7914fe285c01e823f047a29d453983091b663d1c53581a720b217fc37185d9041d02de0148025004e01dc06880d3031a29dc7da8a6f00ca043c534807f1abe03fc01781d71506157480a846514e60ea46d980fb142e29ac53f823f034e29d405b861f0bd60c24684863f0dc229f41a58f4702ce174427f85810ac210f20ebcfb514de063453b85d9004e0e8c2ca830914e608ec53a40df8baa0c641d14077831a29dc7da8a6f0182037c03b82fd08ea29ec6578a71202a29cc0eb8a17047e29d47208d0885fb0bf423a8a7a85fb3ed453780df00ee29c465781ef1c1e157432f86b105fa0ee412ec47114f9037e1108a7f04ba037c50b425d84423d5203bc459031a29dc7da8a6f021e29a46af825d034e29ac23c8475003a2a0c53d8a170aba01dc11f8a7506030c24521425d88b2063453b8fb514de01940878a6900fe357c30f86e108f22a0c12e846f14f6157418085610af50c06016835704c90bf622c83ea84bb043c534807f1abe11647da8a6f00ca11e45418c33188e29f423a8a7b0aba0ee41f5418d84ba11e40148025004e034433b863f04ba11b40878a69035e3ed45378113022203fc017802d1906063453e8fc31c262f0c53884ff20390636017825d187229ec236810f14d201fc6af81af1f6a29bc0328111022600a4012802701a2320c31086b90cee1a5431f80ff005a0ee462e8e130b2229c42e885d3069a309c1c685b702ce0e2418082fd0a86140437f8645075e063262ec065004e158421484ff1f9616dc2b68c5c9f97174c27285309f8701942b0856f18bb31745384c83804e30e453d845d14fe320c2308a7c9907125c24f8f191036160c2db84e50a5d30e627184768cef0974236810f14d206bc7da8a6f00ca01fc6af80b70cee117422d8a7b14fa138c7df467784ba043c53481af00fe357c7da8a6f00ca11b405b8029004a009c22c80d10cee29fc6d38cb101ea29ac5398c83142d11b60128029004e034c11080d108da29fa12ec0250052009c12e8c1181a60884068846b14fd0976541810f14d206bc7da8a6f00ca01fc6af8bdd1866311c12e84d509c60fbc53d425d97ba00bc691825d14f508a6114801707d509767e18fb514de1574032810f14d201fc6af81af0c3e304400f802d05ea37dc1148c3914e207ac80a8e1314da29cc12e8dac97bb0444087846508c629ec53e8bdd1f7d357e6af828b1f6b00b41164f9586d22dc41b24d5f85160094014802d004e29bc147829514e6) (q (ReplayFast.packedGroup 6 0x2cc22c852f1c86135427f8c250e19019615882b314de38e453b4025805e0ebc53d807b14d2045408b802508b21194230845d150629f453f850d087a10dc2b585b70ba6123472d402580f629a40328a671abe03fc0128029004e05a40a480b71506083c23c80d1031a29fc6d38cbb14d63924539418d837a063453541bd837a05242ea801d142e089c358860900f1089e1d78a7b016e2a0c0de801d142e01945338d5f00c605a40a485d5041e314423c807b14d200bc7d083e914fa005c2868d2d086d06f605b8a83071229bc0128029031a29ac00e8f17142e08f4539418d829202dc541820f0baa05a40328a671abe03fc70e40b7829217540b4807b14d20ebc53d806514ce007c01281bd14e632ec53f80b714d6351c5ed8a16816f02dc0a48025037a29cc0b4838914de357c1d78a7b0aba00a400e8db1142e11c476d83ef047229f43578a6d0dc209dc234857a816f05241d78a7b071229bc2ae85d502d201945338d5f016e06a40c68a6a837b0ebc53d838914de15740a485d502d201945338d5f004a00a480a80b7035229ac00e8d4f142e35cc53f414982d20e2453783af14f601945338d5f044e05241148a830aba388453b82a5055629cc538901517a618c453f865f0d6236e46368a7d089229e20a4c0cf02d20e2453783af14f6019453380ff015608847388a7f14e6140415382a102922a0c53886350aba06f2114c169071229bc0328a671abe03fc15982ad14ee29c40d882ff1951089e0b4838914de01ec534806514ce357c07f850d14fa020c113822915060acc53b81b1193108a6113807b14d2143453e84ff02d20e2453783af14f601945338d5f0aba38846de8a770ac60aac5384227819e05a40328a6701fe02ac1108e7114fe29cc28082a7054205245418a710c5e1ad42904169871229bc1d78a7b00ca299c01384d509ae2a040b482211ce2175453f8a73019e14e428082a7054214a45418a710aba37dc718852082d30ebc53d806514ce135c54084d5071229bc03d8a69004a00a411381a9036229ac53b801d0a760fc450b8a8302d2353c53f8d7314e638346d841698a7602fc0678bb702d23a1a113c38914de0ebc53d822914ee089c15282ab056629cc5388a83010207bc2ae90151c2d089e113820f06122a0a113c06514ce0e24537822705ea08a453b83af14f6018c6af80270c421a642368c8f07462a0a236c2f50aba411a113c06514ce357c07f822684530194533838914de357c07f82ff044f089c1148a83041e30da114c38914de0ebc53d806514ce018c6af855d061230cc623865904510c261d78a7b07120c245374227871229bc1d78a7b044e020453882ad15060c262ae873c844f11b453980bf071229bc0328a6700c6357c00f8c330cb2089c54182ad14e20c246054227875e29ec6af855d202a089a236c38914de0ebc53d806514ce018c6af82a705422a0c538855d010230346fb43899f6a0aa453882b1150602046af82a314e639c40328a6700c60abc53b81b10c421ae429086e30c8e033c07f802d004e11b453583ab071206c426a85290a660752290c07b14d20ebc53d84ff0a1a1c8c53e446d9f6a0aa453880811abe0a8c5398e7100ca299c03182af14ee06c431086b905622a0c067807b14d20ebc53d846d09aa135c540853b07162edc53e84ff0e4511b67da82a314e639c40328a67055e29dc0d882a914e202046af80ff005a0e221f8c4790bb236ea1c5c4711d910936299847c841f01ec534802f005a02040418a7114fa11cc2b7826502e210f205bcd5d0e4a0fc203dc07b041e2a0c1268a6f00ca299c0d6807f075e29ec6af80ff004a00a401382a708da02dc06880fb14fe117461b82f505fe058e6478a76816f083c657407b80ca299c1268a6f00f60bfc53b82f514e602dc1078a83004e2b0203dca73016e093453783af14f6019453380250052009c0b18a770716116422e807b01a2369c50b870714d50e2e539816314ee39c41078a8300ca299c0d6807f075e29ec6af80ff004a00a40138c5309aa135c5408479177a17648198dbb083203f20b1c0b71ce2083c541824d14de019453381ad00fe0ebc53d80631abe0094014802d004e148430c861f0e4216040b186b50d2e135426b8a7106962a0423c826501a215842b78a7d077210a427f8f3b0a52174429d838b075629aa290c3af14f6019453380250052009c22c845d01a229fc07a8da7142e38e453540b79ce2083c541824d14de01940ab8f6714ce06b41d78a7b1abe03fc0178027019e0acc1568a7714e20bfc1a680b70b02059c230845d09fe29f453f843d0b1e14c463184b318b1083e1268a6f00ca299c0d6807f075e29ec6af855d08ca15fc3198a731ce2083c31f8a1705fe148453b46338afe033c1d78a7b049a29bc2ae806514ce06b407f802705420a945388a770c660d3417f84d509ae1c6431f8a810cae088431d8a7f1c9e059a2bfc5d500ca299c1268a6f0c7e0bfc53b83af14f611940d68d5f00fe018c30f86e10cd2157401383a3874617442bf463f875e29ec232863e8cd30ebc53d846500ca299c0d6807f1abe03fc17a85d5186d0936016824d1ce2395c539424d82ae19a40168fb505520abc1518a7114ee29cc12685808cd30ebc53d806514ce0094014802d004e1164232845d150629fc1588c65196208cc06882db01ea) (ReplayFast.packedGroup 6 0x3eac303902f186a0afa038c0b7055229c41588a8300ee39c400e8a1702be29b4038824714ea0ff420980b514f501c61548a7101020abc53b82b115060a2c738801d142e0ff42048a7b14f211941da803d00e63eac2ff81af03561a9c0388a6914d60fa453e853d09aa0e2a0afc03b048601cc3038c3500bd02de0368077003a285c01380b714fe30fc53e815f0443090c7c7415f816e29fc0368027083a11ac7d180d114e2164c54185630b2615d43a840b780ee0ad400e8a17004e3704536803b048640843038c35205232bc6f9405f851a017a03bca73016e01dc1158a6e80ef414453f8a73016e01bc013815f00ee117c22d8a8314fa0a9c04580d080ef29cc3d38a7300ee0974538829520a229fc110801d142e018417e8081186619646fb82f502be02dc0378025004e0a0453e808b01a20a941d2ca7705fe322a140ca7300ee0974538829520a229fc110801d142e018414082fd82be097453881ef14e602dc0378077004e02cc0c982a501a21654162808b1506099c53e856319dd057e0af8a728503158c0408dd884bb007450b825d047229b417e8a7284bb29cc05b806f004e097423a8ca284bb414453f8a73016e01bc03b802714e218c432c825d0e9e11d4068425d94e20204110801d142e018415382a5150629dc0c98d3a816f16640af8a7b00ee007450b802714fe088422e828114fa325462386bf016e29c40448ca114de165423f8a831b2a0a7412e8e63047229b205bc28114fa29ec53f815f004e0e9405b8a6e874b01dc00e8a17192a1aa462481ef052a17ac2ca8a8303263dbc1528c8087470bd417f86528503057c013808b194229bc53d801d142e16545418a7f053a097411f8a75047229b414082ed04250bf61508e1e84bb007450b822116e5057e76d826700ee11642ca8a8304f20a045388a6d03da33bc2b1825c80ef1654541815f14de157453d815f14de1654541829d07fa10041fb8a7908ea009c0378ca314e2007450b803d14fe0884540815f14de117c03b808b01a20a945df807480ef29fc0138b1d0a6614d403b415f995a373453880270b2a2a0c14c8081054637cc1158a7b003a285c6e48a6d007608b40f4845900c20094110847114fa0ee476d826720ae0da41b886670cd631240b985ef0d721864534815f0e4508ae151822a85772ffc116405f84d20aea027c2931865007617e805f14e6372c20b8a7f04420074535804f14ce408c18dc45d0352135c18d80110d55017e208841714fe0074535840514f640ac02f8a7c809f3d541c6801d14d6013c2718a7b205634da027c38d009e29cc20883a309c6017a1d1c01d14d640fc53e438d804a31ea027c04f071329ec0a2c025004e138c0a7404f809e104453c404f804a31fc1da801d14d611746e58221150214d40a28a750762013c0ea8a6f0c9e08ec33c414580ce00745358025004e053c0a68c0f09aa0bd453b83e907561ab4623864d0d2a30cc0e98d4d00fe05f481b404f9b9600745358a81205629f41da845d00ce08841d8831b14ce013c5368241028a2a0c7db8dcd209a19c4538431b8352135c6a9404f804a01a4045804f03e200cc1e4831b1cdd0c2622e8c9284ef29ec537827714da11e45418d73028a285a13bcccf195d08ae349822c8453009c23a82290546089c6f9422988ea29cc11483f309aa138c5438a67071a17fc316822f045a0bd41578147036229da114c22100620ecc1dd83c314f229f422d8dcd1eae29c468a8a82844f39ec6e48a6d007603dc53580fb14fe018406980bf209a089c53a824500e6180c1168dcd209229c481a8c311ebd089e17a830b060e299c72c8a76841f02fc6e08a6d044e17fc353820f017e370453682270c121b0c2ff86630b2629fc22e8fa107d229f41d9859514e629b406980c108fe10fc21c8e1b2049089e01d80d320b201cc535824301ee29ca107c025004e135426b8c42837b009401384d509ae299c18a8154831b08f4738860300f105a617a814c82cf29e401e823d192e29f430486c30bfe18b411e80251f7e0fdc26a8a79188229ac2718a6702ce050c50d8d9a82cf02cc0d6847714d1045e53381b1193902d623282931ce202d45388081022e29bc80a8b72822f2a041158e6f14ee0c2c53384d703621aaa05ac2931ce202d46e6901514dd02de1518df2816b2dcc719407b8356413a038c3b908c61a9c1f5855d14de3e8426a80670d36198c0418025004e01c453887230ac613fc03d8a73054608b40f4825306960d346018a6880f700940138e710dc606c462140718772118c3538ff107d501965358a1700ca01c42cb8a7280cb01ec0138065015b0a9c658407b811629f423081d680e301b405b8a6e80cb29ac50b8a7300ca116401380d1016e29bc03d8a77015a01c424482f514d60eac50b806501661164013852f0a5a045c26a85cb09fe12c46cd8a69028e2ffc31786350c761a5c61a816719ae0d2c53882650ada3f4c6f78267060a19cc1238a74815b29dc1d58a1700ca02b405a8d6314da19d45d29026822f116401381690a5d01ee5358a17016e29bc22c802700ca176408b852f00f605a672d8a7d08c229ec0a4ca87045901ee01384590bb214bc26a8065015a00946cd8a6900f60d2c38683a517920c3c18b83070c0a29d41238034822f009c24440b780ca009c3838e3905ea2b0453b407b8bb2))) (q (ReplayFast.packedGroup 6 0x29ac3838a7280cb003c53d904300bf003c05d8a7a801f01c4533806f003a11742328a7f1b4e0194541400d803a285c007800d14de017c039830714ea091c1228e3d14e501ce03780bf0461017e05a80770c0e30d40388a67035a29a4007800d14de02bc05b8a73004a04fc536805f00e629c202fc06f01a6017a09fc06f017e370205dc01d0452285a05ac00f001a29bc057807114ce01bc069801d142e01846178005007630dc53682f5027d02be012808100fe29c4534807383f236d41b88d8e801b007450b8027016a29b40f5806f01a602fc007800d00e617fc615822305ea198c0a28a7318ea29c4112807114ce02bc6c88c87035a29a2039c0b514da007450b803b001a01bc0698072816b0514539800d001e01c4533806f017e007450b8027015e02d40d681a914d229ac6d380770bfe182461586c3017629ec6b98a83191e176417a83a118160ea205dc06f00e2299c0d48a6b1b4e06b4534800d018202ec05c801d142e00946a8815f08ee29e20afc05d077600cc5e284e1193502d600680b500dd02be0388a6700de034c00e8a17010201fc0578a7114d2391c60e4145801a003c0388a6700de034c00e8a1701ee29ac0d48c1d05ea02dc040807f202d02de0388a6700de03dc53581a9016b034c00e815f142d0036007807114ce01bc069801d142e018411e823914e629b407d80f714fe29ac0d4800d0dc630cc2ff8c471f1602d453c8009000a30dc10f870504ed00360388a6700de03dc53581a9010201fc80c800c816b01bc069801d00ea285a007c07114ce01bc069801d142e018453b81b1001e29cc05b8a6f05fe306405a8a6c816f003c03c8a72801f02dc00e8a17001e090c11e816114da07c4537400f80de034c00e8a1700e2299c53b81b1001e38bc537400f816e007450b800f007629b409fc1f100de02fc119400f80e2299c53b81b1003a285c030806f01a630bc05b8a7700e2299c03780bf0102000c0078a71027e29b40f98161028a17fc61581671ac629ba0b3c2ff0445058603780bf003a285c11e823314dd051603780d3003a01cc50b413f816e01c45338a77003a285c121813f14de0bfc3a5413fa0aa02de53b80b7027e29ba0a0c53b071504fe09f80811a1d04fe17a807114ce06c403780d3017e007450b80610dc630cc2ff8647187a050403c813f14e629e4110825c828301c453381b100de034c00e8a1700c200940138a7f1b4e03ec5358a73185a0eac6a58a69207a073a09fc07114ce06c400e8a1700c201bc06986e30bfe0bd405d80b9004a11ec03c8a7301fa17c453a8305061a03247298a6c819307c46cb407980f201ba05bc2f500e2299c53b81b100de034c00e8a1700c238bc60c823d14da29cc05ac00d0dc630dc2ff800500e90036037807114ce034c00e8a170102003453881411cc62f2453c86051f1501e600e8227142d01c6038806f003a285c05a838d03de01e43538071071a13541f787a680f301bc00e8a1700e201e405ac22714dd01e62ff806f00e203ec53f838d09aa034c00e8a1700ee08e411f8a6d14ea3e2c53c8e6314e20fdc14a8a7b08ba186c180819280ef01bc069801d00f2285a038c38d03de29cc0388a6f051e007450b823d071a135403b85ff0d4e30ac05a80c9044a005c1f640b5871a135403b85ff0d4e29cc0388a6f051e007450b823d185600940138a7f08ba0fa400b8169044501de00e8a1714e608ac038ca73071a01bc06980b9003a285c0128027029a172c185831314ea091c03885ff006901c60a28a7b14e61a440138025029a0c2c53a831514ee01bc05f8dc114da40c400e8a170076091c14882f500de083c1c28a83015e413405a8da714d501be05b8a7b08ea02dc53d801d142e01dc0388a6f047a06340b08a67036229dc013806f1b3e29c40b382810bfe30ac605813f0f550a0600e8a1700ee01c4115ca6f047a39c403c4167845629fc05b8a7b003a285c03b807114de08f473884d9150201e41fb816683df138c53d418d845629fc0f780b714f601bc03b807114de0a3c00e8a17047a39c40128027031a29c41408a79007a09747d585ff0106003c6158a7d044611bc17a8d9f07490a0605b827787ee29ea0c6c1ef00ee01c4537828f003a285c7388061010230cc00e8a1700ee01c40c68a6e84bb00f4810422b816e075a0f7c0b714f6410c03b807114de0a3c738801d142e08f40b0811714ee02dc53d806f08be116c5418a7d01162ef20b0c0b7071103262ae905a816f02dc53f807700e229bc147801d142e08f47388b7320b502de1f3807700e229bc147801d142e08f473880271ae609dc22e8a83016e29c404482ad01a201ac53380c90e52057a064c1b1019229da05bc07114de007450b8077047a0a3c22e8d7315060f9c13b81ef016e29dc159822b0192299c68f8087011629a453e83b90bb23d940c685610cce1adc1298161085103261598027035a06a45348a6b010e0324068422b80e229bc040845d003a285c03b828f047a39c40afc0610dc617fc03c40b780e229bc0f7808108ba007450b8077051e08f47388061004a009c05b8c3318a2196426a83a3044502de22e801d142e01dc0388a6f051e08f401280270362299c05b82230cbe30ac2ff8a570012053c26a8d2e816f06c453382f5148501c603b80b7056201c477440b5803a285c22f8e712042) (q (ReplayFast.packedGroup 6 0x1161b4837102ee0db409b85d1075a037c0ae8b3b008a08c46ac837b07422af2022c36906da0dc41d680df02ba1cb40bb81370a821e047cc827f050e0a1407780d105162c9c59e8b37166a2cbc071804503da019c14087cb0f9a072408f815a8503019c091811d0ffa07240ad40df902e048c3e8406986d216041b8851902ee0db409b81870ba217542d484d500d20e747ae83a11ae20a9417a81dd05160acc2a087811f3215d406f83ad050205740bf883516a62d7c2b18b5c81bf2b8456a8ac515e62c1c581807f034e0414071846318a501a61b4858106e214640bb851506da04dc0c385d10baa16a426a826700d215040ee80d301e203ac07b8abd06f62b545628af31466037c1488aed05fe08f462b8dfc86f70eb41bd85650f950eb62ab87c881bf2b545628af3160a28cc00681af00c60a4401b822716060e9c72f85fb0e062c1c22e860f15fe30f454383c301bd0e9e21f84471c0e2bf2113c443074d01a61b4858106e205dc1b6813709aa2ec43c080851f3209fc143828507de03bc03480d10516089c1588575075a2b5457d8b07160617f457743ad850205fc5ac8b5d16a617f45af4281964e2c2c59e8b371daa2d02113c22705022c2c59c8b35165e2cdc59982351a550a0603f817f02062c345ac8b5d16922d545ad8b5100c60edc02282ff046a17d2113cae115aa2bec5748aef15e62bb411a822680d304dc034806d0e560a020c3c5d50b52160426a837106da0da428c851702ee061c2a083ad0be220e40ae861b1a5204dc3dd8ad48c37102c1f78a390f022a5c02d813301fe041c585870d1792181421445f1875a16a40c383690b020dc428c81770a2e175459385eb82ba20e21d6c3690a2e1fe20c3c58106d2145c1b885190bd617542d4836d03ba03ac07b81870ff10e9e22d85fa830f146428b8231074205dc4068187026e1eec55e83ad15e5061e0e381bb1bb62f5c0c38b3902ba3a520c3cddb023612a42668377030e25a42e583f72019061e165815d030e2cdc32283a71d3d17ae1b685170fb917561b885d50a2e1e822eac5e10f2116a62d485e10b52179428b884c8b5316041b8836d06d21e443e584f70ffa200409184a517ee1b145f987eb02ba14122c0c5110a3e283a2bfc37706a515ee2d982ae8adb2a6c5f581728ad7105422b456582461ff22abc78f02461fb229cc2650511148614d8297170114060888cb2875f069c1d744b1834e3ea218dc0e5063511fe0d4814688f703947344477885e402a181c331060511b60dc8d1c88d3117c7d7444f88c228aa21ec441153d0c5622e8cf283830c540e0442981aa3f1a1f8c17f1f3d075e0cd81d683d7063c0f541bb89523f9a0bdc1bb02f50fbe077844e87db01a47c442db85b63d821f5c2e1114d0f8e0758d56879303ac72840b58a1a02d21d8c05917f50ebe06b8f3287530a8c6d843a5826604dc02d8d84874706b47eb409184d602421c6c36b06e23dda1c5c50d17850e26156856f1ac90e162a284ed070a2f7a1c3c5451e510e1659286c887070274215437f9406057444d43518a46034218fc5c9063e3fcc1914313893213f213ac19d03c109b613a826d15110abe1908323055e0aea187cb81069a2e32186c4230dba1592185c2cd0e150c1622e847e8603010c1e98fc101250bf610686e70cfa401c2aa4035806a16c47dc42e799a615da15fcb6316ee0bfc58a42a9856607142ec8d04853b11746a3429583520742147c5450b8216a2140cafb15e62b145198ae11c722bb213bca630886298213ac08d04da2c441378b1a84bb00840168134846302fc681422b8f36207409187d6845303ac05341c183820abc1cd422781c60eac1a68664844b119c21b422399c2305c66c4221820618920adc08302b5083e1e786ec83df04240ba41eb821206cc0ba41d781d6028e02980a2839f082c77941bd8b0634fa07ec20b01fa0ba20c9c4331a0d06362a7803482d305a40c68a3f04722d2a0c6c243046a28f20b4cb45147608f45a1416786c235aa0b1c02d003e08520b0c2750aa9057e2c185da828b161c678413f9b12198208bc3e309a103f66ee8556819320f440e40bb811611c46d740b783663e12057c0af10822084275882e816b06fc79340b1837e300a057c0af0d9a2062057c4f1102901e603680c880ef0b2c1068ffb049609cc0c182e680e7189c0934071820a329a037c24b06a101962768ebc80bf0714297404f84b215da01ac4330aed009e07780a0804b04247d6401d81c6013a007c7df0fd20dfc1c187ea801b0074007800d00de009453980fd0526416a012c02500f229ba012c00d051e0a74642400f801a01bc00e8a1701ee29cc1478a6f00e6003403780f714e60a4453b828d14e20a4c541828f14de02c40078a7b00ee17fc82284d5037a0fc4540400f801a0a4453b828d14e20a3c53780b100de034c06080b9003a285c0128ba5061e0c5c1e284d5006a41142ff400d80e201bc069801d142e00340328027001e369c22f805f150629bc08b8162804f009c539801d142e08f40578a6e801f0074013806f01fa003400781d6815f009c539801d142e01ce09f8d0c804f003403780bf004e0e1c3d34065801a003c53d80b300e2299c03780d30182007450b82f500ca29bc039845b14fa0f0c1fb83f314f213548258f8a80e701c4533806f003a285c53f8da701f6) (ReplayFast.packedGroup 6 0x34a2283c2cd0496141a394c2d7038606fc7ca83268cd3160c33442ab82be07141c185831542057c2ea82ab0cf101de2a380770aa91c960ae86dd894e1b72391c2c916c9141e21184a702ba3a3c28343838a360e0a36ec6dd1bad064e24481928cd3057c33485d48dbf129c0ae86de8937057424d47218b6e3c9426284508e330b2c795427784ee1d04220844714491c3607680a686f71cd41bd45f18e6a17c2199c73506650ec639a83b086571cd419543a98e6a0ea2173c73505cd02ee39a80ba828b1cd40a2470b8e6a30fa384c7351b2d1c1e39a8ab0815b1cd4056461d8e6a18720edc73503b51c1639a8f1685b31cd416c42d58e6a0b5216ec73505b91c0e39a8dea8dff1cd465146ed8e6a36c2370c7351b3d1b5e39a8db28d9b1cd461d46c98e6a35620ecc73503b11b1639a8bbc8d6f1cd467c46af8e6a32c2068c73501a1122639a848880671cd401946ab8e6a2ea212cc2590ba90d467ba832083271cd47a240cd8e6a160c5508193019a1a64292825518761b5c1a846998b0610cc0c98e2b04c616ac34bc2ab02bd1a5673680a701da166a066c735019e030406683508d27168c79f43838e6a2b2c249851d1876166c2c1838303b51a460ae815a851f1a1414741f383e63e5a346c5af0b660b4c0af8be51f2d1a1e1328fdd0556176a192c4930a8210ac075832505ca19fe0118bc28bd72c8410482b70bd61bba33cc7350a36122475346698556098c2848fcc8bab341c3348f96869f151c21184a5079e175475e87090d920d3c75546778846360a33ac7351f7205c4219836105ce15d45de84970ce7025c22946718cd616da168c2df05a204ca337c7311f6619ae39a8cd2872b0e542c785da8cd315347d846658e6a02147518033175219861ed84cc85f3041c0a742f79912053a13bc27714450afe15f82f905ee2c5a32fc3b507a519665718a2d047a2b9232bc45d07d1194e27f81648c9f02ac03a463f98360e8a11dc23b148918d65bc8b630aba2dfa319c3cf070918c61218a5480ef1b9437786890cde1a1403b461b89562eaa2fec5b706c63f4a2fdc39302bd17d648b88f28bdb17b450f45f1810e3a722f6c5ed030a05fc54645eb8cde09c2008c6ab0022354a284c50908e23db22eac42317e9174622d844308fa31c404a45a989f6134a2c0c4a713450cce25b84b500650cc6198896d116a0cf44ae4331866623a419889d686670cd419988cc8aff15fc2c0886b066a22122c0c331067a21b22bfc84f10ae0ccc42845658bca230a2b1c5db0a61155e27684f111b9146622f84808a2b06e42a043f19af212647a543eb809e11cc6b443ad893e166a183c3071c090c361f88f1506190e9e2a782570ae50e8671a836486ff11cc7c9437b8112297217dd02d064d0be617d82f886f30fac4598209041623da1a9c05107c90d0e45185e311490cae78b85da861b00e472e430381020a3461942ff889e32947d04161856e08240b042e588a6395422842c3894e0b060ae830c854713ec6f08d790932134c2d685b518e6106c23a83c48377030406681dc80933e442a0401b8036012442085e703750a6e20b8456837701244054187926a219c0ae892c82b715fc343830282b302743ea414b8bce262a0a4c20b1195047e0df817680932abc00dc37106da047c00d85e50091037e23984368093046c6ed85171d6217844fd81231135006e00d811f03760ddc16685170b020dc41b6806d1e920cac172867b0d1201241a9406d8bca047a00dc11f0036145c2f085e512dd01ae1bb806a8037006c0c3836d06e2052c0ad8ddb0376160406f836d06e2052c0ad8ddb0a2e1eea00dc01b023e178428b81bb0b020dc42f587a08037006c27481490a3214542e584e70a2e12642da83690a820564193806d05460b0c6f9406d80da166c1588dc11ab2373414441599d760e820a4c149003613a41fb8d2882930dc428b811f06da0a0400d84e9093215040a483690b020dc428c81770a2e06ec17a811f06e20db41b481dd02b204dc0698f5d01ee28a45618acd15922b4411e829b06f23072140c5e10f7505260a482c10562089e24c859a81bf145c33f87a11072208c06f87dc83770da428b811f0bc21fe20c3c5e1023d056e09b81bb026505661b88c5e823f145c40685dd1015037e0ae84a51e3631ba035c15d094a01aa022c0450c9501ae346835280d314ac7b684e6809317841bf4045987a0e8a00dc5330b0213541b8836d06d2099c2d481870ba201140dd8ddb1a5204cc00d8f01005a00a407f810702120124585806908162ec451c8b2701ba1c340d48c3d0c9617840ea406980c634a40dd8541167e146428a82311bd235641d08db101a603c454b8b39166e28e414881b1006e089c59e8cf71c0d01260228ddb06e20db40dd8133020e16a469481870ba217541b48049046214641d083f7201a172c2ee8ec106863a5c5d040499a5215041fa8d290a820fbc6ed81bb0266041c80685cb1d820d0c6e94045830e17442ea85a90b020dc41b6836904ce04dc28c851502ee01a403584e3008a2b5457f807f00ce037c2a0878115c23e6413f8287050a0fbc0d38b0315de2ba45798afd08c20ee414681ed0092038c0ac8dc281bf019c1b4837102ee2b540358267046214f40ee8bc11ab20e8458280d301ee28cc55e800d08ba2bcc01b81af0522089c2fd83a71605))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce1a382f3106a07cc4b6c06f1dbd07ce2c181630fe607cc24789018b36312c6d6845700ba269a0f9c669044a16ac0f94835868e0bcc3f98835109e235e0378724909f213c2068900911b2a4c3cf4835868e0bcc41a854f042a017402a8b6d044920d61a382f303e6089446b8f971ee636aa3b4c41b1f4a1452347c9f3079e27aa169c99f04ba288a061c2d301861cf2119c9d7131a28444fa896d0ed2284c77185c3059a1a3a061c23301851f7e4808b6d0b063bfc1d680a0892b13ec6c383dd09f612545b6469784361a5c3c14787804202823c2c2b313c91e0e67f815e8ed325b4509898d144e247a3b3c9f70a9222323abcbcf176d10e621c8dfb0fbd0c862e4902d06411d263c387490ed21d5c3c187670f091d8677c88848967269c41a8576856312cc4bd40c39a42030c3a48769150a1d82119c2331fc60ac2442c909110a25844ce89bb12fe271428389e084372ebc10d85da86ef0ddc40540cf84be2f9406580cf0b1e158a512c0230042163c2c6825f086e15da4a8c5730aea153421b43778fee0ddc3f3487b8bca201243ac3bf1c8904d6029813490070dbc2898324870b178c2f28c4f152a26cc401838513950d3e4a88879110621d443b887f069e21ea511c5511775287e0a285729437022c05c848f05c9279e50d900e886b00cc21a82e6844b160c11286690b3616ac7bb8f9691af124c24388d71f2e16ac7fb815e91af235c6d542258cd208944f347318822133222acf3b0a29009e1ed8dfb004e1152335c7310cd528762a2855e804f009c2284a1b8b623e0233fc67f08a128662f287ea942f3d3c1d6466b8cd61272504c48f1199280e02d805316d9145628a81dd0a8127ee662854093cf16ac4f349f1839a202a4f7ced31015279e7ac85708e4b21243cf882f106e1fdc42288130e4a1f124ecc3c50835223644689f1130e279c16189ee8253040409449d59022178c40948b5916a28624b4c96911d926d610f879a916b17b411c88b4936339844d3c5730aea022c33546318c62297c526823d16e918c65c5863116d52696553878a9343035c610499f805e008c09a423f848e091411f8b60801b00e401b800c932b03740ea496991aa108c4704917893235e428a8d6e92032f0c7f4484f9aaa124c427851519bd230e46189a6873f134c266849907e214541cf48c389da26d2459c6e70dee37b478e8f42909f124c21545cd895617341de850e8b7716ec2de89b6900726541e789a4892b301c05084950a810ac615885da8d2713b434947cb9aaa301c5b647b781c201d233fcfbf083516064d885808b9b12ac79b406f80de1f82278c3dd122d01be33f85e50b9a13c403745cd8bca20143db85cd00dd1ede0378aaf10061edc2748f410f960dbc3c885dd101a2a6428e851b0a2608c419286c9087620043fd8423011e0d1c55c47958f2e13bc3ca480386da17943e587a91fea2012278cf110ffa13c44b4880280df01bc3f0c5e510111a2e1058ed680df01bc33fc5e50fc1168617185a10b9d0d5675087fc866339ec151cfb70b3501be2df899f05460cc42e787170d1624044ea867f06ce179443f8979109e01bc166835513b2057428989be8cff3b74151c5e513aa24044cf85bf1342173c38b86e70dee2b7c6f683cd06ce178c4fd82a311862db42498fe9083a3d0c6b085790b3603b42ee80a11166144c33f42a38b7e26842e787170dce2b7c2f189fb1bda0f3427b82a293f7240c10488ca93ab0db44cf490186de267a461c8c30412240434988fe9187231434988c293430cd43d4499f8bca20142df88a90b9e1c5c3738adf0f96082c3d449979dc22a4410488f092f72fa475c481d903a04d24b7c5dd133d25a628b8fe492cf0394784495186de0d9c4374917891a378480d845091df1e6475b88048e53035447741178b6a045a1c8c3910e510e0e28983828a33039c28c409181aa024247bc47120a520c60728830853b037414e446d81f211b2280c3110a0123ce22d8d14839f0cec0e748ef80863462471c03919cd237607190389063117467a47ed8bba20c221cc7df0fda10e241dc05b07c91d462ee87508e7b16d4477811785a61cf408b82d48b0316044d04829905220ea46bc0cb0a51233e2f28f10919b0f7422b472d8e5a238a45cc3e100b2134a45acad9151e287458f489b8b76226a459ca591215229e45c88d3066a258a451c5e50bba258a44ec08f1549226e2de85bf12cd221e2f18a0880df24144ea806f12f1213e48289d5049625e2421c107205920f62de85bb0bca26da41cc5e50bc6240a41ac58d086d1f765498ec48b170e5c2c58e048aaf155c3ee48318bca3bec4434823892e121c068450393a6269c4da89d5132e26fc25185490a051e9e4db89db133226a44bd87a7138120765f48f12902f1794749481597d225423fcc5e7119d1fce018802304291fb623887de8fd3098c2ba47df89563fba24ec4ab0b6d122e245849d01a11f7646b84ef11b11f461cb80d08f9b0e3c1c880d08f9317742f288d28f77177446947a78b7a0d3a39ec1310e790d4616b8e7f06a23e523d0cbf10a811d4641884ed10451d3e0ec8d788e9720c42778842843312ac10c4741838a034239ec12d00651cd616b8393064e14747ba814f06ca00b470942199dda0862396c5e711990b6e16d8f6a8e57042409a44c3894a130c63744f789ee) (q (ReplayFast.packedGroup 6 0x5446ba836d0b9216c428e82f70b160b3c28d8513175613ec1898f6d1f2e0ca427484a1081a10640db84b90062008c05441b780d614740a885131756172428d8f6d0b62033c7cb858b05ee0db46ba832909420b3c016801f015308b4054832703e606dc13b41f386da089c2bc82250582202c3b3884510923b3c0f987b90bd627b2112c2390bca20142a287a6842b15cc51284b282a3054403582cf0b9216dc1128bc506da1fcc10a855100aa01745b68476844b0544112865b08220a6a112c06b0b9205441b6834f099e08941a180cf015e11dc2c581e104d2307c162856d01da1e043ce878b0f121e643c8879b0bd61e3a134c0af03c218c4551854916922d4c1348b5488ef0334348434380d60db4289851d0b160c9456583c708ed089603585c917fe3d5c18340c7894614a416280c70c3905460a8836d00d6172416781630b1637041768f6a82a301ac16785c90b6e08945f481511f6614347e2415180d60b3c2e485b7069e133c112848b06da02bc0f0811f0686154401181508687047c1a784cf09160db405781e100420546054878102a2122c1a7806b099e0b3c2e485b7044a15341b680a91aea162c7ec80af019e0d0c5d980f3154e216c42e885f097e218a1a1c36d00d6172416783430b323b6c4ec4343954e18c41a1454d877e0f940108550844b01ac1a7848b06da133c05781e1059e17242db80cf0a9e153411285831a0e1a5428687811515122e03582cf0b9216dc289857f178a122a2bfc34f00d6147428982cf0b9216dc6ba836d0b1619a41e38be9029e089c7ec8e28869f01ac2e4857f069e2ffc7ab8f690bb515fe2068e6709fa157e246806b0a3a172416784511f062db42c5851b01a203b428984771e4a166a1a7c06b0b920d3c5e28e6709fa0b3c2db851309170db43f982250aa10d3e035836d1cce13f416785c90b6e144c3348be90916157c20c834e8abf176434a434f80d6399c27e85c906da144c2748669023e14ec13bc7250bca16ec1a788b50f5108e61b685e5100a16ec3d385cf0e2e1c6c37386f30aaa157c3d48209047209dc47f4549913e179445244a3817a3c3a183c06b060e35d2245c5c918fe0c9a1e3cf7d078e1abc2a04229845239b42a0442380a22ed458742638eea1d2210dc8370846204a067c36d06ce033c03585c90435033e251806b0916033c2c580cd0b06142413140cf80d6122c2e480cf005a00c425c806b0b92361c33444a380d6122c25184ab0a2613f2251c06b09161724067802d006212e424ac06b0b9213ec3488668891717247e68fd30b1e3812035c36700d512263b087b0846b2d9c529823514b511de2c1848b0b350bce2ec86788583236c452885711aa25a4474808f079e2afa00cc3b90032113a0aec58f0b1a03420a5c9f3140e28344ff868f1e5901ae1b7806b0a3e01ac160806f0a2e052c3fb806f1ea60d1c08f815c858301ac2e38783037a160c16082a505d7123c2cd42cd9b8a1a1a0aecebf03c227c4591815d1e050b062e3823386da19a20f9c987130a3b3c4c6415182a22224253888a822f045c3f8406b86da01aa0b9c5490581056e244854082a31294251888e8297262c4e78a0111ce224c0ae815a822f13bc3f740c38bca256a035c1510b6a0bcc0b9806f00d6030c23b8f81022e170a061c1510b5e0bcc0b9806b00de052c3ab82eb018501ae0b9806f05e60544289851b09262b2c17587d50e7a023411982cd03e62124035854702c10bce179817312d90bce28988d702e71a340a8c15105e612540b98ede859b275c46882cd135905ce0378699070905461798edf02e61efc179849502a204c4096806f0b0608bc33588350bae17942f18edd1196240c4ad8209057d12561798495029615fa24ac2f30f7e05cc2bf82f10d2201bc7a9848f1412196c77f859b1f6e291c3d842f38a2605cc24a899f05e6213c24c85831406166c3ef840d122d0bce3df849502e609744cf8fed044a0bca24ac173026212543df81731fda0bcc283c6690d2e16b47e78de085e701bc7a98813110a141c3e28b9b10920adc4198e7b1ef61cec12582f310e51cee556873b173920ce5cf8ab30e77108c39d47bf85de05ca3dec5cf0e2e1b9c1048b2115be221a3d6c82904121eae3df84ef0f791d863d684ef0f55052e348814a8e77224404789e88e1b1b9c36c870d1bda248a386c91d121a244c39d89108aaf155c48d414b80de313c3b08a9502960b3616689088a0f141c45245c3989e246c54a87610aae0b364b089dd137625fc16685c30a8a3b6459045578bce262c3868a0c845f08bc5d281fd1f2d13ae2ab88e711be13ac46d46978b06341c2b885ab0d2d056e4b58a0b02b6262a3b0c06f1e09052e037814a8e1b282c2f58a068d23160c247859b1db6307c294457f8afe01bc3b0457f8b0619a42d58f970ae211c47d885290062032c12f414b80d63bf40a585e7140225ac3488a0a8a0f2384476885711be22dc460850711a901ae47088db10ae22dc03588c085e7263c4a98989130a264410f8423011e2e243868aaa83e7229447c892511fa2194348891482e707cc1a382f30a2625b40b181e11cde160c34c8ecd0a4a05cc41a8eed09fa02bc41987810afd20d60b189b09067078455d8b9715ee2d5c5518185136a1e323b3c76713f11bd641485e3107e2b7c37286f50fe21efc4088dd71065) (ReplayFast.packedGroup 6 0x8ba047c0cf018e0b0c16b8f510b920e4c10785e50bc6381423c82c507220b4c7578ec5011e14a46f882b102ea39ca047c4ab093a147c1b48fb31206055c04782fd041a1c5c2ac82330c8a13a4778818a85a7031c2e483910726381416b851305a628842db81ef1ce50b4e1c985c905ae12bc30d83a11f2a0ab414d42c5818e080e1c98202841f0b0c0638f510726172416285e50bc638142bc815f041e313c75983850aa6147c4de420f8a2e144c2c085bb05a6083c4d489ab2026268a107c1230d26083c4dc42d390ee1a4c43c42c59ea2179475789310a2e24cc2dd86928587179416d82d305860b142f1880905ee25dc16581491afd0bde40485470a2e1fac1658d7f04160bdc6f686e50dde1bac342871b18de046c2dd85f90b9e128477742f78a2e0f342d48de102361284637867b0bf216f446342db8bca0b4c16182c505b60b2c17b8d7f041621441838ded0dde1a147c388c4860f0f3c46242f79d6626ac4418513079e048c26189c285b725f443789730a8e0f3c09180fd11750b4e2f282c5058617744c089e305963b0c6bf42c38bca0b143ec8547018e1d6c433892d0bba24fc16988f11d5e147428b85130b16146c3668933126a0344161857907590b4e49685dd127e3abc28b8513126624d40c386dc858b17942b080c705b60dcc2f185dd0efa0b4c10582f7058a0b2c5b285c90b16057c1cc82f313950bde2ee898105960bbe5b289de858b15843be85e3058a25da16dc561018e0dcc2f1877d0f7617242c1858b02be0e6433c88ca85a724fc75782c58a3a160c117c58b0cf1031e16980c711520cd403588a2818f179406382d312de2554013892f04160b245b28998818f179416d85bf05a601bc2ee80c704160b241628b650d021a14375871f0aaa156c2e78543079a0f3c27489df0b0615c44d485090999031e16d82d300de031c01383411d5e144c2c1893b045e089c10f8b6304120bbc47840c78bba24fc1b3836d018d0b6e037875f0bba258c2f1895b0b06144c28b8f0d12b21a4c4ab84991532146c2ea859b05421bb2169c2d3115201ac3e442d38aca179416982e1068201bc2ee88d30bc6232c2c1851305b6089c177c2790ba90b6e4288a91113e1a5444e42d38bca22ac03587ba84d317944518eb113be09a448542cf89da250a162c32d0d150b062d888f6855f12b4330429b8a2e1cd213bc0530cc909b61db88f284d30834391426389da05ca027c04f07d610da12ec83f09de20b211cc3cf0ab508d66c2839e846720f42e7422981b61742112c0cf0f45085625181da840717240af41fd8a1215c20f9cb67046a29220adc4fb02b507062d8857a836f10347ea41738246167c2d385ce82a316647bc87a082972fc450b40cf8bba033a098c02702531ecc40640cf804e3d8a063c027073a0d1c7a889931ea61f144228b7704121ec2062ca0f004f0dbc0138517155e3b7a054c40f04ed009e1b380a905e201ac2c580a9004e0974116836d018e02a4013806b0b9203142478477103a016c77a40c580d60b3c2e480a9004e097406280c7019e057c7cb83990b620bbc17c82ae819f02a44cf883b09fa01ac2c585c9059e2074169804d0a4609a41e282c501f6106a063c0a900d61724167851d05f20bbc191402780d602a4167812d0262033c1b682ef063e0c845d683990382009c1b6806b059e1724177858b055e12ac063402786da01ac16785c9004e2b2c01981fd09f612747cb8324819f02a403582cf0b92033c21c812d0b1604a41168bff098e13241b6814b02a20e640634151859e0bbc190414b8b920b3c28d83c507e104a603582cf0b9202a409682ef1ed5033e098812d0cd608ca062c25f17ca0c9c06582f881530d9c1b680c502a216c40678f970152200c5578f050aae202a062c36d018a04a40a885b1019e3e5c05783851626052a094c0c500d602a40a885b1019e172416784ab095e162c7cb8129040a3b346e082db065205cc37a872482e705e40f0878103e63afa094c1510b62033c7cb84ab095e05e406281e10152134c6f3812909121c943d685ed0f2904a60548151019e031425584af02f201ac16784d31bce07843c085b11f2e04a413183e104061aaa0b1c7ab0f8904a618385951349031605481510b6201ac2e482cf0a26146c1e280c5036e12643b440c58152144c0a880cf02c6128426983cd018a0814392887b0ab61b945f985e510021fec404879109361faa062c0a909a60f34035851d045212ec2e482cf0a360f142c580cf02a216c417b81630a26047c29984a105ea0b846ba8329078e108c11385790bb20c9c6f980d3042a03140b98224818b09b4062800d00ea17fc30086050c5a30543698c2d1f9204a45694215954e0854112c91f124e243c33b8914842b179438685bb1e7d05ce2f2817282c716c4284857681530db40a8816309fa12bc25580a9019e01ac1678215047217242c582251b820ca47b54215819e05442d88f9682c70db40b141738ff620243c88807100205cc3f541638152054427d87f302c6144c25c40a982a2033c05484fd0472085213bc65b0ad508e626284ab06da16c403585c9059e1254209872111ee114210ac151015213f425784ab095a01ac1b68d75065216c40678215044b13a439281f39072178c2f28edd0b761ef446540a9815210342af41b7997a21d2054c06b019e))) (q (ReplayFast.packedGroup 6 0x2aa40788b4d06122e5c04a8b9501720f545c7805101de10fc2218b93077a14247dd8fcf06a213fc5988181034e12440b280ff020a19c458c84e52059124632186c308f503be04a8b9508ba03c45a680e915520c245cb80bd10621afc35e8c470d6a183471d8aeb091600241f484d509ae03ba245c0e9155203c45a68e3b15d6034c05e8093091605f4244c18109fe07bc59843d581e22d340748aa9012a2e540698447008620c435f86bd188e1a843068fa70cbe3e6c0498b1909762bac0be8e64861310642448aa9012a2e542008b91018202fc05c8a5109222d34376849d0856120410280b9018202fc5a686ed170602545ca8037076a12943078615188e1a84361831506120f5423485c1143a362c6c644a58a7600dc069809302fa0782250cd490c1110ae5c18b63085631dc5d3449d89122aa404a8b95088e1202248caa914a202545ca845d01a610d432586bf1a222e3c248847d075e10fc221849b966212567e88b928923025429b8b948917034c05e8e3b0126113c1f5448988020e24240c40d171d11de26a84db053a2c621c4c0e914a22e44069803d00ea17fc30486030d8602545ca86a7062a13540758b4d01da2e0c22e806701a62b6c2408b930a6602d4598807f034e237400e8303171a2e641c48b808873099c137826b16c62e0402e8e6086ff10fc223837f077a2e3a21ac603085110c62ff84288857294419a8e1116c5108e0c08b3087e702545ca80d309010fc61fb8b8e87d72bac1f0c0fb17250f1e0c28c231f190e262b78e0a85f30fdc5c840fb82fa060459881091c9503e67408b3081eb37545d3826704d62d8c1c48b8081df0be458c4095812a164c5cc409581f603d40778aa901f22d34528803720b2180c0308b83012a2cc40d38e0308ca0ae61fe8b90812b180430685ff05722e3c07d8b83052603d4528806101de2aa401b807d01f22d3406983c711ba1b8c5c681a91632043c04a8445172614347ce817b02fa02441b08b80812b0254049826b02fa36d45c043c788ca118c5c88b93092237e2194cff916610ae607d8b83052603d4528806101de2aa401b807d01f22d3406983f51722119482c85ff0c02181c46e86e30c1a30d45c681a703522cc458c832916c6197413781c9066a0ae2194c10f0172344c7ba85cb06220ca438443c589b62c621cfc6bb1d090bee2e482fa873b39e45904119837608c42f88cb90231006604180188667143c70a833287331b841bd8562870f05c421a438581ba336a1a8c50d1f610d3e235874085b30204680414f84961ce4637400d801a01d20a6c14f05b205321a3c2dd06c90d0e2db8bc5022a1c1a19ec06701061184619433b8d860c1219cc107077e0ec219bc997152224e41038904866b08dc523432d9db6359a117c493045e166a194c4df09ca2f12193c3231e7a2f8a192c0bf017a0e6a191c45b08822f52190c35f1b310c7e01e80751ffe03745a7431388321cc2183cffd0f890bde73384ce846b0cdc7bf8339046908fe4118456847708ec11f42ef89261f52176c225128e0b9e01389ee848f1a242bc8e7d19c909166a08bfe8483179c2fa423f95ca091c516423b848209145174237846e08fc11d8a40846f090411b8245149d09fe28b827e85b704bc1f084d085a704cc6bd42b59eea070c15a4077841a01da162ce1509990b0e2e485fb0cd10ad62558f0a84ff17241c9835084d3127c04d842a84b3400c32f42498f5e0cec3eb4235867a22b2113cdd102be0714411415182a206f61b8800e82a3123c007836b00de003c0de8f51159637442c185170a26307c76d81511b4210340af82270b561bfc50f41bd801e01bc5078dd1183e3b6c1b586991b4206f4294422789222ff20c3c7190f9d04fe1d8806b80623aa2007c13f0bba003c03588a6827f22a4007c00f00d617742f287c91146283c1b6890b0412277c0668545043e1b9409f82490de20ad41c38579044d03364ef88d31642242a007c23506d2003c0378187019a08d41c1801b0bc6226c2f2897712b621f44de89cb136615142538bee830f283c0078187001e01bc11a816d138e26bc75885dd0bca228c25288d31826277a0b6cacb092610cc5f0845300ae0274142827f0b3600d4173816d028908d611a88391d5e17942f1820d058503365508583019a38ac2d885ab0cea057a11ac00f046a0f7427d87cb0b5108d611a800f00de160c249859b0a2e4024218825906823b6c1f981370f6a2bd457c8aeb0aba1f0a0a8cc1f1db6054212cc5830926166c289851715423b6c60f85e504b21c5c11984e902a335540a886d70b56158a12cc6e705fa22ac590893a846b1774134422f8af222ca0fec69b1921061e1ee81fc801f061c1b68187004e023c76685dd0fda229c1b382ed073a003c55b41fd89f608d20c3c5e511521774117808f040a061c2f1825903fa0b0e4ad82c904c72d944e541fd80de084c10285830a2e0e9c0fe821700b2017426882c305922d944d48263136d0b0e4ab826312b1096645182c905dd061e03785dd011e24fc4948eaf0a26084c73a83411156096449d8e6f030e05e454e422f90ce08bc433808f040a21ac1648b65110108be197878c80cb1b2c03241fd8b6207f2047c5e5011e2012107c01b06e504c628e815d1c0a146c3e8408f8bba023c0988946811f023c0c5c5e50ff5031e28e85831542) (q (ReplayFast.packedGroup 6 0x3cc0748b831552111c671805f0c26185461a86c308d22e641548b8d07563322000c1ef14a2051c0f78a5101d22aa40798b830076000c0608b4d03fe02545ca80d3017a14d4020817d030203ec5988b9300be2a6c22d822906960d8c00080071b862e02020c1ef14a203a4554803b000603045a681ff012a2e5467086510d86017402083bb077a2e445c984431061017604a8b9501822d3401d800303fe3384324860d0a6a07bc52880e9155203cc5c180d319da024c02e8443077a2e4a0ffc1ab03522e340fec501163101060748aa9007616bc2da80b9008200fc5b18aeb02160fb20f7c0c1169a02545ca81ef163210345cb81f505f103ee0c280fa83eb135c14e41ef800600ec088902c818307bc5c780b9018202fc3768b83017a1b2455480f114a200ec2d785b5012a2e5421485ff0cc60dfc21f844317260ef41a88f191662158402e871103062bac085805b00660ec40ff8b631b262e0202ec03b017e02e4133826f04d62d8c5c081f500ba0b7412f41ef8172030405f86ed170602f43648aa901e2294401d85af0b6a02545ca844703de2cc468d8dd50306099c1378aeb16c6016466e41ef817a02fc06086c9155202545ca844701721bb45c180f114a2017c6ea40ef89fe0c2202fc03b0b6616bc2da80bf04ce09ac02f4003807602545ca84d500062e3c0778a511ffe17fc30286090d4e18b434d864d0d860c545c884d909c62e5c58c81ef07462e3459890010362045457581fd169a07ac27f850d06132f8c5c941fd8a6a3a0c191817d1d022e4a077c003171e135401d8095172a034c05e80f301d203c40778b8315522d345c884d909c62e5c58c853503520f1c575804d03fa183c3088c3d0da219341d184f3052a2cc425d817d1a7a3a320fec095172a338c698817d030209ac5988b8106ba04f2077c003171e03a45548043012a2e5422384d5062a1aa435a860d0915000e04a8b95000601ee22e82f880bf17f45c0400389aa00ec04a8b95017a000c02f8b9709b2136c5c88b19081e294403d8e19169a2f2429d83a316620d7c190851f1569017e001805f09d200ec2d785b501de0fe427340ef807616bc2da83110222138c7a6405f800600ec52880ef00be2c62077c095172a03bc5a681ef0c6e1b0c74241ef81de2d3426a803b08fe0e8c17a8d9d166103be26a803b018202f405f86c9155210a42ff862d01de2c641d18b3106be0c8428f8eac81df00ec02fc3110222344a001c4d5007616cc2d785b5012a2e5406080bf01722e340018aa900be2d3407886ed14a22e0c14880ef035e06c45988b1909c62e4421485ff0d4e195c7d083b317260d441a1843f085503be528806100fa034c371843080bf2e3402f8a5101de051e2078b9681df017c52880f317060eac14881ab00062aa404a8b950a6a01f439989a080bf06ac0018aa900fa135401d8095172a034c030803700f62e5c29a805f20b217fc302862d0dc61934290837d075e3a0c0a38b3102fa2c641b18d42800702545ca80d301d203b40758a5117062d341d581ab00f62e5c02f8003073d01ee26c84771721017e29a8c9f20b100ee04a8b9503de2aa40fe8b8f00be00ec22f845d08b62e645c88b9309ba13842268df4807707bc5548309172e03bc52880eb169a02545ca853515ae017c26a81fd171e07bc55480eb169a03bc5288095172a02e401c803b15d62d8c1f08b91053a2c6427284df0671017e0fe8b8f06122e5c0778a5103de2aa40758b4d012a2e5429a80ed1706018406980bd01720f845c8845d00be2e64149851906362b5c35d8b19000600e401d88dd0dc6054c5758b63171a069c083831916620efc1d8850b0049017e04a8b9507c22e4422e81ef15520c245cb80ef14a203ac5a680ed170601ec82c8003073e017c5c6439f80c223741cf407b812a2e540f78aa906122e5c0758b4d0a6a03b45c180d30c0a193402f807b1719017e06085d90a82017a1f0c3f103fb0c245cb80ef14a207bc55480eb169a02545ca853501da2e0c1c4831f0c0a182432686c30a320c8c5cc8b9307860fcc059899507562e342ec8f471cd6348a0f7c3e1171e07f405c80c1017e07bc5a686ed170603bc5288095172a10a46ea85ff0c12099c137826b0d361b0c5b18b8118fa35945cc85610ade10f45c943e183fa02e406080bf03de2d343768b8301de29441bfc4391ba90d3622d8b9283fb02e406080bf03de2d343768b8301de294401b8095172a10fc221844717262e3c7dd856103fa2e6422f8293085217fc359857d0bbe2b5a0fec43f012a2e542218b93088e2e3c1de835116623eec2b085090172030405f81ef169a1bb45c180ef14a20dfc40d8b810b6e0a3413585d303fa094421a866683fb0d2c1a68785171907be0778a51006e0c245cb8095172a14d482c86010c0a1824306864d0d860ebc59881ef171e07f421f8443092907f604a8b9501a602f471d809308fa2bac22d83e083df03bc5288309172e00dc82c86090d8618043068095172a14d405e844719c60c8c71d83ea81f703ec57540ef86122e5c04a8b9501a602f407480f115522d3429a80ef171e111c248817d030a06045758b3101f607bc5c984ff08b607f45f1449181d22aa404a8b9501de2e3c1eac44706122e5c0788b4d0a6a034c67186110c2a1934361847d01663382077c0ef01ff0fe45c840ef81d2) (ReplayFast.packedGroup 6 0x2d34598863f20b101ee2048005820a06045c7805b02722c645ca81a5172e001429a8b4d03022e3c0eb8b9109ae1044528812b1c3213fc5e483a3166214345c982ff027e10fc085400583022e3c5ca810502862c6403d80048287016c09cc1070272079a002c181171e06945cb800509aa135c0fe8b90800b00140c08b8f00b604140eb8b91028606b4598818f1a6a0d9c74641d783020fc20a1c1a5172e2e545e680090bfe050c3db8a50828731cc002c181171e104400240098d4e18b41f48015028500165ca8b4d03022e3c02d81a5172e2944002800903ae2aa2004c0e50002021478380a3087e11345c9808308b611f435f86bd0c061ad482c8fdb00122d8c2138c4b04fa37945c186c5073e2e32002ca51172a2d340c08b8f034a2e5c0be80371552065459881a719c2192c61e8005163207d41d18b9109aa07f61dd8d22806f039401b84290c021814306864d012636941d7843f093500160be8a51034a2e5c5ca81951662069c670864b0c921934301863b20b200140b284ff17a22e4470c81df89aa07f20ebc1050e56108c3cb418183ae2d34639800103ae2d340dc8b9514a206040ef41d7879a06945cb8b95000214d40eb8b190e02294420d8bd109c613fc193827483af075c026ca510077013401d41d7972a06945cb853501ca3ffc30286090c9a1b0c14a817d04b2120a0d2cb950002075c0ff840d169a06941144259800210fc22380a3155108a65c78fff0c121b0c072800104522aa40518537087e120a114cfff0c121b0c0728d1103dd06962068b8f02fa06920f5c1a11551075e5ca848103ae31cc52841d78002332c0c0c17d033606020d2c1a10303346c554412b9c3207d45e48b4d074607ac5984105834a2e5c0828b95097604ac0c08b8f1b0a08a45c881fd04b2075c5544229880a29447ff86090d8608a419182759f7e2e4a0ebc1a5030236145c7812b172e04145ca84bb03ae2e442028a511ffe181436984f3045314d45a68475176d075e0c08b8f034a2e5c0828b9509760f9c18a841b0d5a1b4c2798535169a06e40cd8f84830304ac0d28b97020a2e5425d83dd07b210441fb8a511722053455481d7169a14d40fe8826829b10a430286090c9a1b0c0a684d716323e445a68535075e20c4598844306a22e4a0a6c4290c0a1b4c2ff862d027e13cc5c98535169a3e441a88181163104ae0d28b97020a2e5425d84d519ee08a45c88275025e04ac27c841107b2294470c8bc90da613cc29a8b4d03ae06e40c78aa9166204fc1d18b931632022c7d8866f029909d608281a504522e4467b84d5172e2e5425d800101462aa412c8b8f0822294470c86d309e614d45a681b903bd096618a8043088e0962114c3f709f107f626b8843163106960828b95097600042658b8f034a10fc0fe81ff98f229420fec03d1ffe180434f865f03df10045c841a5820a2e544ea84cb171e00040d241d39ffe11041db8e230c0106962238aa900a6028c1b880a4820b10240e98b9309f2104c6c28b97171e04140d281ef03fa2aa4222881109de204a0fec1050002014c05183711b0107be4078824834b2e5c5c98527082e0ff45288b9108c211ac5dc852910862d340d285991632160c06e8b8309ae2e64149801083a7074c0eac413172d074e0828467081213a46c28f6d0999042e0eb8aa8820b0ae40858b97087e12ec1ee8b8f099a36141da84a9090a14a40d281c5037e070c18e8b311632041426b81430c5e18dc34f86d507a2054427a418187462cc20a3c4d7027f30a4214410b887e12ec2658275171e10545288b4d01ba00f41fd80751722180434f865e81e731cc5a640ef826e04cc08684cc81d3104c5ca40c1882e2e5205ec19f1699026e025803a81330fe45284095805604fa02fc0db158e024a020c45f0e0a2e6201dc0011765001e22383008007111c79a8ce2800300ec04a8b9501a6000c0608b4d03fe00045c7804114a20c7c01e85ff0c02181431c860d0c9a0264598800719c631540e88aa90a6603b42518b8309fe0eac0b28b8d020a07f2003c001171e0254060804114a20c7c30486c30c0a193401d8003169a07fc5ca80d300be2aa40768b83000e128c299851903aa2e641d586411719001e02f8aa901822d3404c8b3102fe2bac029803b021600045c7804107120254528831f0bfe1a6c0038b95017213fc5f18b9307860b54099409980022e3c04a80c10082294418f85ff0d36001c01d8b95017a04540ba8e8101dd017e0008b8f012a03040208a51063e17fc34d8007169a00ec5ca80bd030203ec5988b93022a05d427f8be28083001c0608b4d007602f40748aa9008206040c28b3115d62a6c02682d0808300045c78095172a03a41ea8aa8800f00045c7803b000603045a681ff012a2e54069817d000e2cc402080f301d22e0c5548043088e338c5fe86110c2a1934361846917320aa45c683ab05221dac0e986550a6a11745cb805d88062e42020c007166205f40008b8f0076000c0608b4d03fe02545ca80d314a20c7c01e8d1b0bfe181462a8aa90c72193407681d1170614cc1d584a3171a13fc2808165020a2c62003c17d00022e3c01d800301822d340ff85b30b5e16d404a8b9501a602fc0038a5100c20c7c68d8603155203b41c4809901362e0c2fe8df917022e4c22d8302800f05f40008b8f01822d3404a8b9501a6)))) (q (q (ReplayFast.packedGroup 6 0xdc5c9844308b6017a01bc0e300ba2e5c5ca80e9169a14d401b809881d3038c1dd8099004b022c0018aeb007e10a4012843f0a560d4427f80931661038e02e8b97172a036c0018aeb007e02345c8845d00be10fc2218b9301160ef40718b4d06a214247e78b31099e13fc0748a5101260032074c3bd06a5038e22e800315d600fc02f8443172610fc29a847b0d8219341d7835116610176071805d172a000c575803f08ba03a45c7844700bd03a620780e3972a294468d84808127000c5758183020617fc30086390c1a024c0b240a380062bac598818314a203545c78d1b044207545ca409380062bac0c18001035e2e3423887030dae03ca02dc1b500020792026c36b02f5010e0018aeb02fe040c5cb804d19b2010c528401d80021c2c233800315d618f466a801d17061bfc152830e803b000c5758103034e18f40b284ff00021c2c0298b9901c6074402d8b97003a0fec5c8401d834e01fc03384650039016e2998449171e000c575810308ce011466c86230d4e14a45e884d5172211946794053854e0acc5c1803b171901360018aeb034e33845ca80dd04422e3c22484ff096101160d3800315d6040c0228a5101ba238c110863d171e0594024c4ff089101160018b1915d6040c2058b8f19b2188c3168fe100830ffc5c8403b81c632aa002c00315d6070c0dc81bf16322d34598817f0529000e002800301d2016c5c7803b1632041c0228b9504b201247328a51008204d4554404989ee0122022c045057100ee0228b9100f600ec528804d02122cc40228b9100b62e3c09c8fff08be17fc5cc862d19f613541d1404d81262cc4051804d169a016c5c78003000a14cc000803d0c0a19341d78aa900a63c1c1b681328147016c5c780e90006001400081b90a7a2e5412c8c7314a2010409c8aa908be3c1c0518b9906da0a1c1bd8f23058a09da049c05b01d2000c6a0813d099a0d9c09b403d807a4162022c05b01d22e5c00180050a66011425d84cd021a024c58c84d71f921b3c353862d1f420e8c07c8b9281270014022805b01d2133408684f7205901160228001000a03a402d83e7091a3c82022c05b171e000c00080a3155201145c9844501262c647328a510e5210a409f85ff09aa1a6c7c8844f169a070c2444093808a2e4c000800301462aa40748b9709ae04fc0ff40458002000c0518aa901ea2e540748b97000a14cc0498b1909ae14f45a68329008a0eba049c0f5172a016c5c78003000a3994528853d03863e745a680fb012503d60748b9700b62e3c00180050a66000422e825901b604e423e8a510d7e1c046238fa71631016e02d84091729016e1fb8b910006000402d86bf0c06050c5c980f5155210a40ff40f5889a028a02dc3f7172203d40a6845d00b60014299803b14a2038423e843f07c90536001899e828703a45cb8c4703be3e8207ac0e90006000407a802f077a0abc5c98d571552110c020841114a103d625d8b910006000407a841114a203840a180e101d22e5c22e80050a66062c23e8aa9087e053207ac4bb172203a45cb845d000a14cc26a84f30d9e1b4435386bf1f422e4c28884711f62382421f8aa901b611f2020c4290c121b0c302864d0c02183406a8003000a14cc23e845f08b62e645c98e81011603d45988b83075e01045a6418b80060fbc5ca80010146001429980e1020906062cc8b8281d3100407441438d7e180c2148fdb15522d8c1438f0681d32e44074800118f2294422e84810273000c002853304b23ffc6468bd48007000c0f5412b88162942082c43f089a0d3423e40038006065c59840f3970202445c14003833a2d340018a51000a14cc08283ae80e306b431686390dc630b46d1828b07020bd41a5839b1719000e0798071000a000c5c7840f038e1502085c1a9052a135c004864680e3000c021c40b171d000e00180d501ae03cc528400382fa00142998043172e01c458c810b082a100c5ca8b9108ba000a085c17d0a66294468d8b950a7e2d3414a8105886a192a038c043172e041c63f404382fa00040218b19032e01c4049cb31000a14cc68d8429172a181432683af0a7a2d32038c70114a1010e03884d71722010c0be80050a66041421f80930c22193414a819d16990416082818b10250416223807b87fa2e52038c005008605f408286ad0c2201ec0498b91087e11145c9852b09fe065c59881ad00e104160be80050a662f2432683a3052a2cc40c78b4c80f70ed402185331f4e0fa47d08b95016611945c9853d17322d3414a8ced0c9218342cb8093170610fc135901f1701009621480d51a2d0016012817d000a01ec55484170b3229445c1871104ce09bc6998b6280f70684012c025000a000403d844b014501ee00081ff1552001403d8b8f085217fc353841307fa2e5c5c88593173211940ef8cf2804b0004012870114a201ec5c78b93076e00141fe8b9108c204145548429088a04fc2ff84d50d36109423581c31c9904165c9800507fa2e44230807b171e0004012870114a200f40308083010a04140cd8195169a2cc406e9059034e17fc371846b03860a2c068410580a604140f38025972601ec5c7800500022c6420983fd082e2e5c5c88a5109ae00f4085813f1f422aa435686b101462f24304843f0746416417f8b31169a13fc0d98024821701ec5c7803d02fa1ca4554819b032a) (q (ReplayFast.packedGroup 6 0x2aa40258d450fea05f4133803b19b22e0c0098db71ede2e0200ec06101ba302401e401780222e5c0068b9300062bac00081c5002e11ac3708b81003a2e3c02384bd076e008c528806101ba00f42ff86010c061a6c34f83d3088a2aa404286c517320b6439381a7035213fc5988b1902f6043c3e68d128047105c00b401d802e04ac0018aeb00720714000801708d61b845c090590c02183400e8aa9030a02440c0401d8c0230542ff86630c0603740018aeb007201840e2800108d61b845c08375001a2e4c04283c107de1b141a786b704ce05f45cc8de505162e0c7b782d904a2364c00981a70249005e0088b9700062bac5ca8535002e294401c8ad6802f00545548011172e2e54072800d1726000c5758017172210445c78441004a11047cd4017800202143628b99038a00345c984750dc22e0413683f9171d00560018aeb030a001a008c40d08262e3c0068b9308022e445ca80e5088210645288fff06761822006c011155200345a6800315d6061400a80068023005c5c884010021005e0068b4d002e112c5ca843f003a2cc403f81a7004600bc238808b00020a2c06881c5171a0a7c290829117322e0c2b7827b0f0e0982017c00d169a007459881a700fe11c400b844b172a10fc01b808b000228d41b58023051603440e28b8d053e14845cc856f175d008e22e806701ca185a00ec19900021434740801d023d005e2388015172a00345a68037171e00440018aeb002e135426c84db17222c6422e8cf317963e3200bc00d169a00440018aeb002e2e442958df909fe100c59884b114a1005e011801714a1008e00a8b9508ba00dc5c783b500ce00345a680e500062bac023841d1ffe2e1c2ff86a70c720c542e080230a6602d4598807f0206069c0bf871302ca33542f48ba3094e0b2c2a58bec804700545ca8037171e3ffc302864d08ba019c0068b4d01ca022c0018aeb00020014068828b00862cc428683510a6210ec0178023079605740588d690149010e03f81a702fe0e1200bcd4506e21fd2006c011082600445ca81ef006e2e3c0218a511ffe1824361860301c20184022800d1552004400080491632380400b81b502a6007c598807f009a06bc5c6847101760e5c6dd404d88ba022c0008c33051603442398b9905b20a4c5c08305170610fc6db404988ba00440228037171e010c5288fff0c06038403080010a7602d405d8b31051601fc0d68c32808b00dc5c780450bfe3ffc0218a50808b135401b8b8f00221a9c18a84d91721010e006809b1551003601b8b8f0022000c575804309aa00340228b91082a2e5400380db088e0c5422e817d0306311c59886bf049a02da006c043011a004452880d509b2294426a8037171e00440018aeb172200342ff86a70c5a33cc0598f710789011602184d90021010e0018011006e2bac0218b310306001c20a80a2808705040084037881a004200bc10f1c010056209801180062bac00b8b31020600445548b97000200dc225844d172a2e3c00a809f008a294407080430c49011601b8011155211345c7844b172a10fc5cb800315d610145c88f9b0d3a1a8435386bf1f4e20c458c8c051699010e0bf8ccd169900560018aeb00222aa401b844d171e112c5ca84d3087e005c59881030002010c050817d002a02f2021c00315d62e5c25e8047009601545288b631ffe180434f8c1507ae39dc10688a0806f11c40018aeb002e2cc4081801115522e5c0008037171e010c05380a50fea05f40118a5119b2088421b8623015613fc674404380062bac01b8b8f008e11c400b8b31020601fc0088aa90002099c02180230096015421b8f1914a22d8c27f856100c212c45a680bb051609545c081ed049e199c30185ef1ffe0ed415c8b948087004455480011b7d00560018aeb172e005c598810319b2189c0d38223172a00540e18044806f004455480011b8e0dc46ab401780222aa4000850d037e005c0be8e8102ee007600f83690141005e00e8b95172e004455484710a1a38245c7800315d612f402381bf0002022c06880371632040466c86230c56198c35386a51f4e2e442958bd9087e0f4c00b8043023e06445a6853512cd010e2b0828b0696096c1298b80806f06fc286847101160004087817b1a260b5c3e68c44804b1a8435f8830803b0044554850d03323e62008cb9700062bac01f8011169a035c0c2800708ce0074598850d08922e3c25e8025163204047848ceb0a6610fc72d80b50b8e01a2012c50d009a3e7200ec011169a000c5758185000e2e5c08181a7008a070c00a862719b2010c5c78649089218ec32940158c960072008cb970116000c575801514a2035421480111662060c1108093000e01245c74011802a29445cb84290c0a1b4c0018aeb0a1a00442248bb9171e135425e9004802300545288b97004a2e4406a8b95000e05f40084025802a06e40008a510116000c0128b310a1a11b4003817d175605d408a8118804b0f0c0018aeb0306009200ac01507fe00541fc846f011a000c5758001000e05f40c18b31036617c46fc8bd90a1a2db45e3852d072a047a00ac41717222e5c0018aeb172a001c06d817d03062cc4008cf9d1632135c22e80010a1a02ec08f828b002206c41ac8b8c800f2e5406d800315d600fc02e8b97006e2e3c25e8ce3000e183c00a8072806f2e540018aeb007e) (ReplayFast.packedGroup 6 0x32c2928c1f091e16442cd401386d20dac50d848f000e0da41b582e5017e004c00c8331045a07ec1c985c9048a0d9200cc369000e005c1b5836708a60b9407580ed0026166c289851f0af211441fb80d300ae0f342fb808d09fe10fc199815702e235042e985d906b60efc2db80330a8607a400e8023004a05a40f9806711de00643ec8e9b1b060204230844f0d7200a4310828d043a0a5c5c240298392072c49b401980ce08dc10580fd0242047400c8a4b16d1009639680250c8a1ba47134025804a22ac0c488ae804b35b40128189197e2362012ccbf1189008e01188530bc6215a011c169004621fc44188671fea0bec435402391de05843c5401d803a2154440889502c2218200ec01d02d2008c4e9893b13b63fd417d895e8047073448c8161140900763fc88e48027001c1b4801706d6004a00bc43313ce00d40c68575070e05bc2c38145104619ca009c4531eb60b92003c36b06ae001c219901b06d22dc41b38013141233dc17b8313180e251c42183491dfe0c745b7801580de0c1a009c00708660da421680130a4a307c2478e8a80270d9c1b5800708660d7480d8369085a004c15082ad05d5004e0448261004200b46e280130ba632da009c13b01a2208c2cd86ed01da115c0db8a0f128e17240378341111900460a581b6800f001c2478452800f0da41b5835d06ae001c05082e50042124c24385930a1e16c42d68e2b0bb6384c0658cc2800f0dac1ae850f09560d9c25b8ea306d217dc25a8cc1011213fc07680eb012e125c019845103f210340db8011000e13ac5978ae916920c3452640078c62001c0b4879302fe1962008c3070bca0cda006c3170575002e1c982d70741002677b87da800f28dc594823d1655001611d8ae715e2090c5184003908e092411580c915ed000600083f1000e2e5c0018aeb000a294401c8001001a2e4c25e81d300f5001e2008000800b1014000c007082e2944000800b001a2e4c5c88005169a04fc0084007800200145a6817d000d00060048005169a06d400081dc8017002c26a8005169a002400180011c0200a408981110231002e0058005169a016c004400b82fa00145a6853d000f001c0084009972200145a680011632002c00484d7172e332c0be865b155210540034011833e2aa2004c00d17262e4458c80091f42000c575800d17260ee423080010d521ab435a8bc9084e25241d190010ac20bd45988b8d010e1b146f2816718ce0d842eb82cc80172c645c8800d1726000c5758a510072002c0098fa0801729440048b191722135c5cb800315d600e40068b93172211842098b9501c2128403a400980062bac58c800d17262e44230843f00162e540088b8f088a2aa40048a51002a135c0ea4015808e33cc009c6ad0d622f24304864f1ee100260018aeb020200345c98461000a2d340258d45079210540be8b31172e06b426b8cd90012188a008cb1900162e545c88011155204ac0068b93080e051c5cb4011963200dc005c43f00062bac080800d17262e441dc8067000a2d340418001088611045548b8f00ae0f8c6e383c902fa2cc40d6800b01c2039c5288b83081e09ec1418b9717022d8c26b8bcd03da17ca005c1ad172200145a6800d1726002c61e833d051606e4364847917320a4c14c8b8304f62e02005c1ad00062bac0068b93172211840338005169a020c7b884d7172e06e42078a51007201d403885fe800b00345c9800508c2116c5c88b9500160fd45c7400b802200345c9800508b62e542318b99172e000c575800b14a200e482c86050c9a180434f85ff0cc602cc22c8001097a0edc1e9843f088a108420f8aa90962021459881bf06f603440568b8100a62e0c0be8d931d8e2d8a005c00d172600142308b9108b600ba002c0131732005c5c681ab00222e5c0068b930106000c57580010016294401c80dd20b200f430282910a4219345c1837b002a00140df8aa90a6a2cc413d8b9502fe08841e08b8e8017005c5c68023001600741488b830b32000c57580131732000400b8b8d0046002c00e852106f606fc598817f0206070c58c81ab00222e5c5ca85350446042c07f8b8e801700445cb800d1726000c57580630016019c58c8b9100762e541fc8b8f097a1104012403b80ce010200ec013173211e400b8b8d035600445cb800d1726020c0018aeb0002187c3718c350c8e00545548085009600740be817f01422cc413381bf01a20a9c5c183ab057900760d5800d1726020c371864719c2030200ac1ab00062bac0c280150076165c5c14013802e2e340d5800d1726020c0018aeb053e004c5c7801d155200fc06b8015025600f6030803c803b005c5c6829f035600345c9808300062bac00e8a5100c200e406e803d9812416200ec013171e005c5c6829f00222e5c1fc8b9100ce007401bcb9507820dc41f7401d835600345c980830002039429a8fdf19b61b0c0be81051aad004e00b8b8d053e06ac0088b97001a2e4c041800315d612f400e8a510026018c005806716322e440128441005f0ffc5ca4025801a2e4c1db800315d6011c1e9869d0d461a6c3148425024e13fc0be817f1d4a2cc2009c00d1726020c0088b97002e2e340d5829f003a2944009802381ca0302009c00d1726020c0d5829f003a29441db800315d612f40238c330c32356c31386a11892191c1e9843f088a))) (q (ReplayFast.packedGroup 6 0x20dc4228017000e145c063882f0fce129c4238c130f61001e00b85e710821784426838305ce002402687e7059201443cf85e1109a179c4208513106e001c02b8f390a2e00f41bb86df105d001e2f0884d0bce2104289800705ce002402687e7059221144248547106e16e42e3882f094e1b6a02bc5e1109a179c420851b0a3a178442685e71082144c409804d0fce21144248547002e20dc17380090e8a0344366849f0b3615e437c801b105d013642480170bce210442285e1109a144c41b87450b16147428d80d10d9a127c2cd85790096204c33b83cf1042004c0ad404b893e056200bc04b0bce210442285e1109a0b9c00482ed0e7e1f14183804d1092151c76887e700a6005c01e4053869209fa026c5e710820b9c18388450bc2213428988370012145c026882f0406129c3f382c90b8a3134423405186e20dac026c5e1109a179c4208513106e145c41784a705ce0c1c422800905da00f41658c69051e211a025c7430bca0bb402887470eee015c3ac804b0eba017403e808104e6334478f404b8e86014c02680570eb20bb402d877700fe020410180c70ec6012c3a9404d80ae1d643bb80510e8e1dec026805d86e21d4a02dc05b0e8501463a1807f0102015c3ac82ed00ba017c5fc876300a21dec101805280a301443a980570eb201343bb405180ae1d6404082ed00fe017c5fc805080bf015c3ac877704161d3202ec17d0e86003c3bb405b8bc61dca02bc743004e014e2ee877e80a30da43b1404d80fa020437e404b841a2fe2020c00f00320dc441c40239072006675a85e3004e1f4c106894b0032010416485e504c5006601387d3041a252c01185e51d8a006410187f10596098a00cc7710ee6009c3e9836b139a1fc42a380178032005a011c26702fa003c17685e50bc63ad401387d30bea084c17e808f0e2e012c27488cb004627340068547039e046c0918d771031008e01387d30b920bb40af820300460dd43f88c611379012e17685cf0b4216746ef40398062153c01c4043842e07dc01cc257006b15cc06f8576805f1f4c63487f0803f1b5c195401386e2078429d801306e208c40f0801b006a00e426984cf0b5a16d425781e30a2a115481680b900f200bc00f8e3e805f0db40378009005e21244228ff50fcd00e6009837106da1c3a01ac01306e20db43878d7c80270dc40f084fb008600d40098371046207841b4836d0a2a00e407b80210a71010e01a801306e208c40f0836d0a7e00e4010836904ca010a01ac37103c214f401a40438b320a2201ac01306d20dc40f0836d008613ec28a80f705123a441a4803480870784207804280270dc411881bb03721b22006c87b0fc200341b8800d00960bb41b58163022e17743a58027030d0036025806f001a1e542ee874b004e17243e7804d02c601dc08b83932022004a026c0270f9e0bb41b48117059635fc1058760809717742f2880d00de233c278804d0096009c004404d8a3a1794274858b0e6e064a025c2ed011e08146bf82cb00960da401e404b804e084a006c04b001a20a42898816801b13a46c28d7d009a173408483cd023601446f682ed0dde1a142ee800d0e96009c1d287cf02d631bc08b405184ba144c425404d89d23004025c0af0a261d42024c0bf0a36144c3a78269008f02fc113840d01da2db2022c1db01a2176c152859a808703c428a4041818625aa01fcadf0fb100f650c87f680770adc104839c807303bc269403785020d5201ac335005f1ec4014c5e50f5100962d581c08047000c34c401f8a3a0bca00ec5c9053500061988000803308342a382cb049631a45fc8da90d0219ec023866d0df61a2413982710ace15a467280d90306111414f8463035e182a00bc24b05da31bc0a782470cf500560138eae80270e4410a85da8023004427d8ede802313ec557400d8a263d42003c21b1091000e001836906ce084a001c36706d2001c00b836b1436004c216842f0716406c0018011002a3b9c1c7800c802b005473d8fb70046112c2cd401583c60ea41514011800e005c1b3836900320052001c36706d2000c19b80110a260902008c36900060d9c00883368033001c00b801306ce10bc1c58369066e3b9c1c980118bc20de44758921040e253a001c019003e0da4003801706d6286c00e801306ce10bc1c58ee7071e08fc21687cd07260bb4504840d07ee382c008852f102a2b741a4863500050076247801c804701bc4a38341005e2cb45a3401d803e001c00b801306ce10bc1c5836906d6286c22b8023191e0d941a382df00a216546478d130039008e00f8457000e005c0098367085e0e2c0378019085a0da41b58a1b0b36008c289802501ee0d042068028805f21a444c889710da3fd442b40299d822df44208b470a6a2dea012c0d11a4e3b9479c40238b360da40118f471a4d008e00f8457000e005c009842f07160da41b58a1b07be0d1a00fc019000e005c009842f07160da41b5844b089a17dc0128023005e166c0768dff003e00a2017c36906d617dc647836505be00a60aa84db09c6106a012c0130896001c00b842f071610b41b4836b14363b9c1c98f5b0f99008e1b48007002e004c1b3842f0716008c0768d2706ca0b1c19f82bf0fca1f8c3e382ed1afd008e1b4836b0bee004c22583670b36323c00ec33f057e0cd43d24019800e005c009842d06d2) (q (ReplayFast.packedGroup 6 0x5a004c0cf0426023c00680cf0052084c004800b040e033c1128005026e1cbc1748ae70d0a0d1438f803c801700143e04009819e084c008808e80073d44013800500060dc4037803d0e2e19f4112836b0bca24e419b8c6912f1000e03785c90002009c0018aaf0a3a0024047821300262a62004c51b0a26009c2498acb05de0dcc04e8044800b0bb400480050016003c2d884ad0956006401e87170dce19f4011808f040a156c2aa83cd0b4a006c00a803501120db4355805905c616a4757401b803200f438b86e7000a008c04782050aaa169433e801b003200f438b86e7000a008c047820515be012200dc2e3007d00660de8008801f00240de800f001600f438b86e706de001404782050ab60f346f080c4801f00140078023011d003e01e87170dce002c0028009040a39d403585550ab6150c1e68de1003a003c00a821700aa3bb402c81e10692013c0bc87dc801f378473a801b09a20b6c0078095069200641d381f10b920dac15a87850639007601e87170dce156c1e6800b1bc22b7c74c4015804200b401c821105a5003e7758216801700240de8001135e00f438b86e70016081400082390bca00144b7400b801200141b8808e800b00241b88011003a003c008802f05c204dc0008151007a1c5c363867d00120da40b6820f00160d244678025002a02a42068b6d050a00c46378bf7000a22f2018c00105c200da007c011005e054401e87170dce00240188369006637b41e6800e80670b8433e881f1c5a31bc10588be8063004400e402f801a0db4004402589260da40b68e75050e24045b68585081a27ea011c3710011003e5b68285045d0036744801100010026007800918b60dbc01782ed05fa3a24004c023004a00240064025804e0bb4017800d0bca009447f82fd125d008e017802300de0104176815106de00ac74482fd18b500be0118717007a01bc02081511ea200ae00085130a0d009601186f7004a009c289851705da002c3ff85bb094e00ac49688f11276375c2a287d906160b0c494402b80460bf447d890705963cc2012c67d004600942ee8c5b02522b3c4c0402586de3a22007c02306e6003c01e87170dce17942ee80270199008e011836b00060094008800f007a1c5c373808f040a156c1e684fb117216a417880ee804b26bc2ee84bb000217944858129001e00f438b82fd06ce3ac2008c48f119a196c1ee8cf7002219fa00fc9a70ae604b40838349004900760008eb4803301ac021400b800e17944004003804e000400c820307260b5c70285c907221624001808f003a007c29482b11be2006c5f3800a803f0da410c401d8b16080c6e0801c8007172410183930722404470281db0b12162c16b80270006208c3ea8f25012e11441ed801f00a614a200fd01105ae0ac46f8800b040200ca00cc5e5002f003c402401582da124c22a4001800200547598001002a0064037803d0e2e1b9c0138adf1d5e178c2f28148802b000476e8015004e1e8c00b8001001e00f438b867d0406178c40c87f1005e3e1c1058852802b000400a401980023b7200bc3710002003641c80191db9000601585130002007c01e871b0df60dc42f2800d159640443be87650ef21d543b68dd70edd0036000802b003e00f438b83710bca1ff438e86cb0e2a2fcc38d86fb0b16147428d85130a2e0764068800d0b02130400482c302360dac00b850502ae068c07683ad0af2140c2d1897111fe2c244cd401f8a36144c03785170b06057c550801f12a214741cc836b064900ae02b8031007a1c5c176802b004e00ec2f2887f10b20bf4433403b8a2e00c41768027001a05cc77b401f8b06124c635851d008a007c02385408063003c17680270a2617943fe895d127221fc4df85170246230c6e7402b804e00c4565802b011d00c6018858b0a36031c01e87170cfa1b9c28e82ed0a26009c36680d1075a012c2bc808f040a145c1b4800d0bca1ff401d850318d2168c026403b807e24e2018c51300020aac0374001804e1724031800100620dc400785e5127100c6000803b00a2017c28985ab004e160c7cb857109323744109832d011e10dc018838c8003018c02f85c9004e000201dc06300a2017c01385c90b560174423894d0b063e5c635827911ea24f402d88b1128e00ea02ec0650e2e018c03085c90b8e16e4013805d02a20b3c2e7406580be014403180610a2617242d586d90b0615c420e8151004e34944a24063800e1724031815110f5018e00380610b92171c0328371011e08140314065800e01842e485c7004e179419b80638bca2014031895512b218cc4af40638bca0cbc1648ecb16ca1a0c4cc80651055000624c88470682251c02d800080a31724028406180be144c01385c90b8e015c42389fd128225944fa8c1311b5017e2e4800700822a5202ec027128d016e495821f1161015e2f287fc80a301bc003404d930605cc438403d809a00f42f1805105da17742f289d1004e1f4c16589c9119638944e5405185da01b47a88233001b172428d84e9001a160c550815f02620eb436b8d78809b3d442f185e505da080c02685171dba00641b48902809b00341194049804e285200bc0170bca26fa00bc0270bca24d44ba82cb004e24d411a89c116ca082c46440098b1617242478de30a3a146c02480d0800f202c17380090bc2179c42688410a26) (ReplayFast.packedGroup 2 0x71ea2002c0018001001a001400485c90b06162c3f480110a120bdc7e9801e8013001400680090002002c0018021025e160c2c582f704be0b043f4400580020044005800d000600140158edc801b0dc4004400b86d600260048f51000600142f28a95018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24719 : (runProg 6 (evenMask 217) (s24719,get4 s24719 0) p24719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h100 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s24719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5821 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u116 (R u100 Z1852 100) 116),Z3352⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4986 u96 96) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1113 94),Z6897,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R (R Z2055 u36 36) u56 56),Z3568⟩,⟨⟨(R u1 Z389 1),(R Z5237 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z7158,Z1359,Z1359⟩,Z2313,Z3823⟩,⟨⟨Z654,(R Z5520 u96 96),Z654,Z654⟩,⟨Z1564,Z7568,Z1564,Z1564⟩,Z2851,(R Z4468 u96 96)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z6720,Z935,Z935⟩,Z1874,Z3390⟩,⟨⟨Z294,(R Z5063 u84 84),Z294,Z294⟩,⟨(R u71 Z1158 71),Z6937,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2083,Z3635⟩,⟨⟨Z457,(R Z5302 u114 114),Z457,Z457⟩,⟨Z1390,Z7295,Z1390,Z1390⟩,(R u111 Z2440 111),Z3866⟩,⟨⟨(R u94 Z695 94),(R Z5608 u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1603 u96 96),Z7737,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z2941 57),(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,Z6793,Z981,Z981⟩,Z1925,Z3447⟩,⟨⟨(R u71 Z322 71),(R (R Z5113 u84 84) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),Z7017,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2159 u46 46) u58 58),Z3692⟩,⟨⟨(R Z514 u12 12),(R Z5380 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z7394,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,(R (R Z2506 u110 110) u128 128),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z5627 u96 96) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1695 65),(R u57 Z3032 57),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4932 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z6857,Z1072,Z1072⟩,(R u7 Z1990 7),Z3509⟩,⟨⟨(R u7 Z341 7),(R (R Z5170 u84 84) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z7078,Z1288,Z1288⟩,(R u111 Z2232 111),Z3756⟩,⟨⟨Z615,(R (R Z5441 u96 96) u124 124),Z615,Z615⟩,⟨Z1487,Z7490,Z1487,Z1487⟩,Z2719,(R Z4364 u124 124)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5648 u96 96) u124 124),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u100 Z1753 100),(R u64 (R u62 Z3268 62) 64),(R (R (R Z4800 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5843 u115 115),Z877,Z877⟩,(R u116 (R u100 Z1856 100) 116),Z3359⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5012,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z6905,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u100 Z2061 100),Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5245 u96 96) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z7173,Z1373,Z1373⟩,(R u111 Z2332 111),Z3833⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5564 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1577,Z7582,Z1577,Z1577⟩,(R u120 Z2859 120),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z6732,Z943,Z943⟩,Z1897,Z3417⟩,⟨⟨Z298,(R Z5073 u84 84),Z298,Z298⟩,⟨(R u71 Z1167 71),Z6961,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2112 121),Z3644⟩,⟨⟨(R Z464 u12 12),(R Z5314 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1394,Z7307,Z1394,Z1394⟩,(R u111 Z2449 111),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5612 u96 96) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1612,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u52 52),Z6799,(R Z992 u52 52),(R Z992 u52 52)⟩,Z1951,Z3470⟩,⟨⟨(R u71 Z327 71),(R (R Z5119 u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z7055,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2171,Z3712⟩,⟨⟨Z519,(R Z5397 u114 114),Z519,Z519⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z7407,(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,(R u57 Z2518 57),(R Z4116 u124 124)⟩,⟨⟨Z761,(R (R Z5632 u96 96) u114 114),Z761,Z761⟩,(R u65 Z1703 65),(R u121 Z3057 121),(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z6885,Z1077,Z1077⟩,(R u71 Z2010 71),Z3524⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7091,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2242,Z3778⟩,⟨⟨Z632,Z5487,Z632,Z632⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7495,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2744 u54 54) u61 61),(R Z4416 u124 124)⟩,⟨⟨Z811,(R Z5730 u124 124),Z811,Z811⟩,(R Z1787 u36 36),Z3317,(R (R Z4812 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4852 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z5855 u114 114) u115 115) u124 124),Z895,Z895⟩,(R u116 (R u100 Z1860 100) 116),Z3376⟩,⟨⟨Z268,(R Z5034 u124 124),Z268,Z268⟩,⟨(R u7 Z1137 7),Z6920,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2069 100),Z3606⟩,⟨⟨(R u65 Z427 65),(R Z5279 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z7203,Z1379,Z1379⟩,(R u111 Z2428 111),Z3841⟩,⟨⟨Z680,(R Z5582 u124 124),Z680,Z680⟩,⟨Z1591,Z7590,Z1591,Z1591⟩,(R Z2877 u115 115),(R (R (R Z4738 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4875 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z6738,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z1903,Z3425⟩,⟨⟨(R u7 Z314 7),(R (R Z5086 u84 84) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z6978,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2121 121),Z3651⟩,⟨⟨Z486,(R Z5342 u96 96),Z486,Z486⟩,⟨Z1399,Z7322,Z1399,Z1399⟩,(R u111 Z2453 111),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5617 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1623,(R u121 Z2961 121),(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4908 u84 84) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z6808,Z1047,Z1047⟩,(R (R Z1971 u110 110) u118 118),Z3475⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),Z7059,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2187 u110 110) u122 122),Z3727⟩,⟨⟨(R Z543 u76 76),(R Z5417 u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7419,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2556 u114 114) u115 115),(R Z4176 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5637 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1733 u36 36),Z3211,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4968,Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),Z6889,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u111 (R u71 Z2018 71) 111),Z3545⟩,⟨⟨(R u71 Z365 71),(R Z5195 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1331 94),Z7118,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2254,Z3784⟩,⟨⟨Z644,(R Z5510 u96 96),Z644,Z644⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7515,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2766 u118 118) u125 125),(R Z4441 u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z5766 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1791,Z3322,(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4861 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),Z6715,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u116 (R u100 Z1864 100) 116),Z3384⟩,⟨⟨Z287,(R Z5052 u124 124),Z287,Z287⟩,⟨(R u7 Z1145 7),Z6932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u120 (R u100 Z2073 100) 120),Z3613⟩,⟨⟨Z436,(R Z5293 u115 115),Z436,Z436⟩,⟨Z1386,Z7217,Z1386,Z1386⟩,(R u111 Z2434 111),Z3861⟩,⟨⟨(R u94 Z686 94),(R (R Z5603 u96 96) u115 115),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1598,Z7596,Z1598,Z1598⟩,(R u120 (R u116 Z2923 116) 120),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4882 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z6775,Z973,Z973⟩,Z1920,Z3441⟩,⟨⟨(R u71 Z318 71),(R Z5101 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,Z6995,Z1203,Z1203⟩,Z2131,Z3670⟩,⟨⟨(R Z490 u76 76),(R (R Z5346 u96 96) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1407,Z7366,Z1407,Z1407⟩,(R u111 Z2485 111),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5621 u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,(R u1 Z1672 1),Z3018,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4924 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,Z6829,Z1058,Z1058⟩,Z1977,Z3501⟩,⟨⟨(R u7 Z337 7),(R Z5150 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z7069,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2220 111),Z3735⟩,⟨⟨Z602,(R Z5434 u96 96),Z602,Z602⟩,⟨(R u94 Z1476 94),Z7457,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2585 u54 54) u58 58),(R Z4263 u96 96)⟩,⟨⟨Z788,(R (R Z5642 u96 96) u114 114),Z788,Z788⟩,(R u100 Z1740 100),(R u111 Z3257 111),(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4982 u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u94 Z1104 94),Z6893,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u111 (R u71 Z2023 71) 111),Z3550⟩,⟨⟨(R u71 Z369 71),(R Z5220 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1347,Z7136,Z1347,Z1347⟩,(R u100 Z2270 100),Z3805⟩,⟨⟨Z650,(R (R Z5515 u96 96) u114 114),Z650,Z650⟩,⟨Z1556,Z7524,Z1556,Z1556⟩,Z2825,(R (R Z4448 u96 96) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5784 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1848 100),Z3327,(R (R Z4825 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5837 u124 124),Z859,Z859⟩,(R u100 Z1853 100),Z3353⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z6900,Z1114,Z1114⟩,(R (R Z2056 u36 36) u56 56),Z3569⟩,⟨⟨(R u1 Z392 1),(R Z5240 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z7159,Z1363,Z1363⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3824⟩,⟨⟨Z657,Z5532,Z657,Z657⟩,⟨Z1566,Z7578,Z1566,Z1566⟩,(R u120 Z2853 120),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4867 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z6723,Z938,Z938⟩,Z1879,Z3412⟩,⟨⟨Z295,(R Z5066 u84 84),Z295,Z295⟩,⟨(R u71 Z1161 71),Z6942,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2086 57),Z3637⟩,⟨⟨Z459,(R Z5303 u115 115),Z459,Z459⟩,⟨Z1391,Z7297,Z1391,Z1391⟩,(R u111 Z2441 111),Z3868⟩,⟨⟨(R Z700 u110 110),(R Z5609 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1604 u96 96),(R u57 Z2945 57),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4888 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z6794,Z982,Z982⟩,Z1928,Z3449⟩,⟨⟨(R u71 Z324 71),(R (R Z5116 u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z7037,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2161 u46 46) u58 58),Z3696⟩,⟨⟨(R Z515 u12 12),(R Z5384 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z7398,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2507,(R (R (R Z4043 u12 12) u76 76) u124 124)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5628 u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R u65 Z1698 65),(R u57 Z3033 57),(R (R (R Z4779 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4933,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,Z6858,Z1073,Z1073⟩,(R u7 Z1993 7),Z3517⟩,⟨⟨(R u7 Z342 7),(R (R Z5172 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7082,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u111 Z2233 111),Z3763⟩,⟨⟨Z620,(R Z5442 u96 96),Z620,Z620⟩,⟨Z1490,Z7491,Z1490,Z1490⟩,Z2735,(R Z4371 u96 96)⟩,⟨⟨(R Z808 u96 96),(R Z5649 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1756,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4836 u12 12) u76 76) u96 96) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R (R Z5845 u115 115) u124 124),Z879,Z879⟩,(R u100 Z1857 100),Z3372⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5013,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z6906,Z1129,Z1129⟩,(R u120 (R u100 Z2062 100) 120),Z3591⟩,⟨⟨(R u65 Z421 65),(R Z5246 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z7184,Z1375,Z1375⟩,(R u111 Z2334 111),Z3835⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5570 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1578,Z7584,Z1578,Z1578⟩,(R u120 Z2860 120),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z6733,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1898,Z3420⟩,⟨⟨(R u7 Z304 7),(R (R Z5075 u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6965,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2115 121),Z3645⟩,⟨⟨Z473,(R Z5325 u124 124),Z473,Z473⟩,⟨Z1395,Z7309,Z1395,Z1395⟩,(R u111 Z2450 111),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5613 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1614,(R u121 Z2955 121),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4900 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z6800,Z1032,Z1032⟩,Z1954,Z3471⟩,⟨⟨(R u71 Z330 71),(R (R Z5120 u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z7056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2177,Z3713⟩,⟨⟨Z535,(R Z5401 u124 124),Z535,Z535⟩,⟨Z1447,Z7412,Z1447,Z1447⟩,(R u57 Z2522 57),(R Z4131 u84 84)⟩,⟨⟨Z762,(R (R Z5633 u96 96) u115 115),Z762,Z762⟩,(R u65 Z1704 65),(R u121 Z3060 121),(R (R (R Z4786 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4953 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z6886,Z1079,Z1079⟩,(R u111 (R u71 Z2012 71) 111),Z3525⟩,⟨⟨(R u71 Z362 71),(R (R Z5182 u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1320 94),Z7097,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2243,Z3780⟩,⟨⟨Z635,(R Z5492 u124 124),Z635,Z635⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7497,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2757,(R Z4425 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5736 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1788 u36 36),Z3318,(R (R (R Z4813 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z5858 u114 114) u124 124),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u116 (R u100 Z1861 100) 116),Z3378⟩,⟨⟨Z269,(R Z5040 u124 124),Z269,Z269⟩,⟨(R u7 Z1139 7),Z6922,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u120 Z2070 120),Z3609⟩,⟨⟨(R u65 Z428 65),(R Z5286 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z7204,Z1381,Z1381⟩,(R u111 Z2430 111),Z3854⟩,⟨⟨(R u94 Z681 94),(R Z5586 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1592,Z7591,Z1592,Z1592⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4876 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u115 115),Z6744,(R Z969 u115 115),(R Z969 u115 115)⟩,Z1905,Z3427⟩,⟨⟨(R u7 Z315 7),(R Z5087 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z6982,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2125 121),Z3661⟩,⟨⟨(R Z487 u76 76),(R Z5343 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1401,Z7328,Z1401,Z1401⟩,Z2454,(R (R (R Z3997 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5618 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1659,(R u121 Z2962 121),(R (R (R Z4767 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4914 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z6811,Z1049,Z1049⟩,(R (R Z1974 u110 110) u118 118),Z3489⟩,⟨⟨Z334,(R (R Z5126 u84 84) u96 96),Z334,Z334⟩,⟨(R u121 Z1270 121),Z7061,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2188 u110 110) u122 122),Z3729⟩,⟨⟨(R Z544 u76 76),(R Z5429 u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7430,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4203 u96 96)⟩,⟨⟨Z782,(R (R (R Z5638 u96 96) u114 114) u115 115),Z782,Z782⟩,(R Z1734 u36 36),(R u111 Z3254 111),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4977 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6890,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u71 Z2019 71),Z3546⟩,⟨⟨(R u71 Z366 71),Z5201,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u122 122),Z7124,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2264 u12 12) u36 36),Z3789⟩,⟨⟨Z646,(R Z5511 u96 96),Z646,Z646⟩,⟨(R (R u94 Z1547 94) u96 96),Z7516,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2767 u118 118) u125 125),(R Z4443 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5772 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1817 u115 115),Z3323,(R (R (R Z4821 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z6716,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u100 Z1866 100),Z3385⟩,⟨⟨Z288,(R Z5056 u124 124),Z288,Z288⟩,⟨(R u7 Z1146 7),Z6933,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2074 100),Z3620⟩,⟨⟨Z440,(R Z5296 u124 124),Z440,Z440⟩,⟨Z1387,Z7227,Z1387,Z1387⟩,(R u111 Z2435 111),Z3862⟩,⟨⟨Z689,(R Z5604 u96 96),Z689,Z689⟩,⟨(R Z1600 u96 96),Z7639,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R (R Z4746 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,Z6779,Z975,Z975⟩,Z1921,Z3443⟩,⟨⟨(R u71 Z319 71),(R (R Z5102 u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),Z6997,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2136,Z3689⟩,⟨⟨Z491,(R (R Z5347 u96 96) u115 115),Z491,Z491⟩,⟨Z1409,Z7379,Z1409,Z1409⟩,(R u111 Z2487 111),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5623 u96 96) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u65 Z1689 65),(R u57 Z3020 57),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4926,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z6832,Z1064,Z1064⟩,(R u7 Z1981 7),Z3503⟩,⟨⟨(R u7 Z338 7),(R (R Z5155 u84 84) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z7070,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2222 111),Z3737⟩,⟨⟨Z605,(R Z5436 u96 96),Z605,Z605⟩,⟨(R u94 Z1479 94),Z7464,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4264 u96 96)⟩,⟨⟨Z799,(R (R Z5643 u96 96) u115 115),Z799,Z799⟩,Z1743,(R (R Z3259 u125 125) u128 128),(R (R (R Z4797 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4983 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,Z6894,Z1105,Z1105⟩,Z2030,Z3563⟩,⟨⟨(R u71 Z370 71),(R Z5222 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1349,Z7141,Z1349,Z1349⟩,(R u100 Z2279 100),Z3806⟩,⟨⟨Z651,(R (R Z5516 u96 96) u115 115),Z651,Z651⟩,⟨Z1557,Z7526,Z1557,Z1557⟩,(R Z2848 u56 56),(R Z4455 u96 96)⟩,⟨⟨(R u65 Z851 65),(R Z5788 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z1849 100),Z3328,(R (R (R Z4827 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4832 u12 12) u76 76) u96 96) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5838 u114 114) u115 115),Z864,Z864⟩,(R u116 (R u100 Z1854 100) 116),Z3355⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4989 u96 96) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1116 94),Z6901,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u100 Z2057 100),Z3570⟩,⟨⟨(R u1 Z398 1),(R (R Z5241 u96 96) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z7163,Z1369,Z1369⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3825⟩,⟨⟨Z663,(R Z5540 u124 124),Z663,Z663⟩,⟨Z1574,Z7579,Z1574,Z1574⟩,(R u120 Z2854 120),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z6725,Z940,Z940⟩,Z1893,Z3413⟩,⟨⟨Z296,(R (R Z5071 u84 84) u124 124),Z296,Z296⟩,⟨(R u71 Z1163 71),Z6949,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2089 57),Z3641⟩,⟨⟨(R Z461 u12 12),(R (R Z5305 u115 115) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,Z7298,Z1392,Z1392⟩,(R u111 Z2443 111),Z3875⟩,⟨⟨Z705,(R Z5610 u96 96),Z705,Z705⟩,Z1605,(R u57 Z2946 57),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4892 u12 12) u76 76) u114 114) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z6795,Z984,Z984⟩,Z1931,Z3454⟩,⟨⟨(R u71 Z325 71),(R (R Z5117 u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7049,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2164,Z3707⟩,⟨⟨(R Z517 u12 12),(R Z5391 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z7400,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u57 Z2509 57),(R (R (R Z4044 u12 12) u76 76) u124 124)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5630 u96 96) u124 124),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,(R u65 Z1700 65),(R u57 Z3034 57),(R (R (R Z4782 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,Z6869,Z1075,Z1075⟩,(R u7 Z1996 7),Z3519⟩,⟨⟨(R u7 Z343 7),(R (R Z5173 u84 84) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7084,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u111 Z2234 111),Z3775⟩,⟨⟨Z621,(R Z5471 u124 124),Z621,Z621⟩,⟨(R Z1499 u125 125),Z7492,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2740 u54 54) u61 61),(R Z4372 u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5652 u96 96) u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R Z1763 u114 114),(R u64 (R u62 Z3277 62) 64),(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5848 u124 124),Z882,Z882⟩,(R u116 (R u100 Z1858 100) 116),Z3373⟩,⟨⟨Z247,(R Z5019 u124 124),Z247,Z247⟩,⟨(R u7 Z1132 7),Z6918,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u100 Z2067 100),Z3595⟩,⟨⟨(R u65 Z422 65),(R Z5262 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z7198,Z1376,Z1376⟩,(R u111 Z2336 111),Z3837⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5575 u114 114) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1579,Z7588,Z1579,Z1579⟩,Z2865,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4872 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z6734,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z1899,Z3422⟩,⟨⟨(R u7 Z306 7),(R Z5080 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z6972,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2117 121),Z3647⟩,⟨⟨Z476,(R Z5327 u96 96),Z476,Z476⟩,⟨Z1396,Z7310,Z1396,Z1396⟩,(R u111 Z2451 111),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5615 u96 96) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u64 Z1615 64),(R u121 Z2956 121),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4903 u12 12) u76 76) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z6802,Z1044,Z1044⟩,Z1957,Z3472⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z7057,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2183 u110 110) u122 122),Z3715⟩,⟨⟨(R Z540 u76 76),(R (R Z5406 u114 114) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,Z7413,Z1461,Z1461⟩,(R u121 Z2550 121),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z774,(R Z5634 u96 96),Z774,Z774⟩,Z1712,(R u64 Z3090 64),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4964 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z6887,Z1082,Z1082⟩,(R u71 Z2013 71),Z3531⟩,⟨⟨(R u71 Z363 71),(R (R Z5188 u84 84) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1325 94),Z7103,(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2245,Z3782⟩,⟨⟨Z638,(R (R Z5497 u114 114) u124 124),Z638,Z638⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7508,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2758,(R Z4428 u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z5745 u115 115) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1789 u36 36),Z3319,(R (R Z4816 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4859 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5871 u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u100 Z1862 100),Z3380⟩,⟨⟨Z270,(R (R Z5042 u114 114) u115 115),Z270,Z270⟩,⟨(R u7 Z1141 7),Z6923,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2071,Z3610⟩,⟨⟨(R u65 Z430 65),(R Z5290 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z7205,Z1384,Z1384⟩,(R u111 Z2432 111),Z3858⟩,⟨⟨Z683,(R Z5601 u96 96),Z683,Z683⟩,⟨Z1594,Z7592,Z1594,Z1594⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4879 u12 12) u76 76),Z35,Z35⟩,⟨Z971,Z6764,Z971,Z971⟩,Z1914,Z3428⟩,⟨⟨(R u7 Z316 7),(R (R Z5096 u84 84) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z6988,Z1182,Z1182⟩,(R u121 Z2126 121),Z3663⟩,⟨⟨(R Z488 u76 76),(R Z5344 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1403,Z7339,Z1403,Z1403⟩,Z2472,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R Z5619 u96 96) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u1 Z1663 1),(R u121 Z2963 121),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4916 u84 84) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,Z6814,Z1053,Z1053⟩,(R (R Z1975 u110 110) u118 118),Z3498⟩,⟨⟨(R u7 Z335 7),(R (R Z5146 u84 84) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z7064,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2189,Z3732⟩,⟨⟨Z545,(R Z5432 u96 96),Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),Z7440,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4204 u96 96)⟩,⟨⟨(R Z783 u12 12),(R (R Z5639 u96 96) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1735 u36 36),Z3255,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4980 u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6891,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u111 (R u71 Z2021 71) 111),Z3547⟩,⟨⟨(R u71 Z367 71),(R Z5206 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,Z7130,Z1341,Z1341⟩,(R (R Z2266 u12 12) u36 36),Z3801⟩,⟨⟨Z647,(R Z5513 u96 96),Z647,Z647⟩,⟨Z1553,Z7518,Z1553,Z1553⟩,(R (R Z2769 u118 118) u125 125),(R Z4444 u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z5777 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z1845 100),Z3325,(R (R Z4822 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z6717,Z924,Z924⟩,Z1871,Z3386⟩,⟨⟨Z289,(R Z5059 u84 84),Z289,Z289⟩,⟨(R u7 Z1148 7),Z6934,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u120 (R u100 Z2075 100) 120),Z3632⟩,⟨⟨Z446,(R Z5299 u114 114),Z446,Z446⟩,⟨Z1388,Z7293,Z1388,Z1388⟩,(R u111 Z2437 111),Z3863⟩,⟨⟨(R u94 Z690 94),(R (R Z5606 u96 96) u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1601 u96 96),Z7646,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u57 Z2939 57),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z6780,Z976,Z976⟩,Z1923,Z3445⟩,⟨⟨(R u71 Z320 71),(R Z5105 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z7005,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2151,Z3690⟩,⟨⟨(R Z492 u76 76),(R (R Z5350 u96 96) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1412,Z7384,Z1412,Z1412⟩,(R u111 Z2489 111),(R (R (R Z4031 u12 12) u76 76) u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z5625 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u65 Z1692 65),(R u57 Z3021 57),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z6833,Z1067,Z1067⟩,(R u7 Z1984 7),Z3505⟩,⟨⟨(R u7 Z339 7),(R Z5158 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z7072,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 Z2226 111),Z3738⟩,⟨⟨Z609,(R (R Z5437 u96 96) u114 114),Z609,Z609⟩,⟨(R u94 Z1481 94),Z7475,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2632,(R Z4319 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5645 u96 96) u115 115) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u100 Z1749 100),(R u64 (R u62 Z3265 62) 64),(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4984 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z6895,Z1108,Z1108⟩,(R Z2052 u36 36),Z3564⟩,⟨⟨Z386,(R Z5233 u124 124),Z386,Z386⟩,⟨Z1352,Z7148,Z1352,Z1352⟩,(R (R Z2291 u76 76) u124 124),Z3809⟩,⟨⟨Z652,(R Z5517 u96 96),Z652,Z652⟩,⟨Z1558,Z7527,Z1558,Z1558⟩,(R Z2849 u56 56),(R Z4456 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5794 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u116 (R u100 Z1850 100) 116),Z3341,(R (R (R Z4828 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4833 u12 12) u76 76) u96 96) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R (R Z5841 u114 114) u124 124),Z875,Z875⟩,(R u100 Z1855 100),Z3357⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4990 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1119 94),Z6903,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u120 Z2059 120),Z3574⟩,⟨⟨(R u65 Z415 65),(R (R Z5242 u96 96) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z7169,Z1372,Z1372⟩,(R (R Z2320 u46 46) u61 61),Z3830⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5549 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1576,Z7581,Z1576,Z1576⟩,(R u120 Z2855 120),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4869 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z6726,Z942,Z942⟩,Z1894,Z3415⟩,⟨⟨Z297,(R Z5072 u84 84),Z297,Z297⟩,⟨(R u71 Z1165 71),Z6955,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2095 57),Z3642⟩,⟨⟨(R Z462 u12 12),(R Z5308 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,Z7303,Z1393,Z1393⟩,(R u111 Z2448 111),Z3881⟩,⟨⟨(R u7 Z707 7),(R (R Z5611 u96 96) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1611,(R u57 Z2947 57),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4896 u12 12) u76 76) u115 115) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,Z6796,Z987,Z987⟩,Z1937,Z3469⟩,⟨⟨(R u71 Z326 71),(R (R Z5118 u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z7054,Z1235,Z1235⟩,Z2166,Z3708⟩,⟨⟨(R Z518 u12 12),(R Z5395 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z7401,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,(R u57 Z2512 57),(R Z4071 u96 96)⟩,⟨⟨Z758,(R Z5631 u96 96),Z758,Z758⟩,(R u65 Z1701 65),(R u121 Z3056 121),(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4939 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z6884,Z1076,Z1076⟩,(R u71 Z2007 71),Z3521⟩,⟨⟨(R u7 Z344 7),(R (R Z5176 u84 84) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7085,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2239,Z3776⟩,⟨⟨Z625,(R Z5476 u115 115),Z625,Z625⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7494,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2741 u54 54) u61 61),Z4408⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5715 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1765,(R u64 (R u62 Z3280 62) 64),(R (R (R Z4811 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4850 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R Z5852 u124 124),Z885,Z885⟩,(R u100 Z1859 100),Z3375⟩,⟨⟨Z267,Z5021,Z267,Z267⟩,⟨(R u7 Z1135 7),Z6919,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u120 (R u100 Z2068 100) 120),Z3596⟩,⟨⟨(R u65 Z424 65),(R Z5266 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z7202,Z1378,Z1378⟩,(R (R Z2346 u110 110) u125 125),Z3840⟩,⟨⟨Z679,(R (R Z5579 u115 115) u124 124),Z679,Z679⟩,⟨Z1590,Z7589,Z1590,Z1590⟩,Z2866,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4874 u12 12) u76 76) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z6737,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z1902,Z3424⟩,⟨⟨(R u7 Z308 7),(R Z5081 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z6976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2119 121),Z3649⟩,⟨⟨Z484,(R Z5341 u96 96),Z484,Z484⟩,⟨Z1398,Z7316,Z1398,Z1398⟩,(R u111 Z2452 111),(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5616 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u64 Z1616 64),(R u121 Z2957 121),(R (R (R (R Z4763 u12 12) u76 76) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z6807,Z1046,Z1046⟩,Z1963,Z3473⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5122 u84 84) u96 96) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z7058,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2185 u110 110) u122 122),Z3725⟩,⟨⟨(R Z541 u76 76),(R Z5407 u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1464,Z7418,Z1464,Z1464⟩,(R u121 Z2551 121),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R Z779 u12 12),(R (R Z5636 u96 96) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1729,(R (R Z3095 u52 52) u58 58),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4966 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z6888,Z1088,Z1088⟩,(R u71 Z2016 71),Z3534⟩,⟨⟨(R u71 Z364 71),(R (R Z5192 u84 84) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1326 94),Z7114,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2248,Z3783⟩,⟨⟨Z641,(R Z5508 u124 124),Z641,Z641⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7512,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2761,(R Z4440 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5759 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1790 u36 36),Z3321,(R (R Z4817 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4860 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u114 114),Z6713,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u116 (R u100 Z1863 100) 116),Z3382⟩,⟨⟨Z286,(R (R Z5045 u114 114) u124 124),Z286,Z286⟩,⟨(R u7 Z1143 7),Z6928,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u120 Z2072 120),Z3611⟩,⟨⟨(R u65 Z431 65),(R Z5292 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z7206,Z1385,Z1385⟩,(R u111 Z2433 111),Z3859⟩,⟨⟨(R u94 Z684 94),(R (R Z5602 u96 96) u114 114),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1597,Z7593,Z1597,Z1597⟩,(R u120 Z2914 120),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,Z6765,Z972,Z972⟩,Z1919,Z3430⟩,⟨⟨(R u7 Z317 7),(R (R Z5100 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z6992,Z1193,Z1193⟩,(R u121 Z2128 121),Z3665⟩,⟨⟨(R Z489 u76 76),(R Z5345 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1405,Z7349,Z1405,Z1405⟩,(R u64 Z2474 64),(R (R (R Z4000 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5620 u96 96) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u1 Z1666 1),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4771 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4919 u84 84) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z6818,Z1056,Z1056⟩,(R (R Z1976 u110 110) u118 118),Z3500⟩,⟨⟨(R u7 Z336 7),(R Z5148 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z7068,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2198,Z3733⟩,⟨⟨Z599,(R Z5433 u96 96),Z599,Z599⟩,⟨(R u94 Z1475 94),Z7449,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2584 u52 52) u58 58),(R Z4248 u124 124)⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5641 u96 96) u114 114) u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,(R Z1738 u36 36),(R u111 Z3256 111),(R (R (R Z4794 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4981 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1103,Z6892,Z1103,Z1103⟩,(R u71 Z2022 71),Z3548⟩,⟨⟨(R u71 Z368 71),Z5207,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1346,Z7133,Z1346,Z1346⟩,Z2269,Z3803⟩,⟨⟨Z649,(R Z5514 u96 96),Z649,Z649⟩,⟨Z1554,Z7522,Z1554,Z1554⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4447 u96 96) u114 114)⟩,⟨⟨(R u65 Z847 65),(R (R Z5781 u115 115) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u116 (R u100 Z1847 100) 116),Z3326,(R (R (R Z4824 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4864 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6719,Z926,Z926⟩,Z1873,Z3388⟩,⟨⟨Z293,(R (R Z5060 u84 84) u96 96),Z293,Z293⟩,⟨(R u7 Z1149 7),Z6936,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u120 Z2076 120),Z3633⟩,⟨⟨Z447,(R (R Z5301 u114 114) u124 124),Z447,Z447⟩,⟨Z1389,Z7294,Z1389,Z1389⟩,(R u111 Z2439 111),Z3864⟩,⟨⟨(R u94 Z692 94),(R Z5607 u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1602 u96 96),Z7691,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u57 Z2940 57),(R (R (R Z4749 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4885 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,Z6782,Z978,Z978⟩,Z1924,Z3446⟩,⟨⟨(R u71 Z321 71),(R Z5111 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z7010,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2157 u46 46) u58 58),Z3691⟩,⟨⟨Z512,(R Z5351 u96 96),Z512,Z512⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z7388,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2498,(R (R (R Z4041 u12 12) u76 76) u124 124)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5626 u96 96) u114 114),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R u65 Z1694 65),(R u57 Z3022 57),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4931 u114 114),Z87,Z87⟩,⟨Z1070,Z6835,Z1070,Z1070⟩,(R u7 Z1987 7),Z3506⟩,⟨⟨(R u7 Z340 7),(R (R Z5163 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z7073,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u111 Z2228 111),Z3739⟩,⟨⟨Z612,(R (R Z5438 u96 96) u115 115),Z612,Z612⟩,⟨Z1485,Z7485,Z1485,Z1485⟩,(R Z2635 u52 52),(R Z4320 u96 96)⟩,⟨⟨(R Z806 u76 76),(R (R Z5646 u96 96) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u100 Z1751 100),(R u64 (R u62 Z3267 62) 64),(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4985 u96 96) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1110 94),Z6896,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R (R Z2053 u36 36) u56 56),Z3566⟩,⟨⟨Z387,(R Z5236 u96 96),Z387,Z387⟩,⟨Z1358,Z7154,Z1358,Z1358⟩,Z2295,Z3818⟩,⟨⟨Z653,(R (R Z5519 u96 96) u124 124),Z653,Z653⟩,⟨Z1560,Z7530,Z1560,Z1560⟩,(R Z2850 u56 56),(R Z4467 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5800 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u100 Z1851 100),Z3351,(R (R (R Z4829 u12 12) u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24719 ok24719)
