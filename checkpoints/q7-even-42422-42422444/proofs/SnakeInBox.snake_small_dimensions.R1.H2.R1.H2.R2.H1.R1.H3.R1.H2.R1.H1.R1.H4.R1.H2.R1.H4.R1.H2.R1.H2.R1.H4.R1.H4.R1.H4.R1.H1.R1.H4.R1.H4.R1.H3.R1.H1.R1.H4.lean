import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s15224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 675616913140924428) (lf 90117) (lf 90117)) (lf 1387137825643986964) (lf 1720444884563640414) (lf 8456159276)) (node (node (lf 81000834017446539126980612) (lf 7674539170375017906196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 57729796874249) (lf 3359035) (lf 119855223881782)) (node (node (lf 117657878806662) (lf 8560054952304818077732) (lf 117657878806662) (lf 117657878806662)) (lf 14295916693) (lf 3375481) (lf 981902374564741206)) (node (lf 11476983971) (lf 61029942616135) (lf 9060679756) (lf 7305604282303086018568))) (node (node (node (lf 1597575) (lf 738667307924226060) (lf 1597575) (lf 1597575)) (lf 1597507) (lf 3195149) (lf 8053882924)) (node (node (lf 1695883) (lf 7453250299084138692628) (lf 1695883) (lf 1695883)) (lf 1495239061920104460) (lf 3375437) (lf 102263037919290)) (node (lf 120409073901723) (lf 15101255893) (lf 954848892238331932) (lf 1035951067651424352)) (node (lf 1368201) (lf 8781695141208057757862) (lf 1035951068658057312) (lf 7231871349203642138632))) (node (node (node (lf 13221568645) (lf 8560054939110678544396) (lf 13221568645) (lf 13221568645)) (lf 55531042054213) (lf 3473693) (lf 8053686324)) (node (node (lf 14026940553) (lf 882787994900496406) (lf 14026940553) (lf 14026940553)) (lf 16040730831) (lf 3424599) (lf 8053882952)) (node (lf 86322065875085) (lf 1826911) (lf 9329164332) (lf 630578717843881992)) (node (lf 95668988559498) (lf 13503584176538181550126) (lf 9329115242) (lf 7453367386077380771848))) (node (node (node (lf 1122313) (lf 8560199054298754662412) (lf 1122313) (lf 1122313)) (lf 98531217821735768226848774) (lf 3506477) (lf 126452293746740)) (node (node (lf 5704687637) (lf 7453250302382673575962) (lf 5704687637) (lf 5704687637)) (lf 5839167571) (lf 3359083) (lf 8456536140)) (node (lf 1302679) (lf 53332689952801) (lf 9328754760) (lf 7674512142180183867400)) (node (lf 1433771) (lf 1859795) (lf 963856090218020892) (lf 5534689831825006821388)))) (node (node (node (node (lf 548875) (lf 6272586616372495335436) (lf 548875) (lf 548875)) (lf 1396180759362289702) (lf 3187075) (lf 8456306732)) (node (node (lf 139275) (lf 891794094777696276) (lf 139275) (lf 139275)) (lf 58829979623499) (lf 3350935) (lf 8456536118)) (node (node (lf 2214780937) (lf 8191237164420267802660) (lf 2214780937) (lf 2214780937)) (lf 47834326425623) (lf 3539321) (lf 1035945570093285462)) (node (lf 29140078338053) (lf 131407277777123) (lf 116557293060180) (lf 882780298318970888))) (node (node (node (lf 1335443) (lf 8191093036038052151308) (lf 1335443) (lf 1335443)) (lf 5033746499) (lf 3244303) (lf 8053932076)) (node (node (lf 1433759) (lf 8560172037099036901396) (lf 1433759) (lf 1433759)) (lf 5436465227) (lf 3539277) (lf 8053686344)) (node (lf 8043618172539944263818) (lf 1794139) (lf 85771236081692) (lf 126451891093604)) (node (lf 1908901) (lf 1908841) (lf 123154631475296) (lf 8560036922513145774088))) (node (node (node (lf 11074183301) (lf 909804095509233676) (lf 11074183301) (lf 11074183301)) (lf 14228693186) (lf 3211553) (lf 116556286296116)) (node (node (lf 1812127763) (lf 8560172038198548529174) (lf 1812127763) (lf 1812127763)) (lf 14966972615) (lf 3473755) (lf 8456585288)) (node (lf 86321998758028) (lf 105785658228184424664121374) (lf 123154362794036) (lf 7674476113383164837896)) (node (lf 26941055131661) (lf 1958121) (lf 954848888547082268) (lf 8781532959386884407304))) (node (node (node (lf 106507) (lf 6051207677487115059220) (lf 106507) (lf 106507)) (lf 1035941177349128326) (lf 3244337) (lf 1008908577555300406)) (node (node (lf 85771907383428) (lf 765702099425329184) (lf 85771907383428) (lf 85771907383428)) (lf 14698586323) (lf 3506539) (lf 8456699980)) (node (lf 6509830173) (lf 15101313232) (lf 6711476235) (lf 5682272789415183171592)) (node (lf 1958063) (lf 8523817079) (lf 1008892086894460956) (lf 6124985642184786214924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781343810401557757964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 172627285393434) (lf 3293443) (lf 116556286296108)) (node (node (lf 81605370723245044590002182) (lf 6125057704176870785044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 113263322349706) (lf 3211591) (lf 8456585270)) (node (node (lf 1269787) (lf 7674755355251759988778) (lf 1269787) (lf 1269787)) (lf 14967038163) (lf 3383707) (lf 119854821310554)) (node (lf 10846928735012479320070) (lf 131407143526567) (lf 117657073287254) (lf 1044909887320227848))) (node (node (node (lf 4630585349) (lf 7231871351402665394188) (lf 4630585349) (lf 4630585349)) (lf 13624713411) (lf 3227925) (lf 8053506100)) (node (node (lf 1187857) (lf 693636808134836246) (lf 1187857) (lf 1187857)) (lf 6375989323) (lf 3375445) (lf 116556688949320)) (node (lf 18143888236565) (lf 1558297154224209946) (lf 4832198667) (lf 126451891126374)) (node (lf 1400875) (lf 61030076604459) (lf 9329115236) (lf 7305676339897124077576))) (node (node (node (lf 73735) (lf 7305793435686459179020) (lf 73735) (lf 73735)) (lf 116561454579844) (lf 3227943) (lf 119854821228596)) (node (node (lf 12013723795) (lf 765696601867157530) (lf 12013723795) (lf 12013723795)) (lf 53331750412361) (lf 3440993) (lf 116556688949324)) (node (lf 2214846487) (lf 123710025195679) (lf 9329115188) (lf 666607513789169672)) (node (lf 1351106279510409228) (lf 15973810384) (lf 85770363125788) (lf 8560181037701221892104))) (node (node (node (lf 1155211) (lf 7453160227091591118868) (lf 1155211) (lf 1155211)) (lf 57729259987013) (lf 3391797) (lf 8053686326)) (node (node (lf 1237015) (lf 999906875724562464) (lf 1237015) (lf 1237015)) (lf 14698569923) (lf 3285391) (lf 1008922873220038740)) (node (lf 2617548835) (lf 57731139264581) (lf 9329115208) (lf 7231799291609604079624)) (node (lf 1466419) (lf 8523800663) (lf 85769960898588) (lf 7305577262904345001996)))) (node (node (node (node (lf 1335429) (lf 891789696731185164) (lf 1335429) (lf 1335429)) (lf 102816283967642) (lf 3514795) (lf 119854821228588)) (node (node (lf 1433745) (lf 7674584206371291693076) (lf 1433745) (lf 1433745)) (lf 44535388921925) (lf 3490121) (lf 102262635069498)) (node (node (lf 85232590957989897410068490) (lf 8560199085085080240196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14430036119) (lf 123154362793995) (lf 119855224012890)) (node (lf 1035923583015338118) (lf 131407143297191) (lf 119855828107354) (lf 7674584199774221926408))) (node (node (node (lf 4630814725) (lf 7305676342096147333132) (lf 4630814725) (lf 4630814725)) (lf 15235375299) (lf 3195163) (lf 8053653556)) (node (node (lf 5436088337) (lf 7231862349700968775702) (lf 5436088337) (lf 5436088337)) (lf 7449862223) (lf 3490133) (lf 119855223881800)) (node (lf 1279039888305635348) (lf 122060489244874) (lf 9328951340) (lf 5534653800828964536328)) (node (lf 58827831877675) (lf 1630361895557480490) (lf 126451891093515) (lf 891787497708060680))) (node (node (node (lf 1122439) (lf 8781532961585907662860) (lf 1122439) (lf 1122439)) (lf 56630151028807) (lf 3195179) (lf 7114358836)) (node (node (lf 7748434236364146507923) (lf 7453232287984164061210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15101206735) (lf 3424613) (lf 123153356161100)) (node (lf 6375596055) (lf 1008928926440472734) (lf 9329115190) (lf 666607514862911496)) (node (lf 7449485359) (lf 1666396739890462770) (lf 85770363306012) (lf 8191291192222633558024))) (node (node (node (lf 1155085) (lf 6272586620770541846548) (lf 1155085) (lf 1155085)) (lf 57729259986953) (lf 3522869) (lf 1008923970718318646)) (node (node (lf 5838921751) (lf 1044943972181000224) (lf 5838921751) (lf 5838921751)) (lf 186922681647124) (lf 3424627) (lf 1035944470581657684)) (node (lf 6644097059) (lf 13134550210374361710628) (lf 9060515916) (lf 8191029983444245594120)) (node (lf 12550824099) (lf 16577781975) (lf 7113965612) (lf 8559955859918876213260))))) (node (node (node (node (node (lf 286725) (lf 7231799293808627335180) (lf 286725) (lf 286725)) (lf 169328347742228) (lf 1040505) (lf 102262634922028)) (node (node (lf 79174300680324) (lf 765693303332274196) (lf 79174300680324) (lf 79174300680324)) (lf 12101532530700077023300) (lf 3391803) (lf 123153356161078)) (node (node (lf 117658348609670) (lf 909817289648767012) (lf 117658348609670) (lf 117658348609670)) (lf 14295802005) (lf 3408249) (lf 1008923972329013334)) (node (lf 15235113123) (lf 61029942616103) (lf 9329115212) (lf 7453178234893030866952))) (node (node (node (lf 1204363) (lf 7305649320498383061004) (lf 1204363) (lf 1204363)) (lf 4765294659) (lf 3326221) (lf 8456536108)) (node (node (lf 1302663) (lf 7674611227969055965204) (lf 1302663) (lf 1302663)) (lf 1495237412451287052) (lf 3440973) (lf 1035930176930496570)) (node (lf 120409073868947) (lf 1753300) (lf 963856091224653852) (lf 123153356243040)) (node (lf 1908903) (lf 9076843046387410583718) (lf 123154362990688) (lf 7305658325498614562824))) (node (node (node (lf 10000375941) (lf 8781415867995595816972) (lf 10000375941) (lf 10000375941)) (lf 55531042086981) (lf 3490077) (lf 8456339508)) (node (node (lf 114358941221000) (lf 7305793441184017317910) (lf 114358941221000) (lf 114358941221000)) (lf 13893198023) (lf 3359067) (lf 8456536136)) (node (lf 86321998758028) (lf 69825498701911) (lf 4832264203) (lf 7231754255613330292744)) (node (lf 102266259726474) (lf 16040911055) (lf 9329164408) (lf 7674728314962298044424))) (node (node (node (lf 9740205138888510980100) (lf 8781559983183671934988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 98531217821735768159698950) (lf 3522861) (lf 8053932084)) (node (node (lf 46732801187861) (lf 7674611231267590848538) (lf 46732801187861) (lf 46732801187861)) (lf 6107603027) (lf 3391851) (lf 126451891093580)) (node (lf 14966579351) (lf 6510223393) (lf 119856096297032) (lf 8191020976244990836744)) (node (lf 16040452267) (lf 1859763) (lf 963856090620674076) (lf 5682263784414951669772)))) (node (node (node (node (lf 286739) (lf 7231817308207136849932) (lf 286739) (lf 286739)) (lf 1396180759362289686) (lf 3195139) (lf 8053686316)) (node (node (lf 385035) (lf 909808493555613716) (lf 385035) (lf 385035)) (lf 99739700883462732043010058) (lf 3547567) (lf 126451891093558)) (node (node (lf 2214764553) (lf 909820588183650346) (lf 2214764553) (lf 2214764553)) (lf 52232641372183) (lf 3187075) (lf 117655798104150)) (node (lf 55528894341157) (lf 131407277777095) (lf 116554944118795) (lf 891787497707929608))) (node (node (node (lf 1597587) (lf 8560027917512914272268) (lf 1597587) (lf 1597587)) (lf 5570617411) (lf 3260687) (lf 8456585260)) (node (node (lf 1695903) (lf 7453376399873705295892) (lf 1695903) (lf 1695903)) (lf 5436465223) (lf 3178833) (lf 8456339528)) (node (lf 8043618171440365453450) (lf 52232909840411) (lf 85771236130844) (lf 8053932132)) (node (lf 15637717129) (lf 57731273498697) (lf 7114358795) (lf 8781397851398063046664))) (node (node (node (lf 13221666949) (lf 936825693676109836) (lf 13221666949) (lf 13221666949)) (lf 116561454579844) (lf 3244321) (lf 116556688949300)) (node (node (lf 5570256915) (lf 7674737329858134196246) (lf 5570256915) (lf 5570256915)) (lf 16040714439) (lf 3162463) (lf 8456699976)) (node (lf 10537304204) (lf 105785658228184424395685918) (lf 6711312395) (lf 8559919828922833928200)) (node (lf 24741897609229) (lf 1958097) (lf 85769960456220) (lf 7453376393276635529224))) (node (node (node (lf 221195) (lf 6272568606372032331796) (lf 221195) (lf 221195)) (lf 1035945575395639430) (lf 3309873) (lf 102262634922038)) (node (node (lf 116558702747794) (lf 909820588183601184) (lf 116558702747794) (lf 116558702747794)) (lf 14295916691) (lf 3539307) (lf 963886876543598676)) (node (lf 6509830161) (lf 6913040483) (lf 7114129419) (lf 675614713043927048)) (node (lf 1369121227842879504) (lf 8121147495) (lf 85769960849436) (lf 6272559594774731063308)))) (node (node (node (node (lf 1106053) (lf 738667307118886924) (lf 1106053) (lf 1106053)) (lf 1414162721943142426) (lf 3318163) (lf 116556688949292)) (node (node (lf 1187979) (lf 6272631656766815633428) (lf 1187979) (lf 1187979)) (lf 119860593516682) (lf 3227975) (lf 8456699958)) (node (node (lf 50031738724379) (lf 8191264189316566958122) (lf 50031738724379) (lf 50031738724379)) (lf 14967038151) (lf 3408255) (lf 119855223963738)) (node (lf 10847144907794593103878) (lf 127008828350631) (lf 117656804900950) (lf 6272631650169745866760))) (node (node (node (lf 1409392645) (lf 7453232280287582666764) (lf 1409392645) (lf 1409392645)) (lf 13624729795) (lf 3227927) (lf 8456159284)) (node (node (lf 2214731789) (lf 891795194289324054) (lf 2214731789) (lf 2214731789)) (lf 7449731147) (lf 3391829) (lf 117655797940296)) (node (lf 18143888236557) (lf 1558295504352788506) (lf 5100634123) (lf 126452293894246)) (node (lf 32438747504683) (lf 1630363545429098570) (lf 8456536075) (lf 7453250292487068925960))) (node (node (node (lf 188423) (lf 7453367388276404027404) (lf 188423) (lf 188423)) (lf 14228693124) (lf 3260711) (lf 119855223881780)) (node (node (lf 14161207443) (lf 882790193923620890) (lf 14161207443) (lf 14161207443)) (lf 53331750395977) (lf 3514795) (lf 117655797940300)) (node (lf 6375612447) (lf 123710025162959) (lf 9329164340) (lf 6051198663690790535176)) (node (lf 1433647) (lf 811091) (lf 85769960620060) (lf 8781541966586139164680))) (node (node (node (lf 1269899) (lf 7674521155976508391444) (lf 1269899) (lf 1269899)) (lf 40136939708425) (lf 3424565) (lf 8456339510)) (node (node (lf 3691175955) (lf 1044942872669356064) (lf 3691175955) (lf 3691175955)) (lf 14698569875) (lf 3482023) (lf 116555346903124)) (node (lf 2885984291) (lf 57731139018789) (lf 8456306695) (lf 7305586267904576503816)) (node (lf 3691421747) (lf 8523800631) (lf 85770363551772) (lf 7453151215494289850380)))) (node (node (node (node (lf 1597573) (lf 909804095509102604) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 3178761) (lf 119855223881772)) (node (node (lf 1695889) (lf 8560027921910960783380) (lf 1695889) (lf 1695889)) (lf 44535388921869) (lf 3195211) (lf 954865383637680186)) (node (lf 102815008792731) (lf 122609976631495) (lf 126452897726475) (lf 119855224127578)) (node (lf 1368229) (lf 135805189808295) (lf 119856096542810) (lf 8191093033839028895752))) (node (node (node (lf 9463472261) (lf 7453250294686092181516) (lf 9463472261) (lf 9463472261)) (lf 1613893) (lf 3277083) (lf 8456306740)) (node (node (lf 5436219409) (lf 8560027923010472411158) (lf 5436219409) (lf 5436219409)) (lf 14027448523) (lf 3539285) (lf 123153356161096)) (node (lf 1279039888305635340) (lf 122060489244826) (lf 7113900043) (lf 5682227753418909384712)) (node (lf 90067113590792198824411146) (lf 1957999) (lf 126453166309478) (lf 936823494652854280))) (node (node (node (lf 1237127) (lf 7453376395475658784780) (lf 1237127) (lf 1237127)) (lf 56630687899719) (lf 3375405) (lf 8053882932)) (node (node (lf 1220629) (lf 765696602269892634) (lf 1220629) (lf 1220629)) (lf 15101206673) (lf 3457381) (lf 123153758814284)) (node (lf 10671579287) (lf 1004422578034032798) (lf 9060728886) (lf 7231790284410349322248)) (node (lf 3154468903) (lf 2023651) (lf 954848890023739420) (lf 8560226073697495678984))) (node (node (node (lf 42334217805837) (lf 7231817312605183361044) (lf 42334217805837) (lf 42334217805837)) (lf 57729796874309) (lf 3359031) (lf 117655797940278)) (node (node (lf 84023517546408279781031942) (lf 7453250307880231714852) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531270608053633044) (lf 3506547) (lf 116556286476372)) (node (lf 11476967587) (lf 1603336999258325028) (lf 6711509003) (lf 8559964864919107715080)) (node (lf 12550824083) (lf 16577773782) (lf 8053489708) (lf 8781316788803793485836))))) (node (node (node (node (node (lf 548869) (lf 7305586270103599759372) (lf 548869) (lf 548869)) (lf 30239992635415) (lf 1040481) (lf 102263037575212)) (node (node (lf 85771571798154) (lf 81367081943060) (lf 85771571798154) (lf 85771571798154)) (lf 1663051) (lf 3440955) (lf 123153758814262)) (node (node (lf 2214780949) (lf 1044925280483147812) (lf 2214780949) (lf 2214780949)) (lf 117112082825364) (lf 3449251) (lf 117655798054998)) (node (lf 1351717) (lf 57731273252903) (lf 9060728908) (lf 7674539163777948139528))) (node (node (node (lf 1335435) (lf 7453223273088327909388) (lf 1335435) (lf 1335435)) (lf 5033730115) (lf 3162383) (lf 126451891093548)) (node (node (lf 1433735) (lf 7305793440084505690132) (lf 1433735) (lf 1433735)) (lf 1495239061920055308) (lf 3457357) (lf 102262635315258)) (node (lf 6862900449933387776138) (lf 1835222) (lf 963856091493089308) (lf 123153758896224)) (node (lf 15637733513) (lf 9076870068535266164902) (lf 123154631426144) (lf 7453232278088559411208))) (node (node (node (lf 11074117765) (lf 882782497342357516) (lf 11074117765) (lf 11074117765)) (lf 55530505150469) (lf 3522845) (lf 116554944118836)) (node (node (lf 1204243) (lf 7674728322658879438870) (lf 1204243) (lf 1204243)) (lf 14966972619) (lf 3391835) (lf 126451891093576)) (node (lf 10537353364) (lf 69825364451415) (lf 5100699659) (lf 7305541231908302716936)) (node (lf 102266058326154) (lf 16040911023) (lf 85769960390684) (lf 8191237149027105013768))) (node (node (node (lf 79174032212100) (lf 5682272796012252938260) (lf 79174032212100) (lf 79174032212100)) (lf 127008023044291) (lf 3178801) (lf 8456585268)) (node (node (lf 83418980840616371454885892) (lf 7453376403172240179226) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 6107619411) (lf 3441003) (lf 8053932108)) (node (lf 1826975) (lf 1585320401457250336) (lf 123151745351691) (lf 8559955857719852957704)) (node (lf 1433767) (lf 1728691) (lf 981870488727535644) (lf 666609712812425228)))) (node (node (node (node (lf 548883) (lf 7305604284502109274124) (lf 548883) (lf 548883)) (lf 1531963) (lf 3227907) (lf 8456339500)) (node (node (lf 647179) (lf 936830091722489876) (lf 647179) (lf 647179)) (lf 99740291233317385788735498) (lf 3195205) (lf 126452293746742)) (node (node (lf 153933104447496) (lf 1044928579018031146) (lf 153933104447496) (lf 153933104447496)) (lf 65426780905495) (lf 3219847) (lf 1008926171352268890)) (node (lf 11074289796) (lf 131407277777063) (lf 1035945571099918422) (lf 936823494652723208))) (node (node (node (lf 1597603) (lf 6272640659568023879692) (lf 1597603) (lf 1597603)) (lf 6644359235) (lf 3293455) (lf 8456699948)) (node (node (lf 1695919) (lf 7674737328758622568468) (lf 1695919) (lf 1695919)) (lf 6376005711) (lf 3244369) (lf 116555346772040)) (node (lf 8043618172539877081226) (lf 1558297154224275530) (lf 3490021387) (lf 8456585316)) (node (lf 1908873) (lf 66527500738633) (lf 9329000548) (lf 765686706665242632))) (node (node (node (lf 13221798021) (lf 999876089398820876) (lf 13221798021) (lf 13221798021)) (lf 13222035588) (lf 3162407) (lf 117655797940276)) (node (node (lf 10403094675) (lf 8191246163922941165590) (lf 10403094675) (lf 10403094675)) (lf 16040845519) (lf 3277151) (lf 116555346772044)) (node (lf 1302559) (lf 123710025195735) (lf 9328951348) (lf 5534689829625983565832)) (node (lf 26941055082509) (lf 16040927441) (lf 85770363109404) (lf 7674737322161552801800))) (node (node (node (lf 352267) (lf 675621311187435540) (lf 352267) (lf 352267)) (lf 1035945575865442438) (lf 3326257) (lf 8053653558)) (node (node (lf 116558232961156) (lf 891820483057057824) (lf 116558232961156) (lf 116558232961156)) (lf 14698602707) (lf 3162479) (lf 981901275053113428)) (node (lf 10625756950164884652048) (lf 7181475939) (lf 9329000520) (lf 6272568599774962565128)) (node (lf 1369121227842879504) (lf 8121147479) (lf 85770363502620) (lf 666609713886167052)))) (node (node (node (node (lf 1138821) (lf 765688905285763084) (lf 1138821) (lf 1138821)) (lf 12550824091) (lf 3416479) (lf 117655797940268)) (node (node (lf 1187975) (lf 738671705970737172) (lf 1187975) (lf 1187975)) (lf 119860392116362) (lf 3293511) (lf 102262635036730)) (node (node (lf 85231410240267290920763402) (lf 7453376426261984362564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16577716439) (lf 3441023) (lf 1035947769116541018)) (node (lf 10847144912193109417990) (lf 135805726941383) (lf 119853479051275) (lf 738665108900970504))) (node (node (node (lf 2483134469) (lf 765688905688498188) (lf 2483134469) (lf 2483134469)) (lf 14161600707) (lf 3424537) (lf 102262634922036)) (node (node (lf 3288473609) (lf 6272631657866327261206) (lf 3288473609) (lf 3288473609)) (lf 6375989319) (lf 3424597) (lf 117656200593480)) (node (lf 15944730714125) (lf 122610245066907) (lf 116553870049291) (lf 8456700010)) (node (lf 58827026571307) (lf 1630363545429098538) (lf 126453166194790) (lf 8191120055436793167880))) (node (node (node (lf 319495) (lf 7674728317161321299980) (lf 319495) (lf 319495)) (lf 1630279) (lf 3309863) (lf 123153356161076)) (node (node (lf 12013756563) (lf 891797393312579610) (lf 12013756563) (lf 12013756563)) (lf 12396644407632502292496) (lf 3375461) (lf 117656200593484)) (node (lf 2080595991) (lf 122610245099727) (lf 123154362794038) (lf 6124985639985762959368)) (node (lf 3288719403) (lf 811059) (lf 85770363273244) (lf 7674755336560062316552))) (node (node (node (lf 1400971) (lf 8191029990041315360788) (lf 1400971) (lf 1400971)) (lf 57729796874311) (lf 3473717) (lf 116556286296118)) (node (node (lf 5838659603) (lf 936857579513495584) (lf 5838659603) (lf 5838659603)) (lf 1744981) (lf 3359091) (lf 116556286427220)) (node (lf 2886000675) (lf 1603338648727339076) (lf 9060728904) (lf 7453160220494521352200)) (node (lf 3959857203) (lf 7986798647) (lf 85770363666460) (lf 7674512144379207122956)))) (node (node (node (node (lf 1204359) (lf 6125057699778824273932) (lf 1204359) (lf 1204359)) (lf 1532063) (lf 3227913) (lf 123153356161068)) (node (node (lf 1302667) (lf 747678905225494548) (lf 1302667) (lf 1302667)) (lf 42336231399437) (lf 3244363) (lf 963872582892437562)) (node (lf 102814874558611) (lf 122609976533143) (lf 85771235524636) (lf 123153356193888)) (node (lf 11208532105) (lf 9076870068535266394310) (lf 123154362826848) (lf 8781388844198808289288))) (node (node (node (lf 10000343173) (lf 7674611223571009454092) (lf 10000343173) (lf 10000343173)) (lf 46734412161093) (lf 3391773) (lf 116553870311476)) (node (node (lf 9731940489) (lf 765694403246637078) (lf 9731940489) (lf 9731940489)) (lf 14027448519) (lf 3359063) (lf 123153758814280)) (node (lf 1279038238836817932) (lf 122060489179290) (lf 9329115180) (lf 6051162634893771505672)) (node (lf 90068884478223274941366282) (lf 69826438324327) (lf 126452293746699) (lf 1044909887320358920))) (node (node (node (lf 1368199) (lf 8781541968785162420236) (lf 1368199) (lf 1368199)) (lf 98530627489893313900199942) (lf 3440941) (lf 8456536116)) (node (node (lf 3557007381) (lf 7231889373497756303386) (lf 3557007381) (lf 3557007381)) (lf 123159329751184) (lf 3506533) (lf 7114358860)) (node (lf 1302683) (lf 1843297) (lf 102261292744715) (lf 7305577260705321746440)) (node (lf 7449468967) (lf 2023635) (lf 954848890963263516) (lf 8781587002582412951560))) (node (node (node (lf 80999653353768227677749252) (lf 7305604288900155785236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 44535120437257) (lf 3408183) (lf 117656200593462)) (node (node (lf 86871553228934) (lf 7674611236765148987428) (lf 86871553228934) (lf 86871553228934)) (lf 186922681532436) (lf 3539315) (lf 116556689129556)) (node (lf 12013838499) (lf 1603338648727093284) (lf 9328951372) (lf 6051225685288554807304)) (node (lf 169328347856932) (lf 206716307161192) (lf 8456142892) (lf 6051207673089068548108))))) (node (node (node (node (node (lf 286731) (lf 6125012663782550487052) (lf 286731) (lf 286731)) (lf 65424633159703) (lf 991329) (lf 8053653548)) (node (node (lf 85771370446980) (lf 882786895388737556) (lf 85771370446980) (lf 85771370446980)) (lf 50033081294923) (lf 3473723) (lf 8053882934)) (node (node (lf 1543675913) (lf 7674728330355460833316) (lf 1543675913) (lf 1543675913)) (lf 1761367) (lf 3473785) (lf 117656200708182)) (node (lf 29140078338083) (lf 61029808136231) (lf 1008922871206674443) (lf 8191047997842755108872))) (node (node (node (lf 1597579) (lf 7674584201973245181964) (lf 1597579) (lf 1597579)) (lf 5570601027) (lf 3211535) (lf 126452293746732)) (node (node (lf 1695879) (lf 7674728321559367811092) (lf 1695879) (lf 1695879)) (lf 1695823) (lf 3490125) (lf 102263038083130)) (node (lf 8043492070650799079562) (lf 1835220) (lf 85771235917852) (lf 123153759010912)) (node (lf 1351817) (lf 9076870067985174806694) (lf 123154363039840) (lf 7674593206973476683784))) (node (node (node (lf 13221601413) (lf 891789696731316236) (lf 13221601413) (lf 13221601413)) (lf 97926681079912863791333380) (lf 3178785) (lf 116555346772020)) (node (node (lf 1812111379) (lf 8191237156723686408214) (lf 1812111379) (lf 1812111379)) (lf 16040714443) (lf 3440987) (lf 8053932104)) (node (lf 10537353356) (lf 105784551419033653416149022) (lf 116557561364532) (lf 7453115184498247565320)) (node (lf 26941055131685) (lf 131407076245678) (lf 85770363043868) (lf 8560172030501967134728))) (node (node (node (lf 1138699) (lf 675621310113693716) (lf 1138699) (lf 1138699)) (lf 963883583311200390) (lf 3211569) (lf 8456699956)) (node (node (lf 117108525670533) (lf 8781559990880253329434) (lf 117108525670533) (lf 117108525670533)) (lf 14430150867) (lf 3457387) (lf 8456585292)) (node (lf 2214830097) (lf 15101321425) (lf 9060515912) (lf 8781316786604770230280)) (node (lf 16040452263) (lf 135255098540210) (lf 1008892086491807772) (lf 6051198665889813790732)))) (node (node (node (node (lf 548899) (lf 7453178237092054122508) (lf 548899) (lf 548899)) (lf 172627285393450) (lf 3252619) (lf 116555346772012)) (node (node (lf 647215) (lf 999880487445200916) (lf 647215) (lf 647215)) (lf 981897982089117834) (lf 3162439) (lf 8053932086)) (node (node (lf 153933775536136) (lf 7453367404769078444074) (lf 153933775536136) (lf 153933775536136)) (lf 12618104422856248672278) (lf 3416479) (lf 1008926171754922074)) (node (lf 56628540137507) (lf 131407143526599) (lf 117656804851798) (lf 999873890375434248))) (node (node (node (lf 7158066364012550996100) (lf 747674507178983436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 13356277955) (lf 3326223) (lf 117653515976756)) (node (node (lf 7600842271574581133446) (lf 8191246162823429537812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 5302214727) (lf 3342673) (lf 116556286296136)) (node (lf 1286173) (lf 1558297154224275482) (lf 102258474057739) (lf 8456700004)) (node (lf 127554490237064) (lf 1908967) (lf 9060679780) (lf 7231889363602151653384))) (node (node (node (lf 1105927) (lf 1044912086343614476) (lf 1105927) (lf 1105927)) (lf 116561454579844) (lf 3211559) (lf 117656200593460)) (node (node (lf 10403111059) (lf 8560181045397803286550) (lf 10403111059) (lf 10403111059)) (lf 1712209) (lf 3342687) (lf 116556286296140)) (node (lf 2214846491) (lf 123710025195727) (lf 7113965579) (lf 5682263782215928414216)) (node (lf 1351104630041640972) (lf 1908945) (lf 85769960472604) (lf 8191246156226359771144))) (node (node (node (lf 614411) (lf 7305586274501646270484) (lf 614411) (lf 614411)) (lf 44535120453701) (lf 3375413) (lf 8456306742)) (node (node (lf 116558702747780) (lf 936856480001851424) (lf 116558702747780) (lf 116558702747780)) (lf 14430134419) (lf 3244399) (lf 1008922872817385556)) (node (lf 1335331) (lf 7181492323) (lf 9060679752) (lf 675614714117668872)) (node (lf 167129056133136) (lf 8121147447) (lf 1035913684256079900) (lf 7231790286609372577804)))) (node (node (node (node (lf 1204357) (lf 882782497342226444) (lf 1204357) (lf 1204357)) (lf 12550758555) (lf 3449251) (lf 117656200593452)) (node (node (lf 1302673) (lf 7453223277486374420500) (lf 1302673) (lf 1302673)) (lf 981897982089117834) (lf 3342663) (lf 102263037689914)) (node (node (lf 85232590831888008332066826) (lf 7674755369545411149892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14967038103) (lf 85770966892555) (lf 119854821359706)) (node (lf 15503581351) (lf 135805726941351) (lf 119856096378970) (lf 7231862342004387381256))) (node (node (node (lf 4630618117) (lf 7231889365801174908940) (lf 4630618117) (lf 4630618117)) (lf 14161633475) (lf 3490073) (lf 116553870278708)) (node (node (lf 3288604689) (lf 738672805482364950) (lf 3288604689) (lf 3288604689)) (lf 7449731143) (lf 3473749) (lf 119854821228616)) (node (lf 18143888187405) (lf 122610245001371) (lf 123151745122315) (lf 5460866824533992112136)) (node (lf 58826892337187) (lf 1630363545428901930) (lf 126452897874022) (lf 882780298319101960))) (node (node (node (lf 581639) (lf 8191237151226128269324) (lf 581639) (lf 581639)) (lf 56629748359235) (lf 3326247) (lf 123153758814260)) (node (node (lf 14161240211) (lf 909811792090497050) (lf 14161240211) (lf 14161240211)) (lf 12396644407632502259728) (lf 3391845) (lf 119854821228620)) (node (lf 6375596059) (lf 1008928926708908190) (lf 9060679734) (lf 6272559592575707807752)) (node (lf 3288719399) (lf 679987) (lf 85769960652828) (lf 8191264170624869285896))) (node (node (node (lf 1663115) (lf 693635708623208468) (lf 1663115) (lf 1663115)) (lf 44535120453641) (lf 3506485) (lf 116556688949302)) (node (node (lf 3691241495) (lf 999907975236206624) (lf 3691241495) (lf 3691241495)) (lf 186922681647172) (lf 3391859) (lf 116556689080404)) (node (lf 3422871587) (lf 1603338648727339044) (lf 116557292929100) (lf 7674521149379438624776)) (node (lf 3959873587) (lf 7986667575) (lf 116553870114860) (lf 8191020978444014092300)))) (node (node (node (node (lf 1335431) (lf 6272631652368769122316) (lf 1335431) (lf 1335431)) (lf 12483674270) (lf 3326217) (lf 123153758814252)) (node (node (lf 1433739) (lf 765693303735009300) (lf 1433739) (lf 1433739)) (lf 1495239061920104516) (lf 3342667) (lf 102262635266106)) (node (lf 120409073885339) (lf 9076798001593970114710) (lf 85771235688476) (lf 123153758847072)) (node (lf 15637733541) (lf 9076870068535266394278) (lf 123152013983755) (lf 6272640657369000624136))) (node (node (node (lf 11074084997) (lf 8191120057635816423436) (lf 11074084997) (lf 11074084997)) (lf 55530505183301) (lf 3440925) (lf 7114162228)) (node (node (lf 14026940557) (lf 7231889371298733047830) (lf 14026940557) (lf 14026940557)) (lf 14966989007) (lf 3408215) (lf 7114358856)) (node (lf 1279039888305586188) (lf 120410617757850) (lf 8456077323) (lf 6272523563778688778248)) (node (lf 837765199679471754) (lf 13503516619794991923246) (lf 9060679786) (lf 7305793433487435923464))) (node (node (node (lf 1630343) (lf 8191264172823892541452) (lf 1630343) (lf 1630343)) (lf 98531217785703672605851654) (lf 3457325) (lf 126451891093556)) (node (node (lf 5704491029) (lf 7305676349792728727578) (lf 5704491029) (lf 5704491029)) (lf 1728595) (lf 3539301) (lf 8053882956)) (node (lf 14966579355) (lf 6510338129) (lf 9060319304) (lf 7453151213295266594824)) (node (lf 11745452199) (lf 2023603) (lf 954848891365916700) (lf 8560289124092278980616))) (node (node (node (lf 81000833945388945089052676) (lf 7453178241490100633620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 57729259970569) (lf 3424567) (lf 119854821228598)) (node (node (lf 963857191810515078) (lf 8191120070829955956772) (lf 963857191810515078) (lf 963857191810515078)) (lf 14295916741) (lf 3252619) (lf 116556689244244)) (node (lf 15235063971) (lf 1892455) (lf 7114162187) (lf 6272586614173472079880)) (node (lf 169328347856916) (lf 8523735135) (lf 8053506092) (lf 6272568601973985820684))))))
set_option maxRecDepth 524288 in
private def p15224 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x78405741bb83aa07ac22c81ba92b70adc1c0825e81030a6c0e6895b0101056e0ad80cf01fd09b618982c904d926b643a831310dd26ae10b81c48883110409e424b8642092a4d4c2e105f116f6176833a81df033409240eb81de005c07545b98b7a16e2129c34f05210926124801b04a5269e23c81fc934b12cc26b837507a60bda4d1c2e90609116e267845a934324ec4b7499f823e0cea4cec2e90671266e071813c9333118c0e7421383ea084a4cbc06f00da26522dec4030b7926561b683b893270b8c199499183c2260e10b844c88831294220449580aa12544b089470852001c0c940b584be260c0284031806202d413f8050931f218c1c3885a8253049409480d7067126361c7839507cd252e4a5819293171364263832c91cf0b8c19648e591ce0e1c4724989843a02ba493c165124d0efe1df84129117058402d888a93030c6407f802b04cd25de00b806492bb064c007825e924f07a44934959845e0c4c1648266928b07d4107492d805a0932288c1d7070624b40c9450f862e040a286c0b70379142e13e841d883a01420bec17d03191416208846e8957109425544ff817e020a27ec1d503dd13ee23d846e837b07540e38173037913e601f806489e701544a2445580aa115201ec03d00c9124e0378492800b015c00244f1855a25da276c2b112b9139e155898080c7076c4ac405180a2018a0c8c055032102060348080822f01ac08b411980d6046212fc05704bd01f6034807c84bb015c12e426380ae098a130c05704c1065602a8194851701bc145407f80d201fa146c06f0519136628284f888ff141423f44358a0a10d2269c50509b110f6287843c881b13fc206443189fe10c2212c50b0849122e28584ec88f3122c23c44638916118a222c48b088912e626984b8894f134c253449989a61262221c4d30885138627984e6894b13cc25244db89e6136a208c5110821133e28884e08913122426744af891212ba266c4f10999102e286840a891b143424643d989fa0f6227ac4fb07b1104627a83d880231044008440d881a0042205c40b0021126e02a849a822b053c08a41df80ea077a490c05f1241021e0388086810701c4041429180ee0a4214ac0770529066602e8198837f01d40df41c180ea07020e1c0750385071603a81c4923f01d448f426980be09a207ec05b01f9040e02d8102810b01c4042410180b6040207fc05b01fd049e0398126824b01cc092412b80e604aa135c05f04d509b602f826c84cf017c1334929846624a2445c1e9090106f603681bc822b01ac06381310229206e23a845f89e6117a233c467026604c43f94467903604d4445445988ce1162255c4ab05a9127e244849e8be717cc20185f0930f02ec0f749238082248a215c1c7127d064e02a8192812310ac0484985857a02ba4c1c9510835250621c849088ab1154048449b83b62502247c4910a1a126a149c077052505fe0bf848e852f01dc14b4493816a0abc249497f85520144114897e930301444bfc27704bd0e8e1e683a2885f10bc048497d86060c9a249c27900a2124a4bdc1c703d510962128090883b107427f846903dd25164a2819289ef143c27b83d892f3075c0f7497786c20b5a22ac455032925360088091129a102a4bac05b02c60c5c07f44978912125a213c427012125ce20386bc837701b40dd44838a1e120a211c4af0912108a4b8c0dd01c2176a4b4c9690e69131628784c4885b10b404844b38a1e12ca4b7c1f503fd08460fa821092db07d40fe496b8806198a226c15d043d1026204844c92d3101c3924967807602f4032c05900c9259603c814a89df07dc1084481858202ba228c1f5090110ce27f845081f7014c048843301f512060fe893b0421103e2888480877f114420784ef077d258e055821e83db07644af41bd837a116423381ec88431434210494987b2252426a495f81221094204c40908ca07ba4acc06d00aa05d44af81bd089e143422c445592b21142209c05512bd001622684550812104c20d8495000910a621480908927024421284290812103c20d8493000b0014031496189fe124a4afc17503252576114830b04c5256e0f5842108cf143423344338866256627f842888d7104c2354005800a097a4abc0b701221094204846512ab07640f7443b89e210ea4a5c94b0899254e285844c8873143421c49518a16123a4a7c091087225362868426825301cc094494b8a16106a4a4c51109e9250e03a8942928f104c22a44e38a1e138a4a2c4550122104c216494383c2070a4a0c175032124fe0f5809108ca142c212493d812e026410f412d80e604b249dc93b090111c6287847088f7144423d493b8a2211ba49cc2e305f124de07c820a89f313e41ec44b588fa082a21bc5050969035606b80d507cd105607c832f098a105425f830e8833106421b44c38962130628884c2882f13041968417098d24d625884bd8a2212f2499c1ff08ee106425c82f8887f10fc239c50508e524c607c830e83bf077c0e0431d802e00ac125431b863a0c6c06c492f80ee0b0c1198296925b07b4495c44d02ff142c232417d82fa05fc1f3492980be0b0c1334927859a02ba265c50b09950a3e03b8231051d249602c82bd04d1248e02c80c100c90a3e15d828e92430af4133491f83c6070a1dbc289076d247628184d78a1e135a48dc2890665) (q (ReplayFast.packedGroup 6 0x5de155805902ee1f1c11587af03b60f2450987c913de1f02115c0a5003e07020bbc30302ed028e0798059001a07ac18187c30146016400e801301d208ac116833702821f5414e8748845b02544f3422b8b02100c2c240a3801a028c05a41eb803a004c07641898abe15dc11f858882f30164010801304ea09c40b487c2821f043c079805900be02d43e7800d0147029c051801d00260d6c19080ec821f03cc02c805f016a1f3c1a6810f00b203cc02f805b0ee603e42ab805901e6017c02d877301f2100c2ad40f3816a017c02d80f304fa09cc0bc805f00b60d9c466810911ed05e6465810911e903ce05a80f3001905de0108013049d03ce010801301e605a6181824e81e7017c02d80f304ee26b2079c0c906ce231c08488f08193231408488ee816b03242d184030b4d0036006805f00b20f6c3ae400d801a03cc502827700b602d2079c00d04ee016c079888f10e903ce02d8367016b2804446400d82d201643b180c9060e0164010801306220c5400683670ec2092c07b400d80b2016c3a6804f0a32168c5028761016a0aac13a817902ee08ac216846b001a095c3ac81a90ea6146402781eb0aaa15240c3818901e5003628c800d0b4108ae02c80bb0eb105de02d80590e9a05443a8400d80b205e402e875500b61d340278205001a1d9c0f8838882d301643b1832500b201743aa805b0e9a029c3a883670ec203dc155827504de02e4087825b06120c340b4817902ee01bc035875f0e9e081e19b89f882f3016402e875503ae1d620b4c05900ba1d540b8817902d21354280837907fa16ba0bbc15109e505a60bc817708210036214896104c60034116822b01f6081c0b44205870e0774214896104c60034116822b01f6081c102816987fa1044280410f8b1e100c2c940c980b20d741688819019228143b040c986ba206416880c900b2017c1ae8a050f99032650282d110320324087805d00b21e9c1c38168821f0164087897d140a1f6c12cc2710f85043e02c810f00b20f340d4879c82d30b4440c80c902d20eec02f805d074228420b4c059079e043e0d487988193206416880c906ca134421a810e8193061402e8059035e20641e7805905a21f644be87c3044600e40b487bb00b601643bb815100ba1e9c0b880b7019206420b4c05900d201ac3a4878502d2050428b419183ae013c216894701e60642064c05d00b21e9c0eb805b0eee029c051804f011a096415781930faa113c20580c90f0a229e19b835690330b4402d8819114e25f4467827311da0f3c08488c491db25f41e788ee919f233c02f83cf11e9233e1e7805f00b6042446548a79032229c467827f11e6017c4be88ec91e709fc02f805b12fa042446148cf80be016c456c8cf021223e2453c81900b609cc13c88a7115a235608488f2915b25f440c48a792fa23221edc05b10de0e96084888887430e941ed83a090330b44053809500be206416e88ac90330b44010801304e6281412688a686c70d8c46a813510310d8e09b813110190b46192836304fa0b4402f805b129a25f44d6c8c3021223b24a6c36305a2016c459810b021226b2459c05f00b622cc083888886c7017c168805906c61e2a24ec17113fd0b46168805904ea09dc13787c7141225f43b281051299123e247828a85a309bc13b82d105a6029c051805914161f14193835700b21f141748325060e127419f8a13814e0084148449d8652016402e87a1066e1f04114828b093a25844db83c90f91284620385b6941f1d4439b81330e9d28360c5837c94170084009824c816b017c02c876504ea1d72001c00f000602d2504c05f00b601643bd82750ee5253602f80590f2209d43c548a586d60dd207bc05f01ee09dc13e88a481ef017c02c875d04de1d6a079c0f701e62532503c0e105f9141628281fc940b029c04a82dc911f041c084888e9407047c0a24a018212042c43949c5938a25ba4d4c0e1135127fe0eb84f2800b00140c94319863203fa4fec1dd032527ee04d8099078d27e6118829693ef031c09a8116866b0cd409649f5865604624f9c05302b210b24f8c095012608c4025802e93df0e1c1dfc3b1077d27b616382390521132627084c893d7133c237437188de11e4208850906e20ff24f4c23f075a0dd24f3c147028a010c04149e587560dac1ba829f13c7129c26e49e1899e0eca4efc047010d27761b6837713b7269c26f49d981be26a24ebc0db05f1275612184f589ea274e25c82f68a83100c2a049d189b611d24e7c1f301ba07fa48dc1f303fd220e1b6837690f301d443c891b026604d4441491b90f201c403a87eb026220521dac36d03720ed22a3c2890659148603b80731235147628e80df01ba151a28ec51d01c21482433c8650fc204cc43349cd87ee24da49ac3f701f2037c187893505f1272e1b681b913930a241dc49c783fe271623c84ba938701c4039814692370ba419f48d185ca246a2e1c5a5080a170a1c4c38907cd121e270848690f301c403a80731012234409b88789383008c04e80fc8a57100c29549bf87de07dc0ff84fb041526f6023808293770f9c0c1821893730abc1148263091e0a324dbc2b304520e1c13149b586760a3a2bcc2ed133d159e1b6837a8abf159c2af82410af1159e121823d0acd26ce0ea81d7105926c621981d5082526be02480ec810300d4040445980ea) (ReplayFast.packedGroup 6 0x1b420f84af09e2205201fc16b048e05e4037806900da013c05f803f059e0f2c1e782bb05420a442508233011502fe00c801b038202b4148403f807e02fc0f1808c817f07040168291058e02360d683d0807f07840e0802d052a00c41b4804f007601a4014802d02f60a4416382c3007e209c40988230e7a20a413b83610ac900fe01d816b02f200fc174824d01d20c12045c3a1099e16e41b783b8807f0224046808b00d20944102883110b21d0c42a885104ee000e1c38002807705ac0188141007602fc1b4824700de01a4036803f1226244447583610a6e06242cf403f8132013c01f41df80d601bc03684c1099e265c1dc859507a60cca01dc083008600ec037806d0496077a0f5c11f067905060b5803104b2026c05f8293052200b400d8231046e0cec12b808702820c140b58087031a07aa12cc9bd010a020c00c801b008a096414a8291015a0aec0e081ea84fb047c139c33b07ca08620f5c17900da07ac10288ff11fa0da447483610b3e090c2c34205840a15a411e858a840b062c10241eb80d601bc034806d0546237425084a9023e103c231821303d5091e0bc806f00d201b4123421380d601b410942598036010c4d1829484af026404d81c1005a0a42018c16b02f201bc034806d0062091e29d85ab0316073c23084a7054608fc2b54031848e00c4036806f00d220ec04480010116242c12b80bf017a244447587b304b2277c285890e84b301bc036806b11c201a441d81410216228212bc06900da01bc41d806b11c2021404181410076077e47588a102161eca018c247009e00c404c803f8382070c016817b00d601bc034803f042e203a01fc09b00d601bc05e821711b206bc1d783c90b7209a4472403182d6013c1238007011601bc034824b00be212412b817b03be06340e08861007e01340f1874710a6218c01883831295095e034806f00d6203c0af806703be06bc02c825707a20afc22c4257859a078c05741df80d201bc03683af079216e4431836f077a0ee4275846303bd092e04180190459091e0448001011601ac034806d058a0a44149802d003608c41198337045a202446e88df010613fc05e88e311b61dfc137841c845b07840e0422b870e0e9c2dc4205848614d20efc06900da14fc0ef85b283d701a4036855d0a5e077e0c581ce8323047c052417982f215ea0c4c99703162664275417980d201b4299818b0afe073c22d899682d7153c2a5899709d2129c03780690a8a0a8c296806d09d6118c0b58373039d05ae2a5854f132e1394269836d0a8a0dd411f8542800b02fc04240038006001207bc2430acd032612186e2814f035c19a40a585d20cea051c22f1241016e10c821e809f06040ef4039807209ec1b9824680830b14453401f80820192009c38713f9002e005804f0026007c139827900b6282c1e788c8803f002c00f804e80430cac3ba401f941608b2009c00b009e0084009824d00b603dc13982771189002e00581071416002c0278059020a028c0528367003e1e3a052c00b141604140c440a3864a036c19382e70609025617182f680bf01a40378832809f002c02f80db1166013a02fc00b0216013a02ec137016601fa027c05900be002c02d8773020a1e2a006c3ed0a0e0ff2005c0a7012a002c16e800c806b0e140eb80b7092a098c004800f13fd003650580c9006a002c006834100be017402d8059009e0c9c19281790602062418f83f9014a028c3e987bf0f461f3415c81dd01720d8428c859d047e12aa051ca0b019200d4051800d0682017c02d800b064a0c9c180831f07f202940c4830702f20ea402e8059056a03dc0b5826f06c21e843e483870b4105ae02e8059009e1e9c3ee83870b4216dc28d816b0409029605380a5078d062602f80590f121e34137878a8147017c02c80a30f7e1f3413d87d0814700dc3e3826f0fb5002e0648a0b001a017c02c800b0f16016400fc78900b209c41258790801708ac0648a0b001a017c02c800b0f7e007c12587d0803f016402f827b0f9a029402f8059003e0f2c50987b903821f4c3e581d70f620ae41c183be8017282c064800d04560d0402f805d06d20624190800b045a0ea41c2830b0b1a0f2c1d0400b801a0d041b480a30322032402c800b0e950646125800c8313282c064805903d606243ad40f780b601643b8826f0eed00de13a8258806b016407b8760801702cc0348a0b019208ac0068153045a0ad402c800b0f8e06a43cb87b702e200d44ff82570321002e0598069001a282c064822b02a608b418582b500b2013c111803704fa06a43de81d7085e064424b800a84fb017402c81af04970d041e78368845b016c02c877104de09c43bb83cf0ef508ae0648a0b00be017402c87a30f4209bc13887a7079e1ea20c7c10910dd03260c7827f0192017c02d88ad031e09f406488ce831f017c50580c900b626b2064c18f04ee09cc505805b079e03220c7c27904e6282c02d88d5119105e602d805902a605643b540fb82121f92005c2630016063c07d4177897611e41014169835200d43a9410f82ea13ca079c9d106f902d60ed84128147004c27f400d816a003402f80590042004c07980a306ce1f3c1e787df04e205a2051c0f3001a01640108013021e028c3ec826f02d305a43e240a3801a03cc0878179014609bc0bb805d00b2008400981690f41))) (q (q (ReplayFast.packedGroup 6 0x48401f811104560644142840309f60c8407f851b06da0bdc29686090c0227a406e89d1123514b6174807b0316102c11d823f060a1ad433780e901f201243fe42f786da1834355818b075a037417b83768a371b84311868900f6146606e891b087f10fc09e451793d2142e48e83fc89f70a14230836d080e1b6c30f807b0316102c278c23f0d7913b617484ec8837106c2b344ed89ae11c42b3835f0405134603d82a3027a0d7e11d80db06090cce39383330e410126174804d00920c1201dc35f00760a4c15d836902f1130e4e984dc86bf00ec14982bb06d2092c01d835f0282100c20282d305ba0efc386868306da090c0c582e303e60fcc261439d875e0e721afc293052a00b400d818d04620aec0a0846109a21c9c374862d0486062c484835f120d13461b684070c3e1c3c36d868503160b8c12181f307de130e4a4856688c31cbc1edc4070e3d08ce36584050d7505060a08232879b0aec149438984862692125c9690806092a17cc60101f2185a139c2e301be0be201dc273007e00ec1c483cd0c1e1b342ed86f300f6092435680eb12e208fc3f743cd807609cc1e685df080617721e6c38904e60a141e686f506da18440c586cf00f6102c11f86ae87af1294270846105410f361c48273050a100c36886f70c2601ec1b6818b0cee07cc1eb81fd076611d41dd84db094a0ddc1d483cc871300ec139803f050a17dc31e86470b92192c322807b06da092431b823f0546215c25083ff13c10d960d8899484e700fc142803b04e617cc1b283a707120f6c37384030dc90e2636e807b071208f435f43a78c56100c31443658c7e19642fc807b0486092407580df0fdd09ce1398365074e130c0c58259848603dc26e84df097211e40708258898700ec26185ed080617aa261c3a704e60d94142807b071208f426184030d81130e1398365074e0a1403d8389047a1b0a1d3c03b074e118e2ec84030bad0e9e1398365074e118c0c5826f0482100c354446388061b7a1d3c6e103160e9c137c0e304de159a17bc4df08f20bda1b2c03b06ca0de62e384030b890d9623184ab048609cc1bc840301c60d921bcc37904e512ae30684030c15118e31184030c4111861d982cf08b70eec1e8425584aa1372139c03b04e610d62e684030b9509ce142827d086a107c121807b0546128425484cf088a26540d882730222037c09e44358cba100c32d441d87fe213213ec41d0bf900ee01d827c883f190c2018640883b100c2fd441b93a2080a123c16b048d104e4e389a888170a8c4f1837a87b7090c03d838887af139423981fc879b0a8416783d08797276c07b43c983e607f21dfc62d080a18721d3c2410d550d961b285fe866b0cd40ff438981c60a8c25184a9086e111417d899b05be044419d437981c6188c30682430c020d9648d833584aa11da199c36f077a0eca0a0c40702810c36201865c807700ec08f81468613062c03d81ce8603100c37e416b880e05aa17bc60d0ce6062c0f9820085bb1b6420286e885a71cbc202871c85a3082427d891a84ff2744100426f89ba137c23c84b904b308041eb82fa84ab12e417e425193c60a8a0bcc179080a101c37f424b880a1c8a123c5f5080a179a119c667080a1952115c2f302460cea053c2d3014d084e15d8290840b08cc161829083d7044419841df89a6159a0e2c93b1289070e25c84dc833f0b8c4c9818989860bda0c1c96b0cc905de0bb82fc82f7192c201864882f31bbc20186f082d7100c2f441418806195a05fc3e907de18ca053c23f13c900de13c80368117055c4fa408985c224d202fc05709d901060af804080bb00cc02e405182be029a01fc03b007e026c042808304fa006c14a403f80760a4c148827d0036021a01dc257017e020a018c0450319000601d806b00d201bc000880f00da20ec01880ad130500c6018803b0002017c034806f02d6091c0bc8051007e0b3c15084a1081e133c0ef899703d6060a02fc06b00d201bc407806d107600b44d5405180760004034806f0062217c0b5824702f2014416783cb054205ec431405180de01a4035880f00da20ec028885b007e00b4015823503820ce40548126807f01a4037805110b600fc1e883af04d10146034806d00de20ec027825500be01bc034803f131e16e41d783a0807f01ac034806f101e01b441d8217123d001e149829105d208c4182400182d600c401d80890012001c000806900da00fc045814105760b1c161883d108620e40e1881f03121cfc13b8051083625444a9895b002621040cf882c838701a4036883d107e20541b483610a6e062c2cf4141807601b4034816b02f200c401f808b00de0a4c148827d005a006c1188233031a20dc41c881f02820b3c1e782a1108212841b9840f0307084c2ae414180d201b40a0883c811701ac034804f011602b416382c30382070c0168183052a047c19d8807102220341ee822a81170a4c148802d046e267c0e2403f807605ac018824702f201bc034806d007e20fc04582cf07960a84421817b8942133c4cb83ff0b65022e01d803100d201b441f883d02f6006c045829082f700ec034806d107a00c441f817b01170b1c16188390116023439f418983560f42045c089000209dc045805082f701a4036883d02d60a4401682310466063441b8839103e05061378569031614c2045c08900d2) (ReplayFast.packedGroup 6 0xa4e1b682de83130b94498411b823607c40fd818902f20a4c16a86290dca1c5c0c58243012a269c25d42d586da0b541718259038613d40c5862d07e617fa12cc24304b10b5630c86d703160f2a149c6410cc618c4328866704860db417183f309e9062630886fb0d9e19240c5836d02f21bb414486af047e085420580db12c905e608f844082ef0b94208411b805e0e9c0bc829302ee16fc08d818882ef0a4c0bb819f0c161aa412081c3031619020bbc179005e0a041d3859902ee046e16c82db05ce046c10d80ae82ef05e4149836d02ed0a4e0bc802f0502184437d86cf0dda0a2414982cf0d5e08fc14f84a309a6159c0c5864885271b3c37d82810dda0a241b4831306a60a4c12486af047e245448b827704ea1f040d6891885030d342bc425588460b520bbc02f09ee0bdc1b483410882044412a86190ca205dc35b425585c60cbc2638437012a0904365866d09b218e20c4c4f70e2e0b8c017836906820c4418a84d10d8e04440c441c3838602520bcc30f066205e438587350e2e0d14140868e82f30954173811102f2067c12186190e020b8432841798dae1b4c3208179068a0cbc26384371351095612a871a8663047c173430f8dd61bfc1738111023e1bb40bc8345082a19d2173c43f02190b86170818b09850a0617083f701f210541878111097e051425989d684ff0fc41f9867a831309040c4832e84cb026c1ad425984821aa2115c18b029108660f9823f029105e617182e50dd500be01781790e3a100c38f4179880e0b4c017c24b005e144c10c81f10282100c30f818b0db613c40a4c52d03f900be0bc836d0a2608640f883e50c3a16942d186550d06062c10084a3098e139439383f30a621b64115870d05ca0a2438183b306660eec1ff802f06620c14088823b0a6e0522115c513043219541f281790c3a07c41b6818b040213942d185a5023e267c1f5833f06aa0a1400383b306660eec017417982820964289821903e2100c0bc861f03160f2c36d4215831609fc2b340e78c7627a4321402f83f607e41f180e7005e099410a822a8433092c28a851306da0864201861f03161b6c34281f303fa11d426d89e90d7908661b682810a761454289861d0e1a062c27d82e70e4e1b6414481eb040207cc34141eb898e13941dc83b303620ffc0f5821889f71454289861d03160a0429d870d06da1c0c17285050d050a0612582590a260a0420184fa85bf0fbc299428186da096428a851309ee0fac14082df080605e429986848a2b145420185348a7713dc29d45358a26195a28ac6550a27101c20286930cce1cd4316812183e60db40c581fd08ea136c1bd81210dd114160f983f70a0913de08f8535021913ae289851509d613da29dc2e907d509661698259077d14de03c82a289b307cc1f984d88a6b047c016857905da0d54148833e84b305e40a0824b0316096416e4255833e1ba207bc24304aa03da299c1f3082213d41b8850103fa0dcc1fe453183e6141220ac3f7082914be4a480f68a5b27442b3451b8972025227dc4fb0e49070e0e185668987130c07b44fb8e1e1b6c0cf86f085ef00a417b44ed83e603840ff44eb85be080226ec1110289126624c84dc89d3056c080802903f60432270c3f3126d073e0c581cf1036080a268c9bb02190fae08f899f067e05941f544c98316277225ac4c907650d960c583c882ef09040708176833f0a241218095033e12dc08884e106ca08620bbc18b02ed10fe00c8029087d11860f982e3126511060a28147008603b219ac0e1066910fe076814488270384209441d858a0a4220cc50307f90fe611e8a0687d70b141ac43a780e60094086439d87d20fbc1f5868c86bf0fbc1f6862e85ef0474086429583f207ec017428187da0fbc33c425184620a4211cc1fd08e212fa11bc2310529029e1f483ef0d2100ee01d80a7046d00ee01d82e9067604440c8800d030617cc1d38239050a062c12884030d8e1b9411f80dd00f6110415142518dce01ec06e843f040508e639684030e5508de006824a807f062c20d400d801a00fc053c3cd06d100fe0a0800d052a08e411b8293058e00fc497803b050a0b4c16e83bf0316094414084050e66029c365428186da1a0c19981f30402139201fc00d05260aec01f8369028109461ce83f9064908ae08683df073904361168218807f003401d829305760da414a8231046e0c1406d8403080e118436d861f031613c420d400d80760a1417481910676044401f800d021a196c2e586410bf6199c1b6807b04a226541d9822b047e18e2115c40b038e1072086c00d007604340c885eb06da17140c585d70ba608fc1bd84df08f20f242e7410d801a00ec17b822b0c160db41428607047e17fc1df83210c2a037407c891b08ea11dc26d84a508320dd414f8281021908ae01d800d05d20cec11582f70222062c1b6828506be01ec205823f0a3219b21afc67103e60fcc16e83210da603e427684b4840311cc269820106be0dea253c23f0d890bde174833b0222188436f807b0a321a1a128c4eb09d2111425384d084570a1431686e90e5e062c03d836d0816048611f86ca801b00ec0c8800d024205ae20185cc82430034142830d08060db432185fd00f618ec11f825113d1003601d8121080606442f685d906da05ac2ea8321075a27a42f184db0019048601d82e90676)) (q (ReplayFast.packedGroup 6 0x6041b4895900f2052c034835d0ec21d7402b82ab04ea1d9404c874d02a202f40b685230a4a111c21281d302d20a6c3af82c5032227e205ec0b3007e058c093818106d20d74059815102da112421c876112b21d7413a876501ea05a414d875f058a27e41948337022e02f20b4c449084205a403f418180f2052c2e984030ba9049e03c814b03020bfc1b3812683030c8405180b3007e01e40a5816306ba06040a7816d088e132c0ed8367014a22bc14788ab056206f20edc0b302c60d7401f83210302053c0b68447099601e40a581db06ce0d740528763051e0ad40de875e83b702cc0b1835d007e0c840c0814f02da111c265807902960d9c052828f02120b840a7887510e20ad40dec32b0bca100c1a4418185c2018a0b1c18102c60c0c1908133026e0bfc1b381bd05c2042443241bd825e049e0ae812703520ce2093c173024d06060b183030642028c059803f026604dc3ae874f02b61d340a883670ec60c2c051875d06ce1d8c15a805700d20d743ac8181085e24fc244807b0696100c369418183a607540eb87570eaa085c0c081be83530aec128416382c606a4303807b0d5106a6059803f06d22564181832102c604cc09b80bd02b6063c3ae87610e9a09d43b281a90ea60be40e68758831f280413b818e82c7100c190816307de0fb433e41638476058a0ddc12502e7005c197416382c601ec30486230c560db416f41638dce1aac370836d075a142c1ba40bd90fa220413b874e8133058c081408d85aa08e43ac4081875e0f42031c86502121d3a01fc3210602007c060808d003e03040d381ad034202f4181814b06420da44ac8097013208ec18a811f043e264419b820d007e27ec1bf806301022004423884b109220d44178151055601bc0b981db09e502064d981ef08d210cc040830f105902060b981c70375018e3fe8825103e209c410881d02a201bc198403f93f60dfc1158063007e02040de840305f201ec36980f90ce10be61888614810321c4439886d10d621a40ea8080837b0be403d867301f21b5201fc03f080606f42e880f90bc500fe2e285cb007e17aa115c137020a17cc0de85c50b9617ac2e781f3045506f620185c70bda17542e683ad031622ea031c06906a20d4c19981bd0396018c44e435391460a6c450435186a2224c44f81cd09550d460348333039612aa199c8691122226444b889502a20cc60ba82a913fd0cbe015824c862b007c060836906060bfc190809b023e001c19f430f82e2064a180c1030202025c4bb42f7892a097c004c00905d7003c279423184621072170c16102050a660f98412809b01340c64039853200e2063c0c7029e045a16ac10b021221b213fc111042109ae0ec898684af0ebc12b426581ba25ba12bc3c507a1094e1ee83df01b108e608581050edd086e1cb83e684330b8c17d41fb85d20bac09641f98296051c06689ae83e30d342de41eb88f214241fe419181860d440574189904a240c0e488fa82ef06e4107412182ba04b208fc09704c9046e0f483c681e703cc316410d83aa124a079c73503721a9a023c04709fd002e08d800b080615d2073c1f503e619a2053c21b131100c6053803101ce0c8401740e7821a039c201811f0dce1a4431586c9047e07cc0c583ad01e607f208fc36d023e19cc33e82e10cdd047e1b683ef03e6047c30d826b0c2e05dc26a411f83e60fbc1b6818b099214c41d686b505ca1ae2073c02f06420d7c20186650c760db41d6850b01cd043601782e9023e0644140810d04a605144f3814702ca07c40fc81fb050a08144f880db05b602f403c80ff0312100c09081ff03d611d437386c909b60eb416a41218c1a0be4090860883d70db426481ff07520eb423a83d70d550626201864f0c6618ec32180f9024308fc1874031814e00c4017832103d60f940f8827f024218a438b868f0e6a1c2c0c583f30471048610c812104ae062417b427f805e0c84274811f0322280c12989e7028e0d041b38303040a02f418a818b03fa11bc23d827f0d1e1cd4270870a84ff048413f8300862b18543058607047e0c3c188c0f90bfd0c3e462877104ee230a180c36d0316132427583a908b610020f5c10d03d618a438b868f0e6a1c2c0c583f303e608e20f5c36d0432048412b82f7031606240f98671051208fc1bd84d303d50bde30a860b05ce17fa0c4c27f031607f40a4846f047e12f436981890ce1095e359866d05ce1aa2090c62d02421a4a10cc6d70c3219fc35b818b043108e611c8188806300bc053832109d2198c2fd864d0c6218e4320866701f208fc173865105d2047c501810d04a6279c0a3830303f2095c01888b91182071c45f42e787ee0b941448345082e0622170c3ed05bf0eb428b42d5847e2832149c36d13d109ae30689e90c11094e08f833e821b00bc174811f021a00b40c88253067d070e312818b0cbd067e117826a82f30db41d9411b801615ba053c179033e046c18080a70806199431586910e32062c0f982e305a905e619881fb02f106261a28188833f046c201819f03e207ec0bc82e103860b9c171829305bd067e08d840306620b840cf81c38c021a04319818b03860904337419f85ce067c17182930c850b9e30d8653031607cc0a482410d710b8632586770c2607cc26483ad0d610b7e171836d0c66190c1f789d485ab07f423b83710a35) (ReplayFast.packedGroup 6 0x1fd405c81910fd2053404b84f90fce12743f641a980d605743f140b981721f920b2c37f034a1cdc0b087f10156025c134801b00c905860b081a9061605920d4c05b0fea1f9405c82ab03221fa402a814d02121cdc0ae87e300d606a40d5842912c2098413a812883531f94084873703221fa409bc385025306b43fc405b8fda069439b87e5016e06443f481d703661fe402a814d012e06f43f3812902e2248c032805b003615a409b846908ca10cc212819303520dfc49287f0826f1f9405b8191026d06f604b84f88253069439b892303221fa43f381710366069439b87e5016e075c3fc80970fde09c43f88065003624941bf8128836706940d68736835706440a1c1430fd106a615a816582ca1fda0c8c7e50322068439b41a58fca0646084816182c21f820c7c235060903ee07d87e083130adc15c82b30fe203c607887f6830f0c2c1304181834205be07d873682db07643f640bb8fd607543f640038176074c0f281e10fd21fac00187e7016a24ac4bd416980da05d44ff4163867e0d6a0a9c49b0fd5050e0eb87ec813b0b0404e413580de09d43fc87ed026a1f9405c82ab00ae054c2128142826b075c09a41438fca09d43fc87ed017211940d2813792f21fa209ac1a50fd104ce05d82d6821f01b4087412f816e1f92059c00f0025000e05987f9000606ac39b40038176077413b8002825310240c9410d87060434093c06d022b01ac3f589910fc504360eb84f302de05d411687ea82031f8c07fc14f0fc903c605e87f2816709ac1c0827503b202ec155846908ca11b44b0848b095e256c13083c105ae088411483430fe610743fb40a182c2143a04ec36706b1024e15b89ed0ff501de1c38223056e098a039c9a1042101c61df840300cf101c30f403f807e072c0e38800807f1ff40e488b680670b9404e402781c2037c2e6402587de14c200ac0150066100c2a9401581fe00540118101025e03a403b80a1012601c4013807301ba019c190826700ca00fc01280b304f2283a059c0b305121582012c033004a0eb42b64025820204bc012406780ce00ca03bc07700e201cc23380f111ae04dc4074101806601c40398101028614aa080c07100460054039814701d103fe01980710046005403980ed028603fc29383ad0a3d03fe1938015004603b403880730286147407880ff00e615b4191856103e20a242b140ff806601cc1d68327064616b40f8857d0512165a078c07700e201cc233887e816714842b14067880e100c2d44025802a008c0748025031a1534293857d0a72037403d8066813b0a2425a832c806700cc2e140378396072444a40338b0614f403a85c1006e01dc0388015004a02742cd8289006606340c4409d8142009c03981f104cd018e150827b0545018603d82a4806f00dc2a8855903e60274011801501fa270c29480e901ba246c237847b00ee01c40398061007e21e443380b308ce0554084810d110901860308063020e042c458406380c621da059c3f50412082c1c283a4807f0d8c01f409f822a027c39e81c70e81027e0e481cb0f2900de049801500ca00da033c07100ea1fac3f381c70fd9016e3f383730fdd00de01b810100b60e142dd405b813e02841e3809f004a066403b87a500ea016c3d583810b69016e3cf83b10f5500de04f809d00ea01cc01b83df00b500de059803700ce03c40808015004a03fc1f2831f006606342c8830b0f3503fe03a809f013a01cc02d40b3813e027403b807500e60cfc1f2805a80cf0dfc080807700e2009c00a806701661ce43ba80370652148407f824f0ee103fe11482af04e20a74247825e806f0404050809d004e00541ab835b06420d9c12780370ae102ce18b809d004603fa033c07500ce27043b64067938204043bc806703aa1dba033c0770eea08a40398769056a0cac038873900ce02cc093828a8167055c15a8057093e10bc059876a824f01dc3ba80710e72009c00a829d049a1dc208bc40f0421017e02f89410115045639f8793039a1eb2080c0730f0201c43a289c30a5204cc3c540f587aa07f2072c5dd01c2172a063c0bb03d902f618989288033006449640a38086021a022c04509fd02360fb820e80ff0e1417b4003856e000a03ec23f06e901a603481350262205a034c80b026e234a01fc03f0fe1017643d8133110d00fe444813310f900ce2d8853d03161542010c303017a02cc01f8163020a03d4190802106ce256404c80b306ba1ddc3b982ab0066053c3b480690eea0a6c12a805c80d30b141034033806602cc0b684490872108403f829b0eea0b144fc8329066e27dc3b4402185fe02f4059803f02c601e40a5803306ba041407a836900d21de40a9816d089210e4210807d00421da40d4808d0eda057410b8128811b072404640218ef2044406389b5004101a6190836901460bfc05e80b3007e058c019835d01ea01a40ad89b501ca053c0b68449088e10e421080c7022a01fc03e8117024e015c0808424824f1f3c19587ca822f0a1c3eb82b50f95040610681d3036604043da832b0f6504060df802902010396059803f0642056c05e80f50066058c034835d05ea1e1c3c0878302a6015c114816d08961124218842100fa045c20680e502de061c026877c822f031408040f5821602f61908163024e060405e836912b202640c740bd816600fc0b18321024e)))) (q (q (ReplayFast.packedGroup 6 0x257c15482ad01e1003e3f2800306c225d43fb40098006016c07e400380721fc400787e300060ad415782ab0fee1fcc3fa83670081000e00180350fee01ac009809b0fd200e43f880570fc2017c3f281510212002409b87368007004c04d87e900721fc401181e90ff60e1c0f087ed0fd6000c05a87f508ae125c4db80770fe60a3c3f740238122003c3f180350fee0cdc3f983290026026c3f480390fe20e1c4dc83b1003b07843f54013817a015c3f0806500ae1f8407c80390fe20c1c04d87e9006a1fdc00e802300b6014c03687fb00260274493806f026e030a037c05f013611543f4406d80a6026c3f480390fe2017c1c38455006a1fdc00787e3003a008c02d806f0fe60b1419b811f015d014e01a87f7001e1f8c02d80ad00a601bc3f9833706b5014e04d87e900ae1f84029805f085210cc03687fb03c6054a036c0390fe2017c1c3819480d70074011805b016202e405782bf0fe900d605e800f0fc600a401a87e903ca06644c887eb00da0dfc02b87e102b200e43f8805300be10bc24b8187034606843fc82790e6d00d601a87ec8027003c3f1802b005201b403787eb00261fca01ac0570fc2056401c87f10616022c39b87e5006a04a2009c2c7037e048c14b4009892a0024131400f80721fc402b87e100a6017c035815501361fa43f680b3025e0dfc00787f706160ad4217849701ad003e059800f0ff6026c02b811104a600e43f88013055e0aac3f987f501260e8a009c0230fda004c00e805b025e023c05780570fc20554035811100a6017c062802b002e109c21c821f041a0a5408c80d906520282047c00f0ff6015c3f0815500d600e43f8805300be0a9c16382cd058210bc3f987f70fea125c04740b3801e1fec02b87e102aa01ac01c87f100a6017c3f6812f017610bc24b80b3058e0b3416087f30fee1fd4047c2290616023c12e40b380b6003c3fd80130046007405940bb8026003c3fd801d0046016c15380b393f602ba009c091001f02f401c87f1056e026c3f4838700ae1f840aa806b00a6017c216842f128e125c0598013001e03e413140b380721fc415b80570fc2055402f806b01361fa41c3845481430bbc08f409b80ae06043f0406582a21f9201cc0570fc205bc02b87e10fca054401c809b00a6017c02d806501761fd405c80a10fd20e640ce87fb0fce1fb40a68115018d028602d809b0072015c3f087e502a2019405d87f501720dfc0d381ad0fda1f9c3fc849d021a01ac3fd87e3072a0e3c06a406586fe065c0f087ed0fd21fac09781688073022c39b87e501360dfc02b87e1002e01940d081a7018206243f687e90fce1fd401c87fa813700ac13480570fc2005c04d806502dd022e07d805780ae022c048c1e90ff5022e3f68057011607943f4408b825e02443fb82b90116015406787e300d6017c2148961085a251c02d80a10fe20e1c009800f04c60c1c08140a180ae02b402d89808123016c287408b819e040202bc0570fe602cc015829080af03fc3fd82b30046007402d80b3015e02c402b87e900aa033c3f1806b01a2017c06280a10fe2024418d821f0fee08340ab894f0115024607f87fb05660a14011801d00b602cc05780b100ae1fa406787e301a6017c062809102c61fda07fc0b301a60344015811b131a1fc405082910fe50286011801d00b602cc05780b100ae1fa406787e300be0314157809101421fda048c05500d60242059c0570fd202f405987eb054e015406787e300d6017c07f87f105920b0c16587f70fe61fec0ab832b076210bc24f813481ff03fc3fa80570fd202f405987eb054e015406787e300d6017c062805b021e1fec16682c70fee1fcc048c157012210ec045820d043d043e0ba82a7019e1f8c02f801700260e1c22b810f092e055c0a187f704520b143f940ff817a02cc3f582a70136015c3f480cf0fc6017c01182bd11160afc3f887fb0fee0e1c0ab810e817b1f9405b87ec8167033c3f180ff054e015c3f48055019e1f8c035805f002e024421684290876251c4b080bd0ff6053c16182bb0fe21fd41c380b30287026c2738142829f033c3f1806b00be0a9c02b87e900aa024421d80bd0ff610a44b0809b018a005c01487f3037e083404587f705920afc3f887f5070e25fc0a1c0650e6d04d6153802b002e0a34112824d0fdd02f60628029059a0b1c3fb87f3017a022a06bc2eb04c5015e06980d10052066402b87f107260e6c1f3405781a603440148199019e1f8c02f8056817b08340df4057817a1fec15b805700d61f943f6814f12ad02ee00e80230182261202fc05f02da1fea02fc14303a600a402f8198811f09dc09a873680bf017c16587f1058e1fcc11482cd0fee0b043fa8143011e03140158017003a008c1bf838d0ff209d412f8491087202ec1068295011602f406b87e28177074c02d821e80bf074c014805f037e02ea02fc02303a600740a1802b002e0a5402f83c7017b0e4410d405f805608340a181d3018a016c06982f301ae0bbc3f082970fc61fcc1e3837f07321fc402f835b0fed00e60eb80b702a205c40c9844f08a6251c24684cd00721fdc15689f306c201bc3f98929125e0c1c194834680730b2c189826d017a2564133838b0fe61fbc11080390ff10536036842a80b7016c3fa814d05521fcc15687f702c202f43f8414d82ca069439b81a900b6) (q (ReplayFast.packedGroup 6 0x9e05d8732804b02a405583c6801f11c4241800e80130004004400f92de012c10840098012009401784030072019c007824a804b00244e18403006224f405689e702ba01e403f81e903ca009c1d7825706ce0092013c39d004d003e264840701cd00260008055001e00240c28035080619ca02ac0b9001f0004201805500be003a026c0190099017e0048185006a1a4444184df08f20374101400f880618ec0048185047e003c26d8507017e0ff202ac00102d6100c00481850ba200d60f983ef03d607f2019c3450065007612182fa8013002403580010012100c00e8403001200d4203861f03161af411f8a0d09be11e41e480c48073101c32b403580120502013c0d108310026000800901a60ebc01a83bb004e0c84042805507fa140c23884030072033a004c0d3075e0f4416d82d9000a01d4004802706420154048821d0115009e2018026806b000406983af0806009c1748321010a00d406a805500be0ff419f8503042e135c2388009019e183430482930c55009e0758027012e092444d88a900fa062c061864281ab00ec01a405f858a017a068c4d701a100e601c86010b8e273c2fe403989c600e400486430ca6060c0d883b681a703541ce83fd0a06135c20180d181a200e4069407580ea002c4a140d38c4e034c30440d5873a0ff428184710806033a069c05b0c19034606886608117021416d82d9079e022c00580090a810346321805b0c75033e2f6865d139e1a2205cc4030c85028e2018026806b0ba404e8035018102164ef8005014602144d180ce80fb1804306807d0c25025e34486f70bda02e41f783fd0a0612cc04b89d90e0d030e121823f0d6101e64f3800b0242030c03c40cf86d20c8408f40c1813a268a048c3fd0a0611c420185c70c0a09942fe407980f20242050c2e307b1027600a80a0812f037c21e84b3027a09cc08881f10e25021e0438085002e025a037c6df0e220a243954035813a05cc01a4069818201ba02ec06900ba000a04bc0970249033601b889280fb0fbc03e40cb8d8e1aa414486b6813f00ac083809e813b08dc118809d000d02ce37d80b30d35030606086f5047a090436f40c1847e090436740bd85ba100c00e40bb880a1c8205ac693080a1a0a04dc09b0d81029e0538232816706e430840ad815a258a058c06b05a5028605d8291015603bc060409d815602f203cc14b019a051a031c2e30a8d00961d0820506720f74058401187a60dea000c06301420004018809a8003018c04e840300021b0c2ea86090ae602d436486ab03e60d940c5836d00f6052423a8477004a146406e8245044e117c22180cb039e04fc0e881b5036e059c0f7846b0021018e03180b308060eb406780b50d121cb40f986e106421c1c4e6807908fa1a8423884c503fe036c0a28a0302222344389406388060eb405980cf016a17b4344872d0dc202e44e7851908ea044425280d10e260a2403140d185d2029419f834f00bd033e1d6806a818b100c20386848167100c05980b501c2031434486c303e607fc23b84b9140e031e11e86e0818b03841d686c90c12062c07b86aa8187005c04140c1814a0b1405d40bd934606ec05240bb85d200d4066833e817317b4311807b0dc102d631d83ad0cb902ce35883ad0ded0126174804881630f841cf4049809205f2057c0a10cda1a5436086390d8e181c1b281b903890286201809d01421a5c05789730baa02c434b40218272008409e40b183ee0c8435a89cd08fa11c44e7863a815f25cc36185d50d620c8c05784ef090a037c21b82fd04861aaa057c111022607c435c40a18142029e20189728143028404e84030d2e18ec03c83210d6901e60fb80f9139a26fc23e80db00f1028604e84030d2e1ac40fb863b0532016407086b50d7207fc0f8846f0222045a04ec4030cdd026e20186c280bf017c20e4093802a084a048c12d028d023e0ef84848017002c053408b8016116203fc00b015d01f61c4841880f3120c13f814480b3038402c4077859e0d041b44043810e277c021830480df1abc12c86c080db01ec0e8406b88060f6a02ac3ed00a9019618180ea807700ec4ce4037806e000a02fc015000d016e1d5836b00f9009e01385df01ba192a02cc9c51271015e07280df01ba192201ac035067d01561f783e90cf9014e117818e8097036c26e402b805600fc3ff404180960c0c18e80ec8073062c26b847101ea0dda01ac1250256057c19c402b80f200fc45a81cd1179008e0a380430289007620386da802b00ac00d80e880130024427882b038e2102009c1b90119003e1d6837c8013002448681cb120900260e681c91201000e00487e102de1fb400187f5018213e40d687f900461fec00a805900061fd4060805b00260af405787e7001e06b43fc812f02e214440e3801c804706b43fc801500b2000c3fa80c100b6004c15e81e9015d004e00187f50fe204bc0d687f912461fbc138822300261fec4aa817f12b5004e0d687f900260304097801500b2016c16080af03a6079c0f187e90fd6102405a4013818206b43fc801500b2016c1c283810fd21fec0f384808007000c007c1a10fd1000e0d687f90006016c00987e1001e008c18c87f08047075c1558275070a04cc256896108662572009c1d7025e06b43fc87e502a2004c3f882ab04ea01fa009c7e502a2075c02a812f024e) (ReplayFast.packedGroup 6 0x2604a807b012d001e003800900a5005604780128013036c0a2800902be001c00a80010062031405f8322802b036c0a2814b002e047402d400986d2036c0a58967008a0b6416d8145138605741e7807f03ca06ba003c0db0002001c0a58145006200241b48047060a05740fd400981b6001c0008031028a052c028809b0609001e0428001064200ac16782d9005e002400c8015003a00940038027003e02e445284990075001e06d8321000e0e840d0819b05c2013c01a4025875e0092015c025000e020200cc41f01ba118a003c3c3078a036c000800713860514018801906d2057c49e807e80330b6c020400781b60f0c1e2800701ba00da003c3bb04fa01dc19080ad0002008c1b6841f010a001c019806701820c140ad804d0032070401580f9014500de21a83790002008c0c58463003a05240f98036804b008c01280dd006e07cc000801f099200ba012c03f01b60c840048023004e0ef41b78321014603e420f806b010a00cc0338305033e02e442e8025100900fe03b80dd007d010622689e6803f009c04880008023107c00e8000800b00441b482cf04fa10d416c82db0002107c0358005003a01842548445027e04ec06d8111003e092402e401f822202d4021811300160292008c369000201ac20f807704fa10d405a82cf05b2001416d801d00c2128c25084d3086e103c267801f02f6092442b800b07fe029405183b509de023409888450a1a004200fc001083e007421a8321015a00540648041003e000c098810b020a1cec0ad87388193215c42882e10616200a063c06700b100ee141803a818b0ca409640578676015a061c33d00ad030619f8056817f0d3402b40bb85da015a02ac3f100a9020e0fa81f3010502e612d803a80f300c4000400f815a02bc01c818b00f10006000800e80df0004037400980020022035c00100d500be000802e805b000401640278002009a034c00100d102ce00080b2816f000407940b580021542058c0010cf502be000869c815b000432640ab80021b3a054c0010ce1029e00086d2814b000431a40a3800218c204fc0010c21027600086e8812f000434c40958002180a041c0010cd501de000866680db00042ff403f800217d201cc0010c2900de00085ce8047000401f86a50c52060c007818b0046092c0368057007225b423a845f0be21b9404283090182027406e804d006d00e6000803f0d4a18a40c1800f0316008c4b68477097211d426d86fb00720044372406d8002060c314800f031600fc35280230be2044c22840238002060c314800f031600fc35284510222051c011805b927a020a01fc001007e01dc2f8403f80021a3c314805b06fe000439a83f30306003c372818b06ca037403d847508ee073c22f844300da04fc05b84fd007e26c4234405b80021a3c0c18629004e003c372836508ea136c02d4091875600ea02dc05b007501de018800e80cf0ba402b40598672015a021c0a500ad003e021869f0e5e02c403386870cb607d4007847d00b21bd427083210e090166033809500ae196c02180590d3d019e033865b00861a7c2f580dd12de11bc23d80b103ea1cbc190870509c21a1a021c0430162196c04b85eb01ba02441908076812f02c403780918e0a010c39786df00ae1cac1738686808702c403382e9012a010c31085eb0dbe01ec04a80970cb6024400140678dea01a432d806706690246048809585a6196c34381f30dbe00ec04a84ed03fe1bd406d8a031346052c04dc93d1379025634381f308de11dc23d84b907f2025437a409781d6036c32d868703e6246c237847b012b0c844e6870480df0a04190806e812303742f5407d8316080a024c11300e5002632680dd0bc1000601d800900fa000420186890dee07cc063833480030124004807d08061a240f983ef00020ff4280847b06422734383407d80120c3200ec23f0075004612180110039015e02b807d0e2218640c5867f03e61c5c0a4803b047e1b5a03ec65100af100c03e40538146015a01ec967007a052a01dc09b0012026c303866d0d960fcc01d86b70c7207cc0c586c706da1aa4065805500a602443578321014d02461b682e30a5d00ee31c803b013600c4057403b8ba6181c04d818b0cda1aa403d83c908de11ec05381f30a3204440f8803a8117031405a407d8e36002438940778dea1c4432d84610d0d01be03480310dea1b7c0378711012a12dc25884a509820a7c03b88e680f325b44f589ca80d719042e5807b0bf5012e1e6821305e20cea024c009016100be01785fa802b0054133403f83e60b42016c02d0bfd00ee4e68052805b012c343401b805a006c0c64025804a040a013c02700d617bc32f872903861cc401d86f9019209ba01dc7290e620db40e1862500d617bc371807b00761c5414484a7081500ee312806b0bde1b8c394873106da070c345865f03e60c8417480790e12010c100845d07f60c2401d8049013203e401f40798c4a17bc371807b0cbe0ba4021809d01ba000a035c06b0cbd01d60fb8013090a11fc4e6406b8c4a1a2c394806b08e60d92035c4850e521894398806b00621a8a035c1f502ed019e0f98686806b027c01a80cc80bf07144b7405585ca0d144c540538d6a100c359404b831618c2014c029002e063201cc5f101c61bea01ac003006e073444f4015802a014a017c0dd0b89))) (q (q (ReplayFast.packedGroup 4 0x140038003001e1394239801680070014005801f0022001c00980090036021c0ae80ef0005006e061804b06d1004e011896f03ea01cc02f846f022206e4207804300ae027c05d84130025003e002800b003e001c0078049012d003e0028023000e0a24000836d02f2265400b8083016e11bc02a83ff0982003a002c00b00220012005c01106d2270c16d82d9007a279c005844d02ba0f3c0f281af008a00a400d81f9018a0a44063401f800e0de421a8463004600040c5801d0835006600880070086019c088805900420c1404983688023001c00080110046007c0c5841b003200740544019800e0004008801f00fa11bc23d8023003207cc4e6401f8022008c00c800700da07cc48d846f08f6273200cc0110002001c00c80bf003d00660008011000e006400fc0b1014e00e40f9801d042900660088007003e01b448d846f000e004400f84ab068213040318018803f00040c5841b064201a2009c0b10072004c057400f80020db400789c900c60c8405940118002001c20f827d0146008c00f80ad017e0a24008806f014a272c24380128023107c008806b0546128c21b8219064205ea00fc0a3004609f4000801f00ea00c4052401f860e026405180f900220d04003843500d602240bd80850006019440140198642027a00bc08303fd) (ReplayFast.packedGroup 2 0x292002c0050001001e0a0818b00e1001600e80bc80070014011800b003e00440038003001e0024005801f08ee110c00c80230022003402c80bb0645003e003800908de11e423d800f013a02a40f983f3139a029c000832106da0284055400f88ea12941448001003a0a7c16783688013273c01682028007)) (q (ReplayFast.packedGroup 1 0xc192400580060c9a000c3210002001400480230282091c00380dd083500260028071000201e4011808b0012062c0a040098ace137c23c8365002a) (ReplayFast.packedGroup 0 0x50002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15224 : (runProg 6 (evenMask 217) (s15224,get4 s15224 0) p15224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h96 h100 h108 h118 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s15224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6906 u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z3237 u31 31) u61 61),(R (R (R Z5221 u86 86) u91 91) u127 127)⟩,⟨⟨Z270,Z7063,Z270,Z270⟩,Z1837,Z3589,(R (R Z5487 u91 91) u127 127)⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z7510,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,(R u108 Z2166 108),Z3858,(R Z5794 u124 124)⟩,⟨(R u65 Z849 65),Z2619,(R (R Z4546 u102 102) u124 124),Z6772⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6948 u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1659,Z3373,(R (R (R Z5301 u86 86) u114 114) u124 124)⟩,⟨⟨(R u71 Z326 71),Z7112,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1948 u46 46) u54 54),Z3671,(R (R Z5576 u114 114) u127 127)⟩,⟨Z641,(R u108 Z2269 108),Z4084,(R Z5845 u124 124)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2662,Z4654,Z6810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6980,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1726,Z3455,(R (R (R Z5371 u90 90) u102 102) u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z7240 u88 88),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z2013 71),Z3719,(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨Z683,Z2401,(R (R Z4252 u86 86) u127 127),(R Z6720 u88 88)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z2850 u56 56),(R (R Z4716 u117 117) u124 124),Z6857⟩⟩,⟨⟨⟨Z141,Z7025,Z141,Z141⟩,Z1790,Z3533,(R (R Z5411 u90 90) u127 127)⟩,⟨⟨(R u12 Z456 12),Z7337,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u57 Z2086 57),Z3801,(R (R (R Z5742 u102 102) u114 114) u127 127)⟩,⟨(R u95 (R u71 Z748 71) 95),Z2463,(R (R Z4472 u100 100) u102 102),Z6743⟩,⟨(R u95 (R u71 Z1169 71) 95),(R u121 Z2961 121),(R Z5027 u124 124),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6920,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1363 u28 28) u31 31),Z3318,(R (R (R Z5257 u86 86) u100 100) u127 127)⟩,⟨⟨(R u7 Z302 7),(R Z7075 u80 80),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1879,Z3613,(R (R (R Z5498 u91 91) u114 114) u127 127)⟩,⟨⟨(R u12 Z551 12),Z7543,(R u12 Z551 12),(R u12 Z551 12)⟩,Z2204,Z3864,(R Z5809 u124 124)⟩,⟨Z881,Z2640,(R Z4566 u114 114),(R Z6785 u80 80)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6956,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z1672 1),Z3385,(R (R (R Z5308 u86 86) u117 117) u124 124)⟩,⟨⟨(R u71 Z330 71),Z7150,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1981 7),Z3679,(R (R (R Z5661 u100 100) u102 102) u124 124)⟩,⟨Z649,Z2295,(R Z4116 u124 124),(R (R Z5855 u114 114) u124 124)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2666,(R Z4672 u127 127),Z6816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6986 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),Z3470,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u1 Z398 1),Z7270,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z2021 71),Z3738,(R (R (R Z5704 u100 100) u117 117) u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),Z2425,(R Z4286 u90 90),Z6726⟩,⟨Z1079,(R u120 (R u118 Z2905 118) 120),(R Z4942 u90 90),Z6862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7039,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1814 u100 100),Z3547,(R Z5424 u91 91)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7399 u80 80),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u121 Z2115 121),Z3808,(R (R (R Z5752 u102 102) u124 124) u127 127)⟩,⟨(R u12 Z771 12),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z4491 u100 100) u114 114),Z6748⟩,⟨(R u95 (R u71 Z1175 71) 95),(R u57 Z3019 57),(R Z5041 u127 127),Z6888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6931,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z3325,(R (R Z5275 u86 86) u124 124)⟩,⟨⟨(R u7 Z317 7),Z7082,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1920 u102 102) u117 117),Z3644,(R (R (R Z5505 u91 91) u117 117) u127 127)⟩,⟨⟨Z599,Z7673,Z599,Z599⟩,(R u108 Z2216 108),Z3881,(R (R Z5826 u114 114) u124 124)⟩,⟨(R Z938 u20 20),Z2652,(R Z4616 u124 124),(R Z6791 u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6963,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1692 65),Z3415,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨Z334,(R Z7173 u80 80),Z334,Z334⟩,(R u7 Z1992 7),Z3707,(R (R Z5671 u100 100) u127 127)⟩,⟨Z653,(R (R Z2319 u46 46) u61 61),(R (R Z4207 u86 86) u100 100),(R (R Z5864 u117 117) u124 124)⟩,⟨Z1023,Z2735,(R (R Z4688 u114 114) u124 124),Z6822⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7009,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1763 u102 102) u114 114),Z3501,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z7295 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z2035,Z3760,(R (R Z5716 u102 102) u127 127)⟩,⟨(R u7 Z710 7),Z2431,(R (R Z4308 u90 90) u124 124),(R Z6733 u80 80)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R u120 (R Z2929 u88 88) 120) u128 128),(R (R Z4965 u91 91) u127 127),Z6867⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7047,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1821,Z3564,(R (R (R Z5462 u91 91) u102 102) u124 124)⟩,⟨⟨Z493,(R Z7465 u80 80),Z493,Z493⟩,(R u121 Z2126 121),Z3823,(R Z5773 u127 127)⟩,⟨(R u1 Z814 1),Z2563,(R (R Z4508 u100 100) u124 124),Z6756⟩,⟨Z1235,(R u57 Z3030 57),(R (R Z5052 u117 117) u124 124),Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6939 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1498 u94 94) u125 125),Z3337,(R (R Z5290 u86 86) u124 124)⟩,⟨⟨(R u71 Z321 71),Z7090,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1925,Z3658,(R (R Z5540 u102 102) u124 124)⟩,⟨⟨Z625,Z7806,Z625,Z625⟩,(R u108 Z2224 108),Z3947,(R (R Z5834 u117 117) u127 127)⟩,⟨(R Z969 u91 91),Z2658,(R Z4642 u124 124),Z6801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6975,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z1704 65),Z3443,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨(R u7 Z343 7),Z7207,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1997 7),Z3713,(R (R Z5686 u100 100) u127 127)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z2342 u110 110) u125 125),(R (R Z4232 u86 86) u114 114),Z6714⟩,⟨Z1032,(R (R Z2744 u54 54) u61 61),(R Z4703 u124 124),(R Z6832 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7015,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1771,Z3519,(R (R (R Z5404 u90 90) u114 114) u117 117)⟩,⟨⟨Z436,Z7326,Z436,Z436⟩,(R u120 Z2064 120),Z3778,(R (R Z5736 u102 102) u124 124)⟩,⟨(R u7 Z723 7),(R Z2452 u127 127),(R (R Z4364 u91 91) u124 124),(R Z6737 u88 88)⟩,⟨(R u7 Z1139 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5011 u102 102) u127 127),Z6875⟩⟩,⟨⟨⟨Z247,Z7056,Z247,Z247⟩,Z1828,Z3570,(R Z5474 u91 91)⟩,⟨⟨(R u12 Z503 12),(R Z7472 u80 80),(R u12 Z503 12),(R u12 Z503 12)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3837,(R Z5781 u124 124)⟩,⟨(R u1 Z827 1),(R Z2584 u58 58),(R (R Z4530 u102 102) u114 114),Z6761⟩,⟨(R u121 Z1279 121),(R u121 Z3058 121),(R (R (R Z5204 u86 86) u90 90) u117 117),Z6899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6909,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u64 (R u62 Z3265 62) 64),(R (R Z5233 u86 86) u124 124)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z7070 u80 80),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R Z1839 u44 44),Z3591,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z7516 u88 88),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u108 Z2177 108),Z3859,(R Z5800 u124 124)⟩,⟨(R u65 Z856 65),Z2620,(R (R Z4548 u102 102) u124 124),Z6773⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6952,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u1 Z1663 1),Z3380,(R (R (R Z5302 u86 86) u114 114) u127 127)⟩,⟨⟨(R u71 Z327 71),Z7113,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1949 u46 46) u54 54),Z3674,(R Z5579 u124 124)⟩,⟨Z644,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z4086,(R (R Z5848 u117 117) u124 124)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2663,(R Z4666 u124 124),Z6811⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6981,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1729,Z3456,(R (R (R Z5372 u90 90) u102 102) u127 127)⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z7265,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u71 Z2016 71),Z3733,(R (R (R Z5697 u100 100) u114 114) u127 127)⟩,⟨(R (R Z700 u80 80) u110 110),Z2407,(R (R Z4267 u90 90) u100 100),Z6723⟩,⟨(R (R Z1073 u86 86) u117 117),(R u120 Z2857 120),(R (R Z4732 u124 124) u127 127),Z6858⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7026,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1791,Z3534,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨Z459,Z7338,Z459,Z459⟩,(R u57 Z2089 57),Z3803,(R (R Z5745 u102 102) u124 124)⟩,⟨(R u71 Z749 71),(R u64 Z2474 64),(R Z4484 u100 100),Z6745⟩,⟨(R u71 Z1171 71),(R u121 Z2962 121),(R Z5028 u127 127),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6924,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1364 u28 28) u31 31),Z3319,(R (R (R Z5266 u86 86) u102 102) u124 124)⟩,⟨⟨(R u7 Z309 7),(R Z7076 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1893,Z3620,(R (R Z5501 u91 91) u124 124)⟩,⟨⟨(R u12 Z557 12),(R Z7637 u88 88),(R u12 Z557 12),(R u12 Z557 12)⟩,Z2207,Z3866,(R (R Z5812 u117 117) u124 124)⟩,⟨Z882,Z2645,(R Z4567 u114 114),(R Z6786 u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6957,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z1674 1),Z3386,(R (R (R Z5309 u86 86) u117 117) u127 127)⟩,⟨⟨(R u71 Z331 71),Z7152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1984 7),Z3689,(R (R (R Z5662 u100 100) u102 102) u127 127)⟩,⟨Z650,Z2310,(R Z4120 u127 127),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨(R u84 Z1012 84),Z2669,(R (R Z4679 u114 114) u117 117),Z6817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6987 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1760 u100 100) u102 102),Z3471,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨(R u1 Z405 1),Z7273,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z2022 71),Z3750,(R (R (R Z5707 u100 100) u124 124) u127 127)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z2426,(R (R Z4291 u90 90) u114 114),Z6729⟩,⟨Z1082,(R u120 (R u118 Z2907 118) 120),(R (R Z4950 u90 90) u124 124),Z6863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7041,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1815 u100 100),Z3550,(R (R Z5429 u91 91) u124 124)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7428 u80 80),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u121 Z2119 121),Z3809,(R Z5759 u124 124)⟩,⟨(R u12 Z776 12),(R u57 Z2509 57),(R (R Z4499 u100 100) u117 117),(R Z6749 u80 80)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u57 Z3020 57),(R (R Z5045 u114 114) u124 124),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6932 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1472 u30 30) u61 61),Z3326,(R (R Z5276 u86 86) u127 127)⟩,⟨⟨(R u71 Z318 71),Z7083,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1921 u102 102) u117 117),Z3645,(R (R (R Z5508 u91 91) u124 124) u127 127)⟩,⟨⟨Z609,Z7675,Z609,Z609⟩,(R u108 Z2220 108),Z3882,(R (R Z5827 u114 114) u127 127)⟩,⟨(R Z940 u20 20),Z2655,(R Z4618 u127 127),Z6794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6965,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z1698 65),Z3425,(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z7195 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1993 7),Z3708,(R (R Z5678 u100 100) u124 124)⟩,⟨Z654,(R (R Z2320 u46 46) u61 61),(R (R Z4211 u86 86) u102 102),(R (R Z5868 u124 124) u127 127)⟩,⟨Z1025,(R (R Z2740 u54 54) u61 61),(R (R Z4691 u114 114) u127 127),Z6823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),Z3503,(R (R Z5396 u90 90) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z7299 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2041,Z3763,(R (R Z5723 u102 102) u124 124)⟩,⟨(R u7 Z714 7),Z2432,(R (R Z4312 u90 90) u127 127),Z6734⟩,⟨Z1129,(R u57 Z2945 57),(R (R Z5000 u100 100) u124 124),Z6868⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7048,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1822,Z3566,(R (R (R Z5463 u91 91) u102 102) u127 127)⟩,⟨⟨(R u12 Z496 12),(R Z7466 u80 80),(R u12 Z496 12),(R u12 Z496 12)⟩,(R u121 Z2128 121),Z3830,(R (R Z5775 u114 114) u117 117)⟩,⟨(R u1 Z817 1),Z2576,(R (R Z4509 u100 100) u127 127),Z6757⟩,⟨(R u57 Z1239 57),(R u57 Z3031 57),(R (R Z5053 u117 117) u127 127),Z6895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6940 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 (R u95 Z1581 95) 96),Z3351,(R (R Z5291 u86 86) u127 127)⟩,⟨⟨(R u71 Z322 71),Z7093,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1928,Z3663,(R Z5549 u124 124)⟩,⟨Z628,Z2226,Z3955,(R (R Z5837 u124 124) u127 127)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2659,(R Z4644 u124 124),Z6803⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1712,Z3446,(R (R (R Z5362 u90 90) u100 100) u127 127)⟩,⟨⟨(R u7 Z344 7),Z7213,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z2007 71),Z3715,(R (R Z5691 u100 100) u124 124)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z2344 u110 110) u125 125),(R (R Z4239 u86 86) u117 117),Z6715⟩,⟨Z1044,Z2825,(R Z4704 u124 124),(R Z6834 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1773,Z3527,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨⟨Z440,(R Z7332 u88 88),Z440,Z440⟩,(R u120 Z2076 120),Z3780,(R (R Z5737 u102 102) u127 127)⟩,⟨(R u71 Z742 71),(R Z2453 u127 127),(R (R Z4366 u91 91) u127 127),Z6740⟩,⟨(R u7 Z1141 7),(R u121 Z2955 121),(R Z5017 u117 117),Z6876⟩⟩,⟨⟨⟨Z267,Z7060,Z267,Z267⟩,Z1830,Z3572,(R (R Z5479 u91 91) u124 124)⟩,⟨⟨Z519,Z7506,Z519,Z519⟩,(R (R Z2161 u46 46) u58 58),Z3840,(R (R Z5784 u117 117) u124 124)⟩,⟨(R u65 Z843 65),(R (R Z2585 u54 54) u58 58),(R (R Z4531 u102 102) u114 114),Z6762⟩,⟨(R u121 Z1280 121),(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z5206 u86 86) u90 90) u124 124),Z6900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6910,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1355,(R u64 (R u62 Z3267 62) 64),(R (R Z5234 u86 86) u127 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z7071 u80 80) u88 88),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1871,Z3593,(R (R Z5493 u91 91) u127 127)⟩,⟨⟨(R u12 Z547 12),(R Z7520 u88 88),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z2187 u110 110) u122 122),Z3861,(R (R Z5805 u114 114) u124 124)⟩,⟨Z864,Z2623,(R (R Z4550 u102 102) u127 127),Z6774⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u1 Z1666 1),Z3382,(R (R Z5305 u86 86) u124 124)⟩,⟨⟨(R u71 Z328 71),Z7145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1950 u46 46) u54 54),Z3675,(R (R Z5582 u117 117) u124 124)⟩,⟨Z646,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z4088,(R (R Z5849 u117 117) u127 127)⟩,⟨(R u84 Z1006 84),Z2664,(R Z4668 u124 124),Z6812⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6984 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1731,Z3458,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨Z387,Z7267,Z387,Z387⟩,(R u71 Z2018 71),Z3735,(R (R Z5700 u100 100) u124 124)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z2413,(R (R Z4271 u90 90) u102 102),Z6724⟩,⟨(R (R Z1074 u86 86) u117 117),(R u120 Z2858 120),(R (R Z4935 u86 86) u124 124),Z6860⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7037,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1805,Z3545,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩,⟨⟨Z465,Z7377,Z465,Z465⟩,(R u57 Z2095 57),Z3805,(R (R (R Z5748 u102 102) u117 117) u124 124)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z2476 u44 44) u46 46),(R Z4487 u100 100),Z6746⟩,⟨(R u95 (R u71 Z1172 71) 95),(R u121 Z2963 121),(R Z5034 u124 124),(R Z6886 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6925,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1447,Z3321,(R (R (R Z5267 u86 86) u102 102) u127 127)⟩,⟨⟨(R u7 Z310 7),(R Z7077 u80 80),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1897,Z3633,(R (R Z5502 u91 91) u127 127)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z7641 u88 88),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,Z2209,Z3868,(R Z5821 u124 124)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2646,Z4602,(R Z6788 u80 80)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6959,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z1675 1),Z3388,(R (R (R Z5312 u86 86) u124 124) u127 127)⟩,⟨⟨(R u71 Z332 71),Z7153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1986 7),Z3691,(R (R Z5668 u100 100) u117 117)⟩,⟨Z651,(R (R Z2316 u46 46) u61 61),(R (R Z4191 u86 86) u90 90),(R (R (R Z5859 u114 114) u117 117) u127 127)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2680,(R (R Z4680 u114 114) u117 117),(R Z6818 u88 88)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6989 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),Z3498,(R (R Z5388 u90 90) u124 124)⟩,⟨⟨(R u65 Z418 65),Z7275,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z2023 71),Z3754,(R (R Z5713 u102 102) u117 117)⟩,⟨Z705,Z2428,(R (R Z4292 u90 90) u114 114),Z6731⟩,⟨Z1088,(R u120 Z2910 120),(R (R Z4951 u90 90) u127 127),Z6864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7042 u88 88),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1816 u100 100),Z3551,(R (R (R Z5452 u91 91) u100 100) u124 124)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7461 u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u121 Z2121 121),Z3818,(R Z5766 u124 124)⟩,⟨(R Z782 u32 32),(R u57 Z2512 57),(R (R Z4500 u100 100) u117 117),Z6752⟩,⟨(R (R Z1205 u20 20) u56 56),(R u57 Z3021 57),(R (R Z5046 u114 114) u127 127),(R Z6890 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6934 u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u95 Z1485 95),Z3331,(R (R Z5283 u86 86) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z7084 u88 88),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1922 u102 102) u117 117),Z3649,(R (R Z5530 u100 100) u124 124)⟩,⟨⟨Z620,Z7797,Z620,Z620⟩,(R u108 Z2221 108),Z3883,(R Z5830 u124 124)⟩,⟨(R Z942 u20 20),Z2656,(R Z4627 u114 114),(R Z6795 u88 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6971 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z1700 65),Z3434,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R u7 Z340 7),Z7203,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1995 7),Z3710,(R (R Z5679 u100 100) u127 127)⟩,⟨Z657,Z2334,(R Z4215 u86 86),(R (R (R Z5871 u117 117) u124 124) u127 127)⟩,⟨Z1027,(R (R Z2741 u54 54) u61 61),(R Z4696 u117 117),Z6826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1765,Z3505,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z7300 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z2054 u56 56),Z3775,(R (R Z5724 u102 102) u127 127)⟩,⟨(R u7 Z716 7),Z2438,(R Z4342 u91 91),Z6735⟩,⟨(R u7 Z1132 7),(R u57 Z2946 57),(R (R Z5001 u100 100) u127 127),Z6869⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7050,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1824,Z3568,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u12 Z497 12),(R Z7469 u80 80),(R u12 Z497 12),(R u12 Z497 12)⟩,Z2136,Z3833,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u1 Z823 1),(R (R Z2581 u54 54) u58 58),(R (R Z4510 u100 100) u127 127),Z6758⟩,⟨(R u57 Z1242 57),(R u57 Z3033 57),(R (R Z5056 u124 124) u127 127),Z6896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u95 Z1582 95) 96),Z3353,(R (R Z5296 u86 86) u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z7096 u88 88),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1931,Z3665,(R Z5557 u124 124)⟩,⟨Z631,Z2233,(R Z4060 u90 90),(R (R Z5841 u114 114) u124 124)⟩,⟨(R u84 Z999 84),Z2660,(R Z4650 u114 114),Z6805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6977,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1723,Z3452,(R (R Z5363 u90 90) u102 102)⟩,⟨⟨(R u71 Z361 71),(R Z7227 u88 88),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z2010 71),Z3716,(R (R Z5692 u100 100) u127 127)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2345 u110 110) u125 125),(R (R Z4248 u86 86) u124 124),Z6717⟩,⟨Z1046,Z2836,(R Z4707 u127 127),(R Z6837 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7021,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1787,Z3530,(R (R (R Z5407 u90 90) u114 114) u127 127)⟩,⟨⟨(R u12 Z452 12),Z7335,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R Z2078 u100 100) u102 102),Z3782,(R (R (R Z5739 u102 102) u114 114) u117 117)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2454,(R Z4399 u114 114),Z6741⟩,⟨(R u7 Z1148 7),(R u121 Z2956 121),(R Z5019 u124 124),Z6877⟩⟩,⟨⟨⟨Z268,Z7061,Z268,Z268⟩,Z1831,Z3574,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z7507,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3841,(R (R Z5785 u117 117) u127 127)⟩,⟨(R u65 Z845 65),(R (R Z2586 u54 54) u58 58),(R (R Z4532 u102 102) u114 114),Z6765⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z5207 u86 86) u90 90) u127 127),Z6903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6919,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1361,(R u64 (R u62 Z3276 62) 64),(R (R (R Z5256 u86 86) u100 100) u124 124)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z7074 u80 80),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1873,Z3594,(R (R (R Z5497 u91 91) u114 114) u124 124)⟩,⟨⟨(R u12 Z548 12),Z7541,(R u12 Z548 12),(R u12 Z548 12)⟩,Z2189,Z3862,(R (R Z5806 u114 114) u127 127)⟩,⟨Z869,Z2632,Z4563,Z6776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6954,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u1 Z1668 1),Z3384,(R (R Z5306 u86 86) u127 127)⟩,⟨⟨(R u71 Z329 71),Z7147,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1977,Z3677,(R (R Z5586 u124 124) u127 127)⟩,⟨Z647,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z4100 u114 114),(R (R Z5852 u124 124) u127 127)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2665,(R Z4670 u127 127),Z6813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6985 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1735,Z3469,(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R u1 Z392 1),Z7269,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z2019 71),Z3737,(R (R (R Z5703 u100 100) u117 117) u124 124)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2423,(R Z4276 u90 90),Z6725⟩,⟨Z1077,(R (R Z2877 u117 117) u127 127),(R (R Z4936 u86 86) u127 127),Z6861⟩⟩,⟨⟨⟨Z194,(R Z7038 u80 80),Z194,Z194⟩,(R Z1813 u100 100),Z3546,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩,⟨⟨Z484,Z7387,Z484,Z484⟩,(R u121 Z2112 121),Z3806,(R (R (R Z5749 u102 102) u117 117) u127 127)⟩,⟨(R u12 Z769 12),(R u108 Z2485 108),(R (R Z4490 u100 100) u114 114),Z6747⟩,⟨(R u71 Z1174 71),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5040 u124 124),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6926,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z3322,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R u7 Z316 7),(R Z7079 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1919 u102 102),Z3642,(R (R (R Z5504 u91 91) u117 117) u124 124)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z7661,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,(R Z2212 u44 44),Z3875,(R Z5822 u127 127)⟩,⟨Z932,Z2651,(R Z4614 u124 124),(R Z6790 u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6960 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u65 Z1689 65),Z3390,(R (R Z5318 u90 90) u91 91)⟩,⟨⟨(R u71 Z333 71),Z7155,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u7 Z1990 7),Z3696,(R (R Z5670 u100 100) u124 124)⟩,⟨Z652,(R (R Z2318 u46 46) u61 61),(R Z4199 u86 86),(R (R (R Z5862 u114 114) u124 124) u127 127)⟩,⟨(R (R u84 Z1019 84) u88 88),(R u120 (R u84 Z2699 84) 120),(R (R Z4686 u114 114) u124 124),Z6821⟩⟩,⟨⟨⟨Z88,(R Z6990 u88 88),Z88,Z88⟩,(R (R Z1762 u100 100) u114 114),Z3500,(R (R Z5389 u90 90) u127 127)⟩,⟨⟨(R u65 Z424 65),Z7276,(R u65 Z424 65),(R u65 Z424 65)⟩,Z2030,Z3757,(R (R Z5715 u102 102) u124 124)⟩,⟨(R u7 Z707 7),Z2429,(R (R Z4299 u90 90) u117 117),Z6732⟩,⟨(R (R Z1101 u30 30) u54 54),(R u120 (R u118 Z2916 118) 120),(R (R Z4964 u91 91) u124 124),Z6866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7046,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1819,Z3563,(R (R (R Z5453 u91 91) u100 100) u127 127)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7463 u80 80),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u121 Z2125 121),Z3821,(R Z5772 u124 124)⟩,⟨Z811,(R u57 Z2518 57),(R (R Z4506 u100 100) u124 124),(R Z6753 u88 88)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R u57 Z3022 57),(R Z5049 u124 124),Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6938 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 Z1487 95),Z3333,(R (R Z5284 u86 86) u127 127)⟩,⟨⟨(R u71 Z320 71),Z7089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1923 u117 117),Z3651,(R (R Z5531 u100 100) u127 127)⟩,⟨⟨Z621,Z7803,Z621,Z621⟩,(R u108 Z2222 108),Z3899,(R (R Z5833 u117 117) u124 124)⟩,⟨(R u84 Z950 84),Z2657,(R Z4628 u114 114),Z6798⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6974,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z1703 65),Z3437,(R (R Z5353 u90 90) u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z7204 u88 88),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1996 7),Z3712,(R (R Z5685 u100 100) u124 124)⟩,⟨Z663,Z2336,(R Z4227 u86 86),Z6713⟩,⟨Z1030,(R (R Z2743 u54 54) u61 61),(R Z4702 u124 124),(R Z6831 u88 88)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1768,Z3506,(R (R Z5402 u90 90) u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z7301 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2055 u56 56),Z3776,(R (R Z5730 u102 102) u124 124)⟩,⟨(R u7 Z720 7),(R Z2451 u127 127),(R (R Z4362 u91 91) u124 124),Z6736⟩,⟨(R u7 Z1135 7),(R u57 Z2947 57),(R (R Z5010 u102 102) u124 124),Z6871⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7053 u80 80),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1825,Z3569,(R (R Z5472 u91 91) u127 127)⟩,⟨⟨(R u12 Z499 12),(R Z7471 u80 80),(R u12 Z499 12),(R u12 Z499 12)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3835,(R (R Z5778 u114 114) u127 127)⟩,⟨(R u1 Z825 1),(R (R Z2582 u54 54) u58 58),(R Z4514 u102 102),Z6759⟩,⟨(R u57 Z1248 57),(R u57 Z3034 57),(R (R Z5198 u86 86) u90 90),Z6898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u95 (R Z1605 u91 91) 95) u127 127),Z3359,(R (R Z5297 u86 86) u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z7107 u88 88),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1945 u46 46) u54 54),Z3670,(R (R Z5575 u114 114) u124 124)⟩,⟨Z635,Z2241,(R Z4076 u100 100),(R (R Z5842 u114 114) u127 127)⟩,⟨(R u84 Z1000 84),Z2661,(R Z4651 u114 114),Z6806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6979,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1724,Z3454,(R (R (R Z5369 u90 90) u102 102) u117 117)⟩,⟨⟨(R u71 Z364 71),Z7230,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z2012 71),Z3718,(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z2346 u110 110) u125 125),(R (R Z4251 u86 86) u127 127),Z6719⟩,⟨(R Z1070 u86 86),(R Z2848 u56 56),(R (R Z4714 u117 117) u124 124),Z6856⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1788,Z3531,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨(R u12 Z453 12),Z7336,(R u12 Z453 12),(R u12 Z453 12)⟩,Z2083,Z3783,(R (R (R Z5741 u102 102) u114 114) u124 124)⟩,⟨(R u71 Z746 71),(R u64 Z2462 64),(R (R Z4470 u100 100) u102 102),Z6742⟩,⟨(R u71 Z1167 71),(R u121 Z2957 121),(R Z5020 u127 127),Z6881⟩⟩,⟨⟨⟨Z269,Z7062,Z269,Z269⟩,Z1834,Z3575,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨(R Z541 u76 76),Z7509,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u108 Z2164 108),Z3854,(R (R Z5788 u124 124) u127 127)⟩,⟨(R u65 Z847 65),Z2613,(R (R Z4539 u102 102) u117 117),Z6767⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u64 Z3219 64),(R (R (R Z5220 u86 86) u91 91) u124 124),Z6905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15224 ok15224)
