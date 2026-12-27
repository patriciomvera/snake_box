import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s39884 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 81368827084820) (lf 155653)) (node (lf 58827831877675) (lf 963886874261880872) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 7527172407557188288576) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 137997836664840) (lf 15906480301) (lf 15906480301))) (node (node (lf 112161730035853) (lf 963875879145439243) (lf 882806692772347936) (lf 112161730035853)) (node (lf 3691405331) (lf 8043645201829859950636) (lf 3691405331) (lf 3691405331)) (node (lf 1108004270019068054) (lf 918844282260521032) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693419988264583272) (lf 1130522264463933472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563860617) (lf 7822257242551085383708) (lf 8560172049193664806954) (lf 14563860617)) (node (lf 1126004372998078634) (lf 7379535399074901999670) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 8412724216084984234060) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 16845094986) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 9150593952646429409308) (lf 1044942872669405252) (lf 990879889489035404)) (node (lf 112713432342723) (lf 131953610063926) (lf 112713432342723) (lf 112713432342723)) (node (lf 127558852821158) (lf 126458199326806) (lf 127558852821158) (lf 127558852821158)) (node (lf 3211583) (lf 1044909887320539144) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1089541) (lf 3391859) (lf 101165136658454) (lf 1089541)) (node (lf 33538393350157) (lf 14630469672) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 918839884214009920) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 101164466003980) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 15435874315) (lf 1044923081460105248) (lf 1812111379)) (node (lf 30239992635415) (lf 8043699245025388494892) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 8855401035659521736776) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007675) (lf 138000118366250) (lf 1007675) (lf 1007675))) (node (node (lf 972878685320429704) (lf 864776897476165660) (lf 855780691190202416) (lf 972878685320429704)) (node (lf 11732417495893935505438) (lf 7822320307239519846454) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348640) (lf 131955086458956) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293463) (lf 675614715862499336) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808796176) (lf 918828887084204072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412634141899923931268) (lf 8412616119798322495546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 14630600794) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227975) (lf 720652910891106316) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 3416479) (lf 7231871359099246788634) (lf 1613957)) (node (lf 1062946280693907596) (lf 131948912394280) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 8855401031261475225664) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 1130488178931875862) (lf 679987) (lf 679987))) (node (node (lf 1220755) (lf 1080949679992406044) (lf 101166210400294) (lf 1220755)) (node (lf 135802505322647) (lf 116559775957036) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 125357748158536) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 1130522265537675312) (lf 1941725) (lf 1941725))) (node (node (lf 119857237680274) (lf 8043699236229295472668) (lf 107764488159300) (lf 119857237680274)) (node (lf 106115691389105) (lf 7896161326730020814902) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 8486511196778003169364) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 747672311242735624) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 100062672109608) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 8043735281518988918842) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 8855473108646722584676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 972878683977744396) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 1080958476085461003) (lf 101165405421594) (lf 352267)) (node (lf 35737416605713) (lf 7084387488397454164012) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 125357211287616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 138001058578458) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 9150359765465805717532) (lf 1044926379994988582) (lf 10256777031044682629126)) (node (lf 2039993) (lf 8855446056262632734764) (lf 2039993) (lf 2039993)) (node (lf 6510321755) (lf 8855392030659290234956) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 12348989550) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 8043744272225569259548) (lf 118759604731992) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 117659958689846) (lf 5033730115) (lf 5033730115)) (node (lf 15638241477) (lf 9150666041026793046100) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 101164197134344) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 1116998268757737512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 119859250413626) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 16643981418) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 828747003898052630) (lf 155659)) (node (lf 90068884532267569981440010) (lf 1035944469373550632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097415308) (lf 8265042170506912530496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856897071) (lf 1130522262853320712) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253969) (lf 112157300195339) (lf 101165807943712) (lf 253969)) (node (lf 1466515) (lf 864785693569187884) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299993) (lf 1130500274633703462) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563942549) (lf 8412553052910864777244) (lf 972870983906574378) (lf 14563942549)) (node (lf 4094124077) (lf 8264979114614571089974) (lf 4094124077) (lf 4094124077)) (node (lf 8265136760400524181660) (lf 123158993305676) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 16845226058) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 125354795368476) (lf 127550328750150) (lf 6375612447)) (node (lf 125907840311491) (lf 7822284280641524072506) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 131955757547606) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1044909887320571912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1044936278686892054) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 1080987063388209192) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 7896161332227578953792) (lf 6107619411) (lf 6107619411)) (node (lf 17248952497) (lf 76974068940812) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403094675) (lf 16643981319) (lf 828755801064947750) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 918828889097732140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509769) (lf 981894677043822664) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007709) (lf 1130522265135022122) (lf 1007709) (lf 1007709))) (node (node (lf 32437539397651) (lf 7527172387765978988572) (lf 972874282441457712) (lf 32437539397651)) (node (lf 105565935583414) (lf 8412616117599299239990) (lf 105565935583414) (lf 105565935583414)) (node (lf 17248821465) (lf 8412679184486756958292) (lf 17248821465) (lf 17248821465)) (node (lf 3244315) (lf 828750301493461000) (lf 3244315) (lf 3244315))) (node (node (lf 12953329821) (lf 1035922479140667432) (lf 12953329821) (lf 12953329821)) (node (lf 56629748359235) (lf 109963645616186) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139051561) (lf 1026943867457142880) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162443) (lf 747674510265991180) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 3539325) (lf 828755800259641370) (lf 581639)) (node (lf 7449485359) (lf 16107044904) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 8412697187890150195264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 1130500273559961622) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 6862963500321660567580) (lf 1044936279760633894) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8855401020266358947884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 126457259802696) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 138001461477438) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 8855355975473992138780) (lf 107764488454212) (lf 1286173)) (node (lf 141300197744801) (lf 8486457137089800208438) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430972003) (lf 123159530176596) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309863) (lf 7231889363602151653384) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 900822184887795752) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 8855392020763685584954) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465828) (lf 1117018059967381604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424599) (lf 855760899980902412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217805837) (lf 1008906378532012043) (lf 882790194326568986) (lf 42334217805837)) (node (lf 62126769446953) (lf 8043618180232095678508) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 1080969471202246720) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 137999044821018) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 7379517370382741323804) (lf 1044926380397887526) (lf 14429642899)) (node (lf 34638710399003) (lf 9150611975841031946284) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 8265105227498765598796) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 104461456982078) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 8855401011470265925660) (lf 882809985535868990) (lf 88521223397517)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 981902373625217110) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522861) (lf 1044936277747367944) (lf 3522861) (lf 3522861))) (node (node (lf 12215181474) (lf 1026930672914726952) (lf 12215181474) (lf 12215181474)) (node (lf 12175328511995280900106) (lf 9150593969139103825978) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315742765) (lf 16845283422) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 720657309206052884) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 14227767336) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843401) (lf 9150485886046581620800) (lf 1843401) (lf 1843401)) (node (lf 1974385) (lf 1130484879725854732) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 14227767307) (lf 8560145022098342395936) (lf 1140957193)) (node (lf 12550824099) (lf 7527172396562072010796) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 954873079279550536) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315186392) (lf 137999849963558) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12416458889) (lf 7379562406379015110684) (lf 855785096081817648) (lf 12416458889)) (node (lf 4094009373) (lf 7527136373262611120182) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393756520478) (lf 9150611993433217990732) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3178773) (lf 630578719588712456) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 1080949679992946716) (lf 1044953867785797706) (lf 4228112407)) (node (lf 125908377215173) (lf 8412580091001303466042) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 9150593986731289870426) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473729) (lf 7010429357724455305228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7969849206241004863510) (lf 10000343173)) (node (lf 11879686315) (lf 125351439925288) (lf 11879686315) (lf 11879686315)) (node (lf 14295916739) (lf 8486457142587358347328) (lf 14295916739) (lf 14295916739)) (node (lf 958515) (lf 1044912087619141644) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 864776894657396764) (lf 8560054953404329705510) (lf 14161207443)) (node (lf 105015777091751) (lf 7896161321232462676012) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 8412724213885960978504) (lf 14564384969) (lf 14564384969)) (node (lf 892989) (lf 101166881923120) (lf 892989) (lf 892989))) (node (node (lf 50031738740763) (lf 8265042150715703230492) (lf 882809992917844030) (lf 50031738740763)) (node (lf 1581121) (lf 7822338321638029361206) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 9150548947436481200212) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 8560009900915381501960) (lf 3391773) (lf 3391773))) (node (node (lf 123158188531868) (lf 11543085096) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736542807803314182) (lf 8265060181606887161914) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 8855473106447699329120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375437) (lf 8560054939110678544396) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740061023700435124228) (lf 10469212171) (lf 792718201778995226) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 7527091331768779194412) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8412724209487914467392) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 137998776221718) (lf 2056371) (lf 2056371))) (node (node (lf 14295408773) (lf 7822194192156302082076) (lf 882796791127900198) (lf 14295408773)) (node (lf 12953526455) (lf 8412697176895033917484) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 9150666034429723279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1157561459784024256) (lf 16845832266) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 51129505521691) (lf 8043735265026314502172) (lf 127555697705030) (lf 51129505521691)) (node (lf 141300197630113) (lf 116560447045686) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280644) (lf 9150611997831264501844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457321) (lf 8560054936911655288840) (lf 3457321) (lf 3457321))) (node (node (lf 1417349) (lf 1116994970222805032) (lf 1417349) (lf 1417349)) (node (lf 13490495625) (lf 8412679170193105797178) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621449416) (lf 136354743648356) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359067) (lf 1044912086343794700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017453136398098442) (lf 1080966172666970123) (lf 828753601639006240) (lf 81000834017453136398098442)) (node (lf 91882494649641645491159056) (lf 837764095804915756) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 131954281152576) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 1130500274231050272) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805764245) (lf 8043600157037493141532) (lf 972878685991010346) (lf 10805764245)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 9150548943038434689100) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 138001460740158) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 981870487788011548) (lf 1044939574134489150) (lf 88521223348365)) (node (lf 46734412128323) (lf 123157516910646) (lf 46734412128323) (lf 46734412128323)) (node (lf 65428391780391) (lf 1008923971389489238) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359031) (lf 8560145008904202862600) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663433) (lf 13422362664) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 125356808634426) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 1130488177992351752) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 765693305479839764) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 765694404991467542) (lf 1335443)) (node (lf 26941055131661) (lf 14362001448) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915785) (lf 8043699256020504772672) (lf 16174915785) (lf 16174915785)) (node (lf 13577312605488510992432) (lf 1130494775330652172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473609) (lf 1080987063388209163) (lf 87965896851488) (lf 3288473609)) (node (lf 1515669) (lf 9150485875051465343020) (lf 1515669) (lf 1515669)) (node (lf 66526426865737) (lf 8043744296414825070664) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058409375531192) (lf 137999850258470) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 828750302433935496) (lf 8043645193033766928412) (lf 972878686393663536) (lf 828750302433935496)) (node (lf 35738356211759) (lf 8412580088802280210486) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 1080976068272013388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 666607516607741960) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 136349911810076) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 9150449853951027707962) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 1035947768177016922) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457347) (lf 7010456379322219577356) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1155205) (lf 3187075) (lf 828750302701420570) (lf 1155205)) (node (lf 11879686285) (lf 126450951569448) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 8043744292016778559552) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 1130494775867523092) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 981870486713860124) (lf 792724800190939174) (lf 1220629)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 8486529204579442917448) (lf 14564368585) (lf 14564368585)) (node (lf 2056429) (lf 138000521019440) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 104465953439806) (lf 120407060603027)) (node (lf 1441187619047702576) (lf 8412634131997808754742) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 981901274113589332) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 7231871349203642138632) (lf 3178785) (lf 3178785))) (node (node (lf 1368227) (lf 963870381587218472) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 8855355991966666555450) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 15033253984) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490125) (lf 855785093665898508) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152083120300038) (lf 327691) (lf 101165405126682) (lf 9740205152083120300038)) (node (lf 35737416622121) (lf 8412535047308448284716) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 123158187999296) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126035161941164210) (lf 1130491477735243802) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295474325) (lf 8412490002516081475612) (lf 1044926379994955814) (lf 14295474325)) (node (lf 136902151184567) (lf 119858310889516) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453719216282) (lf 8265096220299510841420) (lf 137453719216282) (lf 137453719216282)) (node (lf 3227907) (lf 16845832286) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 954848890023739420) (lf 127555697705034) (lf 18143888187405)) (node (lf 1153027620231053472) (lf 8486466144289054965814) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13134604257418583777348) (lf 126458065109076) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3244331) (lf 792708306174345224) (lf 3244331) (lf 3244331))) (node (node (lf 125355869618308) (lf 1008911876090232872) (lf 125355869618308) (lf 125355869618308)) (node (lf 15638143177) (lf 117660227125306) (lf 15638143177) (lf 15638143177)) (node (lf 61030076604459) (lf 131956831289446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 76973196525580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112711552966797) (lf 918839882200645639) (lf 765699902549606432) (lf 112711552966797)) (node (lf 16107700401) (lf 7379562415175108132908) (lf 16107700401) (lf 16107700401)) (node (lf 135804250415255) (lf 8043699260418551283784) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 137999447277600) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805764233) (lf 100066027552796) (lf 855777392655319082) (lf 10805764233)) (node (lf 94905178115550791936065562) (lf 9150666019036560490540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 981896876067078220) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 16844931142) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 8412724189696705167388) (lf 8560262132181328658494) (lf 720662262378037388)) (node (lf 55531042086981) (lf 125356540198966) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 1026938369899003990) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391803) (lf 8560172030501967134728) (lf 3391803) (lf 3391803))) (node (node (lf 1333122667527872550) (lf 112157300195368) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 100344827939107644646129676) (lf 1116994970223198266) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 1130496974085505032) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 101165002768404) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 972858889278668820) (lf 286725)) (node (lf 90067113590792198824411146) (lf 981901273039798312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 7822320312737077985344) (lf 14832738445) (lf 14832738445)) (node (lf 1080994217999302828) (lf 74774643032072) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828892453707908) (lf 1080969471201902603) (lf 101165807747104) (lf 918828892453707908)) (node (lf 1499315) (lf 8265006130714777223212) (lf 1499315) (lf 1499315)) (node (lf 135254427492502) (lf 8855355999663247949896) (lf 135254427492502) (lf 135254427492502)) (node (lf 1693419988264583256) (lf 137999447474208) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14564139159) (lf 7896044218846057807900) (lf 93463454990378) (lf 14564139159)) (node (lf 1126004372998078618) (lf 7527109351664846848054) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1008918473831350348) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 127551201411146) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 123155772080156) (lf 8560262135479863541828) (lf 2214846491)) (node (lf 117111478853827) (lf 136351656640566) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108013067185963174) (lf 1080981565830152278) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244351) (lf 74774173237256) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3473779) (lf 101165136691222) (lf 872488965)) (node (lf 59926672416781) (lf 1026943867054456872) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 8855355995265201438784) (lf 5839167571) (lf 5839167571)) (node (lf 17248952553) (lf 138001058463756) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812127763) (lf 131948912394251) (lf 87968312803360) (lf 1812127763)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 9150548940839411433544) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056411) (lf 93466340704298) (lf 2056411) (lf 2056411))) (node (node (lf 972878685320413320) (lf 8855301932278463594524) (lf 8560145030894435418160) (lf 972878685320413320)) (node (lf 11732412989545260630046) (lf 7896107283534492270646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401323098144) (lf 136353133035596) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326231) (lf 6125012661583527231496) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652048) (lf 963864884028997672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670170696942895236) (lf 900822187169611834) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227497) (lf 131956025983066) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260743) (lf 720652911159541772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3441021) (lf 747682205236772890) (lf 73735)) (node (lf 3288719403) (lf 136347495776296) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 9150548936441364922432) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 1130491477466808342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 1116978477548240924) (lf 101166210433062) (lf 14295408787)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 1035937872572366920) (lf 16711885001) (lf 16711885001)) (node (lf 140754267504860) (lf 138000521216048) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 119859250954395) (lf 8265060165114212745244) (lf 972885284000301124) (lf 119859250954395)) (node (lf 106115691389089) (lf 8043735279319965663286) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1008922871877861460) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 8560036922513145774088) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 1080963973643681832) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 9150621013826612281444) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 101164465766412) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 11543085063) (lf 855768596562296858) (lf 614411)) (node (lf 62126769446957) (lf 7379535393577343860780) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573102740) (lf 1035933474525855808) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147495) (lf 1130507970409906202) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 91266847686694) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 123156845821996) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 9150539935839179931724) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 16845832302) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 8265105201110486532124) (lf 127555697705054) (lf 85837127663781805736280076)) (node (lf 5570601027) (lf 8265123229802647207990) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 131955623329876) (lf 15906676933) (lf 15906676933)) (node (lf 3440941) (lf 101164197167112) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952419553286) (lf 12885426216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 8412724206189379584058) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 136355548954736) (lf 7584194667) (lf 7584194667)) (node (lf 3342687) (lf 693635711441780756) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 693636810953408534) (lf 286739)) (node (lf 102815948431523) (lf 116555346772008) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679561) (lf 8412616123096857378880) (lf 1679561) (lf 1679561)) (node (lf 61030076833839) (lf 137997836861448) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 13690830859) (lf 1044936279357980704) (lf 385041)) (node (lf 12550856883) (lf 8855301941074556616748) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 8043735289215570313288) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 138001058676774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416360585) (lf 837755299711893532) (lf 1044928579018244138) (lf 12416360585)) (node (lf 4094124061) (lf 8412553067204515938358) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 8486529206778466173004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 16845226078) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8855473069064303984668) (lf 1044953867785797702) (lf 2080595991)) (node (lf 125908377182403) (lf 7896071256936496496698) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 136353804124246) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 8560262102494514708488) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 101165136986134) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1117015860944044072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586627) (lf 8043735284817523802176) (lf 6107586627) (lf 6107586627)) (node (lf 1153054011597586608) (lf 137998105133068) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14161191059) (lf 16643981323) (lf 765703200816054310) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8855355984270085161004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 8855419050058031251528) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007677) (lf 138000118562858) (lf 1007677) (lf 1007677))) (node (node (lf 50029725442067) (lf 7822320292945868685340) (lf 96763332083760) (lf 50029725442067)) (node (lf 12886466746) (lf 8855337975369133785142) (lf 12886466746) (lf 12886466746)) (node (lf 15101272225) (lf 8486466160781729382484) (lf 15101272225) (lf 15101272225)) (node (lf 3277083) (lf 7231844327605877866504) (lf 3277083) (lf 3277083))) (node (node (lf 15100813469) (lf 94565113888808) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 7822338323837052616762) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 8855464099248444571744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195211) (lf 8560036924712169029644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 3383707) (lf 765696604014723098) (lf 1122313)) (node (lf 3154468903) (lf 16643981352) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 981890278997311552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 138001058545686) (lf 2023603) (lf 2023603))) (node (node (lf 1286293) (lf 7084324429206577840156) (lf 101166210727974) (lf 1286293)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1080973869248757832) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952545) (lf 16845832262) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 12348637254) (lf 18143888236565)) (node (lf 106115288670369) (lf 954863183674900534) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264581) (lf 8486529211176512684116) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326247) (lf 765686708141637640) (lf 3326247) (lf 3326247))) (node (node (lf 1417379) (lf 963872580610506792) (lf 1417379) (lf 1417379)) (node (lf 57730333745161) (lf 9150539925943575281722) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 15301689444) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178841) (lf 8560145011103226118156) (lf 3178841) (lf 3178841)))) (node (node (node (lf 80999653353768227677749252) (lf 1080963973643681803) (lf 84667361968154) (lf 80999653353768227677749252)) (node (lf 62125695639569) (lf 8264979109117012951084) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106488855) (lf 1116998268758081600) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 137999044952090) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 7527091322972686172188) (lf 828759099868315690) (lf 14429905047)) (node (lf 33539064422427) (lf 125355869110316) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321741) (lf 8412679180088710447180) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 104461859635262) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 117658213859356) (lf 104458571268158) (lf 86322065875085)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 9150566962934502342742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178801) (lf 101164197462024) (lf 3178801) (lf 3178801))) (node (node (lf 15436406946) (lf 1035937872303685672) (lf 15436406946) (lf 15436406946)) (node (lf 12175328519691862294538) (lf 123157785346106) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194661) (lf 1130480481410842632) (lf 7584194661) (lf 7584194661)) (node (lf 3473761) (lf 828753600833699860) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 747680006213517334) (lf 1204357)) (node (lf 12483649698) (lf 1008923970718318632) (lf 12483649698) (lf 12483649698)) (node (lf 1974473) (lf 109964048269376) (lf 1974473) (lf 1974473)) (node (lf 62129856946225) (lf 1130488178260787212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214731789) (lf 14362001419) (lf 882793492593016864) (lf 2214731789)) (node (lf 12550824083) (lf 8412616112101741101100) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 8855392028460266979400) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 1130522264866586662) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14563942537) (lf 7527136358968959959068) (lf 882806693846089776) (lf 14563942537)) (node (lf 11658630518499585654812) (lf 7822284278442500816950) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1576312652513886238) (lf 125358016593996) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3195157) (lf 630578720930889736) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1116978477548781596) (lf 1044953868188581976) (lf 6375596055)) (node (lf 117111478853765) (lf 8486367067296275890234) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 123159932829786) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506497) (lf 666609715630997516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122437) (lf 3473785) (lf 855766398881218582) (lf 1122437)) (node (lf 97318390292621) (lf 1080989262411497512) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 954868681233039424) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 137998105427980) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 900805692213231644) (lf 828759099599880230) (lf 12013756563)) (node (lf 105015777091735) (lf 8043735273822407524396) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 1008916274808094792) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 138001058758704) (lf 761917) (lf 761917))) (node (node (lf 85231410240267290920763402) (lf 8412616103305648078876) (lf 104465953243198) (lf 85231410240267290920763402)) (node (lf 35738356260913) (lf 7896125297933001785398) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040483) (lf 117661971955796) (lf 6913040483) (lf 6913040483)) (node (lf 3473693) (lf 6272640657369000624136) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 864791188308672552) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858438) (lf 8412634134196832010298) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404901) (lf 126458870415456) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391821) (lf 828759097855049740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 102258474024971) (lf 855785094605422618) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 7822239236948668891180) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 8486511185782886891584) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 1130522263792844822) (lf 1859795) (lf 1859795))) (node (node (lf 1745045) (lf 7895981168451274506268) (lf 882796791396335654) (lf 1745045)) (node (lf 1515703) (lf 981879283881033772) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 131954818023496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 118759604789336) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 8265096193911231774748) (lf 12348932166) (lf 15944730714125)) (node (lf 869299194036617376) (lf 8043744286519220420662) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134604257418583777378) (lf 125358553464916) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522857) (lf 765686710825992200) (lf 3522857) (lf 3522857))) (node (node (lf 1876141) (lf 12482723880) (lf 1876141) (lf 1876141)) (node (lf 128107668906181) (lf 963872581952913466) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084363) (lf 1080990361923174502) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 972854491232157708) (lf 3391835) (lf 3391835)))) (node (node (node (lf 81000834017453136196747268) (lf 12482723851) (lf 747685503771656224) (lf 81000834017453136196747268)) (node (lf 132504104607917) (lf 8855274919476792344620) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 136352327729216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 138001058627616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 8264961085922410414108) (lf 101166479032362) (lf 10134659209)) (node (lf 94905178124558541550665770) (lf 1080958476085968940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241755165) (lf 117661435084876) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 1130531062570352702) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 8855419025868775440412) (lf 972881979022852158) (lf 121506840682645)) (node (lf 46734412161093) (lf 8486529194683838267446) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8855446079352376918102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 882780298453483528) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128487) (lf 954875276826345512) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 1035930175990972474) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 1130491476527284232) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 792714903244111892) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 828759098526138390) (lf 1597587)) (node (lf 59926672416811) (lf 1008926169741606952) (lf 59926672416811) (lf 59926672416811)) (node (lf 16175079629) (lf 8265060184905422045248) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662171696) (lf 792710508083281932) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288604689) (lf 15033171979) (lf 972865486348402720) (lf 3288604689)) (node (lf 12349489300) (lf 109962706092076) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769417) (lf 8265105225299742343240) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 1130500274902138922) (lf 2056315) (lf 2056315))) (node (node (lf 972865490509791368) (lf 8265006121918684200988) (lf 101166881685552) (lf 972865490509791368)) (node (lf 35738356211743) (lf 8486367065097252634678) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332555800609) (lf 1117004865827848268) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 6124994647185017716744) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 837764092583575592) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 105565599039546) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 126458467762266) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 693631313395269644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7010483408616565243930) (lf 13221601413)) (node (lf 15906250925) (lf 1080990361923141672) (lf 15906250925) (lf 15906250925)) (node (lf 14698569923) (lf 8265105220901695832128) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 1130496974890811412) (lf 1007699) (lf 1007699))) (node (node (lf 1243008891726479364) (lf 1008892084880736284) (lf 792724801264680998) (lf 1243008891726479364)) (node (lf 105015642841239) (lf 954857686116761644) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1026930673317609544) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 138000521052208) (lf 2056413) (lf 2056413))) (node (node (lf 120409073885339) (lf 109961632350236) (lf 1044939579503476798) (lf 120409073885339)) (node (lf 1441187619047702560) (lf 8486421108292781178934) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913024067) (lf 9150566961834990714964) (lf 6913024067) (lf 6913024067)) (node (lf 3211553) (lf 747672309632122888) (lf 3211553) (lf 3211553))) (node (node (lf 1400995) (lf 1008906378532012072) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 9150503897146556252218) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 131956428636256) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 882806691430170636) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13422895236) (lf 864785690750451719) (lf 972878684917268506) (lf 13422895236)) (node (lf 62125695688745) (lf 819749697295401004) (lf 62125695688745) (lf 62125695688745)) (node (lf 990910679573217476) (lf 8486529200181396406336) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 991349) (lf 1130494776270176282) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 8486276978811053899804) (lf 91266847653926) (lf 14295408773)) (node (lf 16711622839) (lf 8412724198492798189612) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820241050) (lf 8412670172889455689804) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3252619) (lf 127555697811560) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477269) (lf 8855392004271011168284) (lf 12348932170) (lf 33537319477269)) (node (lf 1153027619828400288) (lf 963870382929657910) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638241507) (lf 1080980466318524500) (lf 15638241507) (lf 15638241507)) (node (lf 3260715) (lf 8560081958509419560968) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 8265123232001670463546) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261609034) (lf 136354877866086) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539291) (lf 8560262104693537964044) (lf 3539291) (lf 3539291)))) (node (node (node (lf 94568470126724) (lf 918839882200645643) (lf 828759099197227040) (lf 94568470126724)) (node (lf 131954281685164) (lf 7527136367765052981292) (lf 131954281685164) (lf 131954281685164)) (node (lf 135254427492562) (lf 8265060189303468556360) (lf 135254427492562) (lf 135254427492562)) (node (lf 1117028512710705334) (lf 87968782565408) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12416458903) (lf 7084387479601361141788) (lf 855777393997496362) (lf 12416458903)) (node (lf 105015911276715) (lf 131952938975276) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 8855419052257054507084) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 16845094982) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 8486511165991677591580) (lf 1044939574537420862) (lf 990879889489084564)) (node (lf 55531042021381) (lf 8855473083357955145782) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643239) (lf 8855464093750886432854) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 882780301137838088) (lf 3440955) (lf 3440955))) (node (node (lf 1333122667058085896) (lf 1080976068271767592) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12249124504285601103884) (lf 12483117114) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177901) (lf 1130500272620437512) (lf 16175177901) (lf 16175177901)) (node (lf 3539301) (lf 855765298027413524) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 1044916484390338580) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 7896107289032050409536) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 74775045685256) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139275) (lf 12885426187) (lf 101165807779872) (lf 139275)) (node (lf 1532083) (lf 8412580083304722071596) (lf 1532083) (lf 1532083)) (node (lf 135254360342678) (lf 9150503904843137646664) (lf 135254360342678) (lf 135254360342678)) (node (lf 1693419988130267224) (lf 137999447605280) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805747849) (lf 8043618171436002656284) (lf 972870983906541610) (lf 10805747849)) (node (lf 1126002723126591642) (lf 7822257256844736544822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832803997) (lf 8855446073854818779212) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 127551604064330) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1026906484061798428) (lf 1044942873072304196) (lf 2214846487)) (node (lf 125907571876035) (lf 7379562422871689527354) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255501365414) (lf 1117010363385987158) (lf 135255501365414) (lf 135255501365414)) (node (lf 3277119) (lf 972852292208902152) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 972878684648833046) (lf 1409359877)) (node (lf 11068316686594672508940) (lf 1035951066443415592) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 141303419314353) (lf 1130507969470382092) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570256915) (lf 868363) (lf 8560262115688654241824) (lf 5570256915)) (node (lf 65425170161703) (lf 8412634126500250615852) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043093) (lf 117661166649416) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056379) (lf 93466743357482) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 882802288954474544) (lf 1269787)) (node (lf 106115691405495) (lf 8043681236124437119030) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305049) (lf 8043744303011894837332) (lf 15101305049) (lf 15101305049)) (node (lf 3162395) (lf 828747002958528520) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225564) (lf 1008900880973791272) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670172895966150788) (lf 8855337977568157040698) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 136354072559706) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293511) (lf 828753600296828940) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3473789) (lf 747682205505208346) (lf 188423)) (node (lf 3288719399) (lf 868392) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 117660629778496) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056439) (lf 1130494776001740822) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 10469310492) (lf 972878685722574886) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8412679162496524402732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843240136) (lf 8855473093253559795784) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17249018097) (lf 1044931878828441648) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983818403986) (lf 8412634117704157593628) (lf 107764488323140) (lf 981886983818403986)) (node (lf 106115691323553) (lf 8265096208204882935862) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 8855446078252865290324) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 747672312316477448) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 12214255656) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 8412670162993851039802) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 126459138850916) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359063) (lf 1044936278015803404) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155085) (lf 11543085067) (lf 855768597904474138) (lf 1155085)) (node (lf 62125695672337) (lf 7527109346167288709164) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 8855473088855513284672) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 137999044624410) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 6863008536317934354460) (lf 8560262118987189125158) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1026915280154820652) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 116561923440716) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1130511271360757822) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663780156267462668) (lf 8412679153700431380508) (lf 12348932190) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040516) (lf 136353669906516) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457325) (lf 972878683709308936) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 918844280247222312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1008908578226700346) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742821) (lf 138000118751274) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 828750302298767380) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3211631) (lf 720658408717680662) (lf 548883)) (node (lf 11544125602) (lf 1080980466318344232) (lf 11544125602) (lf 11544125602)) (node (lf 1843405) (lf 900825485704495168) (lf 1843405) (lf 1843405)) (node (lf 13503521126143666995246) (lf 1130531058946473992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 385055) (lf 1026937269984591883) (lf 101165808074784) (lf 385055)) (node (lf 12282388643) (lf 9150449846254446313516) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 8265096218100487585864) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 1130507971215212582) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563844233) (lf 9150422815860589019164) (lf 8560262121186212380714) (lf 14563844233)) (node (lf 4362575917) (lf 102266795671606) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034719) (lf 1026932872340865100) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 828739306377019400) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 9150620974244193681436) (lf 118754638495814) (lf 4228112411)) (node (lf 117111747322053) (lf 8043645209526441345082) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 8412724223781565628506) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 1044909887723470856) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 855766397270605846) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 15033172008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 972854493581082636) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 774704900767809564) (lf 765703201084489766) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272279) (lf 9150566955237920948296) (lf 15101272279) (lf 15101272279)) (node (lf 958525) (lf 138000118693930) (lf 958525) (lf 958525))) (node (node (lf 50031738724379) (lf 7896107269240841109532) (lf 96764405825584) (lf 50031738724379)) (node (lf 12886466742) (lf 9150485880549023481910) (lf 12886466742) (lf 12886466742)) (node (lf 17248821409) (lf 963886875604074580) (lf 17248821409) (lf 17248821409)) (node (lf 3293467) (lf 720650711867850760) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454621) (lf 1080958476085461032) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 7896125300132025040954) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642281) (lf 125359358771296) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 828755799320117260) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134925950981) (lf 85764591550475) (lf 8560054946807259938842) (lf 40134925950981)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 9150566950839874437184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 1130507970141470742) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 7379472334386467536924) (lf 855775193632063526) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1117002666804592712) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 12348989514) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 112160655638556) (lf 118759604551750) (lf 18143888236557)) (node (lf 141300197695665) (lf 8855392018564662329398) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520133) (lf 1026937270387376212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408169) (lf 765686708410073096) (lf 3408169) (lf 3408169))) (node (node (lf 15369347235) (lf 1026922976333217832) (lf 15369347235) (lf 15369347235)) (node (lf 14564270277) (lf 116560715481146) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129425608) (lf 9150666049822886068324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277145) (lf 882782497745174540) (lf 3277145) (lf 3277145)))) (node (node (node (lf 81000833945388945089052676) (lf 12214255627) (lf 972862187813552154) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 8412553061706957799468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 12885770304) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 1130494776672829472) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 7822239228152575868956) (lf 792726997872017450) (lf 118209782145171)) (node (lf 34638576115739) (lf 1035922479409578028) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 963882477557563468) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 138001460576318) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 8265123215508996046876) (lf 972881979022819390) (lf 121506572230805)) (node (lf 124258908405955) (lf 8855446061760190873654) (lf 124258908405955) (lf 124258908405955)) (node (lf 57731273252903) (lf 119861129461846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 855758700689211400) (lf 3211569) (lf 3211569))) (node (node (lf 126456052375714) (lf 1080973869248479272) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 1026922976736215098) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 1130484879457419272) (lf 7584194637) (lf 7584194637)) (node (lf 3490145) (lf 747678906970325012) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 747680006481952790) (lf 1335429)) (node (lf 1417261) (lf 117654858416168) (lf 1417261) (lf 1417261)) (node (lf 1974497) (lf 7822338327135587500096) (lf 1974497) (lf 1974497)) (node (lf 62129856913457) (lf 720652914447876108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 882793492861452320) (lf 3288473613)) (node (lf 1515699) (lf 900814490588217388) (lf 1515699) (lf 1515699)) (node (lf 53332287332425) (lf 9150539933640156676168) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315055288) (lf 137999850127398) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139169) (lf 7822284264148849655836) (lf 101166881488944) (lf 14564139169)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (node (lf 1576312102422495262) (lf 1035940071595622476) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3227925) (lf 8559919828922833928200) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 10469851164) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 864793390150582330) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 1026940568922259546) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 675616914885754892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 8560145016600784257046) (lf 13221568645)) (node (lf 11611234445) (lf 1117018059967332392) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 8855392024062220468288) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 1130488178797658132) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918820090991149084) (lf 7010555472807673069606) (lf 14161240211)) (node (lf 135802505339063) (lf 8265096202707324796972) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493385) (lf 9150593976835685220424) (lf 123709622493385) (lf 123709622493385)) (node (lf 14020074998952721350716) (lf 855780694075883568) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85232590831888008332066826) (lf 900805694495195164) (lf 104465953275966) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8265123246295321624660) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 828753600028393480) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 918834384642424872) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 8486421110491804434490) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835916005) (lf 1080987063388291168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440973) (lf 792710505197600780) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605864921497911300) (lf 125351036780555) (lf 882806692369694746) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 7896026213243641315372) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1008911876761583680) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 137998776385558) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 8043555121041219354652) (lf 8560172046994641551398) (lf 10537312389)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 104576584816600607743361050) (lf 136352864600136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 118759604838488) (lf 3187075) (lf 3187075))) (node (node (lf 33537051025429) (lf 8412670146501176623132) (lf 118759604551754) (lf 33537051025429)) (node (lf 1153027620231119024) (lf 8265105215404137693238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604255219359170628) (lf 1035944469642133588) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3162411) (lf 828759097586614280) (lf 3162411) (lf 3162411))) (node (node (lf 15369347205) (lf 918839882200645672) (lf 15369347205) (lf 15369347205)) (node (lf 119310502109321) (lf 8855401027962940342330) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930565173291) (lf 15435907174) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440987) (lf 76972122783756) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293049477) (lf 900825483422728199) (lf 747685504040091680) (lf 95118293049477)) (node (lf 12886352044) (lf 9150422824656682041388) (lf 12886352044) (lf 12886352044)) (node (lf 103367511405016791359471638) (lf 7822338331533634011208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 1130507970812559392) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376981) (lf 8412535038512355262492) (lf 1044936280029069354) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 1116987273641803820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 8265123241897275113548) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 138001460871230) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 9150566931048665137180) (lf 1044939574134521918) (lf 121506840682637)) (node (lf 55530505183301) (lf 1026920777712959542) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 9150593984532266614870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 882780298721918984) (lf 3522871) (lf 3522871))) (node (node (lf 57727112241161) (lf 1008918473160097832) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153092) (lf 126456320278586) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 1130494775062216712) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 855785094202769428) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 792716002755739670) (lf 1597603)) (node (lf 33538124898317) (lf 1026940568519524392) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079625) (lf 8412634137495366893632) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792527921200) (lf 792710508485935116) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1204243) (lf 15301640199) (lf 1044923081460072480) (lf 1204243)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 8412679177889687191624) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007723) (lf 138001058709546) (lf 1007723) (lf 1007723))) (node (node (lf 972878685320429716) (lf 8412580074508629049372) (lf 1044936280431722544) (lf 972878685320429716)) (node (lf 34638576148511) (lf 105565330604086) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 13691076684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227927) (lf 828744803935240200) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 864785690750451752) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 7896107285733515526202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273269289) (lf 1080983764853407834) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162439) (lf 828750301761896460) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3375485) (lf 720660607740936218) (lf 1220741)) (node (lf 130304007577741) (lf 1117019159478976552) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 8412679173491640680512) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1130507970007253012) (lf 811091) (lf 811091))) (node (node (lf 10182981046450943836164) (lf 1035913683047612444) (lf 855785095410728998) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 8855392013067104190508) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 8855464086054305038408) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 972874284387729456) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 7822338307344378200092) (lf 104465953570878) (lf 120409073868947)) (node (lf 11806208975238779502624) (lf 8855355989767643299894) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504023779) (lf 119860995244116) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 747672309900558344) (lf 3244321) (lf 3244321))) (node (node (lf 1466531) (lf 1026920777309929512) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 112162668904506) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 136354475212896) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 101164465569804) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 864785690750451723) (lf 101165405290522) (lf 106507)) (node (lf 35737416605737) (lf 8855256905078282829868) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 1026926275271098432) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958565) (lf 1130496975293464602) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 774704904928591900) (lf 972868784883318822) (lf 1237015)) (node (lf 1581241) (lf 8486511174787770613804) (lf 1581241) (lf 1581241)) (node (lf 137453652033690) (lf 8486457149184428113996) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 127555697860712) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477261) (lf 9150539909450900865052) (lf 118759604600920) (lf 33537319477261)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1117009263874359380) (lf 15369789637) (lf 15369789637)) (node (lf 3309867) (lf 855785093397463048) (lf 3309867) (lf 3309867))) (node (node (lf 56628540153895) (lf 1035933474257109032) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012041) (lf 8412697184591615311930) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261609002) (lf 1117024657037197418) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211615) (lf 675621312932266004) (lf 3211615) (lf 3211615)))) (node (node (node (lf 112160656171140) (lf 954868679756480519) (lf 792721500313878560) (lf 112160656171140)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 118761685926038) (lf 8412634141893413404744) (lf 118761685926038) (lf 118761685926038)) (node (lf 2039929) (lf 87969185218592) (lf 2039929) (lf 2039929))) (node (node (lf 14563942551) (lf 7379535384781250838556) (lf 8560145027595900534826) (lf 14563942551)) (node (lf 105015911276699) (lf 136350985551916) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 9150566957436944203852) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 16845226054) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 1008892085552283676) (lf 972885277557702724) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 126456051843126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135255501365474) (lf 125358687682646) (lf 135255501365474) (lf 135255501365474)) (node (lf 3522875) (lf 74771757318152) (lf 3522875) (lf 3522875))) (node (node (lf 1333122667527872520) (lf 1117004865827602472) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 14832738501) (lf 131953878499386) (lf 14832738501) (lf 14832738501)) (node (lf 15906676941) (lf 138001058430984) (lf 15906676941) (lf 15906676941)) (node (lf 3359079) (lf 8560145015501272629268) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286727) (lf 3441003) (lf 8560262109091584475156) (lf 286727)) (node (lf 90068884532267570048622602) (lf 1026937269984591912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 8043681241621995257920) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 137997836697608) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 139271) (lf 13422362635) (lf 972878685319921696) (lf 139271)) (node (lf 1466531) (lf 8486367059599694495788) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 112163608428616) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 1130496976098770982) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416458901) (lf 8264979100320919928860) (lf 93465870909482) (lf 12416458901)) (node (lf 4362575931) (lf 7896044233139708969014) (lf 4362575931) (lf 4362575931)) (node (lf 14832738461) (lf 9150593979034708475980) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 138004279394378) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 8855464061865049227292) (lf 118753161986118) (lf 4228128799)) (node (lf 117111747289283) (lf 7527136375461634375738) (lf 117111747289283) (lf 117111747289283)) (node (lf 135255434215590) (lf 14362165334) (lf 135255434215590) (lf 135255434215590)) (node (lf 3309887) (lf 74773099528200) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 101165136855062) (lf 4630585349)) (node (lf 11068532865974057410602) (lf 123152416636968) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5704933443) (lf 112163071557696) (lf 5704933443) (lf 5704933443)) (node (lf 16175145137) (lf 76973666287628) (lf 16175145137) (lf 16175145137))) (node (node (lf 10134659219) (lf 16107044875) (lf 6494019617145101828134) (lf 10134659219)) (node (lf 65424633159703) (lf 8486421102795223040044) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 8412697192288196706376) (lf 14564384981) (lf 14564384981)) (node (lf 1007725) (lf 138000118399018) (lf 1007725) (lf 1007725))) (node (node (lf 32437673631771) (lf 105563585773596) (lf 96761989873712) (lf 32437673631771)) (node (lf 105565935583414) (lf 8265042165009354391606) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101304993) (lf 8265105231896812109908) (lf 15101304993) (lf 15101304993)) (node (lf 3195163) (lf 693629114372014088) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 1026915279751708712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167501956) (lf 9150485882748046737466) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738601) (lf 8486529217773582450784) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342663) (lf 747674508923813900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3506557) (lf 747682206847385626) (lf 319495)) (node (lf 4228259887) (lf 1117024657037197352) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8265123235300205346880) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1130496975025029142) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 6715389547731715719196) (lf 101166210596902) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 963864885371519020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9150620998433449492552) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 138000521347120) (lf 17249018081) (lf 17249018081))) (node (node (lf 119859250946194) (lf 918820093004709916) (lf 1044942878038360132) (lf 119859250946194)) (node (lf 141300197744817) (lf 8412670160794827784246) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 9150593983432754987092) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 828755799051681800) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 864793387331960872) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 954865382698156090) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063176) (lf 1080989262411546724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408215) (lf 101164465897484) (lf 3408215) (lf 3408215)))) (node (node (node (lf 42333143965709) (lf 918834384642424843) (lf 8560145018799807512602) (lf 42333143965709)) (node (lf 35737416572945) (lf 7822257251347178405932) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 126456722931776) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 137999044657178) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 7084369465202851627036) (lf 1044926379995152422) (lf 12282159251)) (node (lf 34638710399019) (lf 8855464070661142249516) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869853) (lf 8043744298613848326220) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 138001460543550) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 963856089278496796) (lf 127555697754216) (lf 88521223397525)) (node (lf 97322144410151951708749891) (lf 119858981978166) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 8412697199984778100822) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 101164197330952) (lf 3506477) (lf 3506477))) (node (node (lf 127005875298467) (lf 954873077803057192) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256454401242972170) (lf 8855446063959214129210) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7315742797) (lf 138001460928574) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 7010483405318030360596) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 8560009908611962896406) (lf 548899)) (node (lf 12483657899) (lf 1117009263874179112) (lf 12483657899) (lf 12483657899)) (node (lf 1974477) (lf 8855337980866691924032) (lf 1974477) (lf 1974477)) (node (lf 1648379043718676526) (lf 137997836992520) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 9961448981879765155846) (lf 116555346771979) (lf 855771895097180192) (lf 9961448981879765155846)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 8412670170690432434248) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 137999849930790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139157) (lf 102265050841116) (lf 1044928579421143082) (lf 14564139157)) (node (lf 4362575901) (lf 7379562420672666271798) (lf 4362575901) (lf 4362575901)) (node (lf 53332690001951) (lf 8855464088253328293964) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 7231754255613330292744) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 126454307012636) (lf 127550328913990) (lf 6375596059)) (node (lf 125907840344261) (lf 8265006138411358617658) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 1008926170412744794) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440961) (lf 828743704692031500) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 855766397539041302) (lf 9463472261)) (node (lf 11068532865974057410572) (lf 1035953265466703912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14698586323) (lf 8412670166292385923136) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 137998105296908) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 819740897712603164) (lf 765703202426667046) (lf 12013723795)) (node (lf 105015777091763) (lf 112161729380396) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762043081) (lf 119860189937736) (lf 136903762043081) (lf 136903762043081)) (node (lf 893021) (lf 101166881873968) (lf 893021) (lf 893021))) (node (node (lf 32437673615379) (lf 8043681221830785957916) (lf 8560262124484747264048) (lf 32437673615379)) (node (lf 12819316918) (lf 109963377180726) (lf 12819316918) (lf 12819316918)) (node (lf 1153045214430691488) (lf 8855401042256591503444) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3375389) (lf 720650712136286216) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 1116987273641295912) (lf 15101075617) (lf 15101075617)) (node (lf 12027664485213765386246) (lf 8043699252721969889338) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129453998121) (lf 1035951066711900256) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 765688907433328652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 1080949679992307723) (lf 828759098794573850) (lf 40134926016521)) (node (lf 7449468971) (lf 7084369473998944649260) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 119859653066816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 137998776188950) (lf 2056403) (lf 2056403))) (node (node (lf 1220741) (lf 7527046286976412385308) (lf 8560145025396877279270) (lf 1220741)) (node (lf 9076653868811560468630) (lf 8265123224305089069100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 13422641224) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248821441) (lf 12349038666) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477275) (lf 7896161312436369653788) (lf 12348801094) (lf 33537319477275)) (node (lf 141300197695649) (lf 9150539923744552026166) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930430971973) (lf 8855464092651374805076) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424553) (lf 7969759126551875895304) (lf 3424553) (lf 3424553))) (node (node (lf 1876131) (lf 102261695397928) (lf 1876131) (lf 1876131)) (node (lf 15638012101) (lf 8265105217603160948794) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465800) (lf 131956697071716) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342681) (lf 76970780573708) (lf 3342681) (lf 3342681)))) (node (node (node (lf 81000834017446539126980612) (lf 102261695397895) (lf 1044919782925221914) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 8486340038001930223660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317907527) (lf 9150666030031676768320) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130791) (lf 1130496975696117792) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959222418) (lf 7896026204447548293148) (lf 101166478868522) (lf 117659959222418)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 8855401037858544992332) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1130522266477199422) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 8412697168098940895260) (lf 104459913445438) (lf 121506572230797)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 8412724221582542372950) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244337) (lf 855758700957646856) (lf 3244337) (lf 3244337))) (node (node (lf 15436529831) (lf 1117002666804314152) (lf 15436529831) (lf 15436529831)) (node (lf 42336231399437) (lf 9150611983537613340730) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 1130485978969063432) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 747678908312502292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 8560036930209727168534) (lf 1597573)) (node (lf 33538393350187) (lf 1080981565829988392) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101173961) (lf 7896125303430559924288) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792662171752) (lf 1130491476795719692) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731785) (lf 14630469643) (lf 8560172043696106668064) (lf 2214731785)) (node (lf 1466517) (lf 8855337969871575646252) (lf 1466517) (lf 1466517)) (node (lf 66526963769429) (lf 116561655005256) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 1130531060959739942) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139145) (lf 7896071240443822080028) (lf 101166881521712) (lf 14564139145)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 126457528238156) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 828743704423596040) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8855301948771138011194) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243881) (lf 125358956118106) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 8560262110191096102934) (lf 10000375941)) (node (lf 15906218155) (lf 15301640232) (lf 15906218155) (lf 15906218155)) (node (lf 14430134467) (lf 116561118134336) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1130491477332590612) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 954848888546983964) (lf 792724798848761894) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8412670155297269645356) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 123158724870216) (lf 15101272277) (lf 15101272277)) (node (lf 2105595) (lf 1130507971886301232) (lf 2105595) (lf 2105595))) (node (node (lf 102814874558611) (lf 8855337961075482624028) (lf 972881985465417790) (lf 102814874558611)) (node (lf 35738221944865) (lf 8265060179407863906358) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806307) (lf 8412697198885266473044) (lf 6778806307) (lf 6778806307)) (node (lf 3522845) (lf 7010510420318724866056) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 954863182198259752) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 918836585679126586) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 1117015860944126048) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457357) (lf 792710506539778060) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152082650513412) (lf 327687) (lf 101165405093914) (lf 9740205152082650513412)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 8855446067257749012544) (lf 121510599237781) (lf 121510599237781)) (node (lf 1728691) (lf 137998776516630) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 8264916049926136627228) (lf 91264431734822) (lf 117108525670533)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 137453719216338) (lf 8043735291414593568844) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195139) (lf 138003206307928) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 8486457122796149047324) (lf 12348801098) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 8412679167994082541622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13134604257418382426180) (lf 8855473099850629562452) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195179) (lf 7010555456314998652936) (lf 3195179) (lf 3195179))) (node (node (lf 1876101) (lf 954868679756480552) (lf 1876101) (lf 1876101)) (node (lf 128106595131529) (lf 9150548933142830039098) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 9150666050922397696102) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 1044912086343827468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112710479093893) (lf 900825483422728203) (lf 8560036935707285307424) (lf 112710479093893)) (node (lf 16107577516) (lf 102266124582956) (lf 16107577516) (lf 16107577516)) (node (lf 119311441748119) (lf 7896125307828606435400) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 1130511269347491872) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 8486322014807327686684) (lf 101166479163434) (lf 14563860629)) (node (lf 94905178124558541550600218) (lf 11543593004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 8412697194487219961932) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 138001863229508) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 119857237147676) (lf 972881979425620030) (lf 121506572181645)) (node (lf 55531042054213) (lf 8855464076158700388406) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 123159664394326) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 7969876220142187741192) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128457) (lf 1026932871938015272) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601153036) (lf 1080966172667363386) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177957) (lf 765686711698407432) (lf 16175177957) (lf 16175177957)) (node (lf 3457381) (lf 101165002473492) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 106663500726404) (lf 3359091) (lf 882806692101259286) (lf 106663500726404)) (node (lf 59926403964941) (lf 119853881704488) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429390024) (lf 8486421113790339317824) (lf 131956429390024) (lf 131956429390024)) (node (lf 16175177961) (lf 1130500272888872972) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 15301640203) (lf 87967239061536) (lf 1543675923)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900407449987498056) (lf 963880278534307912) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007707) (lf 1130507971483648042) (lf 1007707) (lf 1007707))) (node (node (lf 972878684649324680) (lf 8486367050803601473564) (lf 101166881816624) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 7527172402059630149686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517664) (lf 9150666036628746534988) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277079) (lf 675614715594063880) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293649) (lf 900814488306286632) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 8043681238323460374586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 1117012562409242714) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 7010483400919983849484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 828753601236353050) (lf 13221666949)) (node (lf 15906218125) (lf 15435874344) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 963875880487796800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 137998642003988) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 85769020833820) (lf 882806693175001126) (lf 10537312403)) (node (lf 135802505322663) (lf 9150539918246993887276) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 9150611991234194735176) (lf 15101272265) (lf 15101272265)) (node (lf 2105565) (lf 972874284790382640) (lf 2105565) (lf 2105565))) (node (node (lf 102265051635858) (lf 7896125283639350624284) (lf 107764488126532) (lf 102265051635858)) (node (lf 1441187618913386528) (lf 112162400469046) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789635) (lf 8412724220483030745172) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 7969741112153366380552) (lf 3277089) (lf 3277089))) (node (node (lf 1859747) (lf 1035927976698888232) (lf 1859747) (lf 1859747)) (node (lf 57730333745223) (lf 7896161328929044070458) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803301) (lf 1035953265735155812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 101164465602572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 94565113888779) (lf 1044936278955327514) (lf 221195)) (node (lf 62125695672361) (lf 100067101294636) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 8855464081656258527296) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958549) (lf 1130500273828397082) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 8855211860285916020764) (lf 91265773944870) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1008900881645305900) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 954875278302806092) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 138004280049768) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521677) (lf 116558702215196) (lf 1044953873154637912) (lf 51129505521677)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 15906709733) (lf 14227947604) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 882806691161735176) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 105560230330408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874296242312) (lf 9150566947541339553850) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288167125515646877738) (lf 16107044970) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277151) (lf 828747003763834900) (lf 3277151) (lf 3277151)))) (node (node (node (lf 112161729912964) (lf 954868679756480523) (lf 855785095008075808) (lf 112161729912964)) (node (lf 3691405347) (lf 7896071249239915102252) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068054) (lf 8486421118188385828936) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 137999447310368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416376969) (lf 7527109337371195686940) (lf 882798990419591210) (lf 12416376969)) (node (lf 105015911211163) (lf 7084387493895012302902) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 119860458373196) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 138003205521482) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 1044942872669372484) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 12214681654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108013067185963174) (lf 1035945569153761366) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3309885) (lf 972852292208869384) (lf 3309885) (lf 3309885))) (node (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 136351925076026) (lf 15906480325) (lf 15906480325)) (node (lf 15906676909) (lf 1130507969201946632) (lf 15906676909) (lf 15906676909)) (node (lf 3408231) (lf 882786895791685652) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p39884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53471a4e179c6e39640a98e16a5df0a646f652ed853205ea969ce7f030a3942720d2d31c82060c72152eb9cde060c0c28e5d24ce391a974c2d306514b9e102928f811e4a3c3ab52e590721d5293bc6a505a649da971c3310651496e352820f042608540d9925aa5bf20a43a252db81be391a968c099012a37aa956c73d24cb20a43794e39808e07c496846db9dc6092407286a51d1e4ab436d92670566499472d83291cda0cc40c180ff01ea37d471c804302964a1236dc0e5255a3a3c72286db03263a52956c6a500be018472d92ad1d0d3a3e04d92df1cd91b6e0728e45008a3b8c124808f0e121b6c38e92db008a038474a84711d1d4b863529290a5bf02640888df4a5b7027405192daa5bb212c3bb52dba49a396a96cc5731aff11c46bf52d78ad2374a96ac09b013237ca969c18503163962137c7570eda09ba968c02500a149fe35286510c8a49fc165832ea4b33a442b98ef88dfb20ec37e51c7a4b209ba40fc6430d6a471c40f41318e0a1d540478131041149be2a9864324de1fc2967c03900f54b360308047036a4adc965c2050e864b2641d8756a58f06b41ad52c5808e4ada961c08f00da4b0638288390df51b8e017807a8dab1aec017803102fd00163a087490daa1b8c37787a500094afe384808e800b001402a52bd90521e8295bc1b503c14ab69268e718032084a700d29b1ce10396700929324da4ab474e92ad0d6e1a94072835b0655039695b8ee31c024ab4352832f053a0af40728e22a577014400080dea57300cc8f040e59c964ae40c580a3008a0254127806101c94ae63288e612502059c14d476d90761db295bceb3255b0ac49294e0183724ab470052999c16023a36fc6df011d3b2e414871c9c171c7441487088dbf1b7c3854e01a5523b8c35b86a506560cbc1ad829d057a4a6c95a92b71cc23acc12492991c9601140518e01013203960478ecb0e121b6c38e80e508e23b62700c6a30c9e19147008df923a2381c2428e0b0bb211c46b452b79c96062c7304005800a0ec295ac05f00c23972959c17124a94ac641c8718a55f014492bc08f24ae1bba956c2b103d14aae407872aa5531a94953c1c104254a9619881a0a5471e7439c52a18d4a0d041588328a3e30a7419891f08dbf1b7c38f80dea4b7091402386a5011e496c38483310db60ca43a2829d03bd4a7e14e8328a53b062c06f529b82d24a0294cc651020a0a6a8f8c26d23e2077a94bc8390e814a5641d8726a5271ae43528241252306ec109479d90721e72947c83b0e0d4a36352834506554a2e39c81a2a513026c942528786624a160d09283811e495c39c52818d4a1a8c0a1527f8d4a0d0c195527d8e3e203c3a3527b81be014493cc71910721bba93bc2dd065149d60d0927381761cec938c83b0e253b8e93882dd1dc549c6352832905a63b8a937c84b103d49b6352820ea4d71b8c3a4480590822012934c749011e1b8c38652678d4a1a8c92e52658d4a0acc1a18328a4c71bfc930c6db0e2a02ea92fc1b503bd49760568146a4b709b492cc08f0ed6495e41c8704a4ab00dc03d5253837207a2928c2d50d25206e0dc81ea8dcf1b9c40d524f806a473a926c6a50d46051a3bac49b0b56480a375c6eb0ee9071625286948387070c0e28658a49716f434846e98dd220d2924c78b0675491e07582caa48b198c2cc867ea48704b40b05209a4121dda372c82f0dca1e3c19c522585060a6a290c6b50a42489441f52418ce648fe16a8694a47b19cc36482d90d29481e3629206a47703ac2405239837e007a376c6ed0f1548de1348ae6a46b06ec01c81d8a46710b4252921ca463032c915522f885a487a916c33b05561e2c3b8c84b0ee148ae142922985c20a6a913c51d0f7a489642087e6a44703340bd5221885a129c90fc505243b033422e521b850a485e16e9216a4330a1490bc0d305351a0e32d8682a42b13e436152138ce212cc908c6c90fa30b7c34a47bf90621efa397c7d110961cba907c03d03b148363dd920b90961f42904c84b1055481e2dc8690a40b171434847c590961f12901c67f240314743f4c82f10621fa28ffc5650d82116a8fec65f0916108c22451fb8026006c1cf41bd837a06ec18251f9860a47de0dd820ca3eb1b1c34c51f38d8e1b2c2e851f18e8247be41c876a860b1a9418251ed901e1c7a8f5c65d0ab247a635a87f51062210a0dfc1bd037e19628f3c6c90d3147963378696a3c71a945ff51e187ba016a8efc4bd0d31477630086c2a3b71a945fd51d987ae016a8ebc34b04f1475606091d38396007a241c4830c9211f2296c52d0a4e1b0a8e8ce070996382a8e7c3d100b5473635a8339107e21043c651cb83ae073c00f51c98a0e1b0a8e3c84b1079471632d86810aa6470e41687f390821fca8e0c227237f1ad43b2881d108946f630091bb89fe1b0a8dcc69f09ca0f8c26a51b789c213428dac6c705b646ce2608694a36302d40a051af8ca619242be4d73a35e35142468d72a35f124424b8d2ea35b196c2d8849b0d0946ae32d86670d0546a618783111515469e491830d11bd46962188433003d468e2f48a40a34317bc8cfc2630c394676350827d062e0c1c179519b89c21a7c2858429099d30268cd8491092630228cdcc05093630ea8ccd1991646126c5aa51998922124c593519784c617bc113519583ba07e233fc65b0cfd) (ReplayFast.packedGroup 6 0x2fce7208e8d02561a8c326864517e63b9a720d37f1c32063402f8043011e1c2c40787df02561a8c32686450b0e390474a8e990a2a366c23383ab0ad23a4c65783d91d2d390609586a30f0a04ac35186a5274a4db2717c79f1c4b20ec3d54e1982561a8c3528be105de4b847504de99d0e4d4470c4bf39dea161c3c2c5731b351b5e71293511d3d184e0478e0b01c115c609286a50306390473a82bd065d15be73f93291ca1133675693511c651326001805087c30a8c93d42a5848e0944744429f9e160f84127805f008606d4152857324d207c4761412ba7263c2c780812b012e02640488e831d8638bc9468ef126a20a7a199ce951e16193432286a51df6161c2b98bf282574e4c7858f0102563bc49708eab0bb20ccc1f0ce9525420392199d393054a3b0c0f88a44854b1a949d5832a82574e4c785812b25520a7e9c58eaa836f0824005813282574e4c785805f031a010c12a808f0e0e20ec3ab8e9502563aac2ec82ef036a0822095d3931d2a3c2c02f818d00860954047870b101e1e1426484cd1bd21a6c0958ec303e20f8430981b706460c848ed82a5053e0ccc2eb881e836f184c02f818d04aa0bb417481b70ae215bc40f43e184aa1a948e38215042306ec108412b8e0e20ec36b870510721bec9c9805f00861a949a8820f042638bc10a81b300461c3403583e1025600429d7c1af17d51b6e36d8e8a9deb3b8c77a53a18a8e0762386c02300dd078e302898e836f023c38687e110221c24414874524d2078c30781b7054a184c40f539389963c249708ea7049e063c02f80432726023c04b80991cfe3aec9468eed05de3c1c13c834b1da13c1e77c86a50c4e4cc4783856917e94e4e2658f0925c23a9c127818f00861a9438488290e3a1d149c98eed065e0cac14e93b127423a429c9c70d0fc22044385880f0f0a3be4784824f031e0bbc190939306624ed475d8335275e39fa9dacef91e1209e430886270c1e15a478353b39e12193432286a50b0e49645fa53b18086497c0f88ed106823aea9d7c0fb1da14eb69328758a7570d0476c53a1857a4ce49d04e1f8132024470f53a99e1611c472b4e4d8c9e191424286a31de2393477a8471273e35a29cdc64f0c8a1214351939aa7274e4c78053a78d461a949d2c2ef17c14e8e387808ea7170bbc352938aa74339542658e50a73b4aec9ce539f8bb23bb29cece9f049e3bd29cdce471d564e662388d6ca72f010c070539582924c329c9c64f0c8a121435186a517c22f6426584711ca14e46996938fa3a239aa9c6c5d907d54aee12692baa5434a8476c538b8bb22fea9c4c2ef17354e1e2658da0a70b097c13189e2a7071c140475381a6d2091c74f537fa6fe094c12a8e8ca6ff3a641288ef4a6fb132c627537b8d463a9c2658d9aa4d349a40f0537985de0c8298fc0d908c1208642088210c851d2698f8748a6ef20a438e9338a6cb1a8c3529365062e2f829bac6a3189d4dce177831ea6e349943b7536f812e07c4122927aa6db4b84756536b80c2018c7535369849a090c75b536785a60b2295dc2551d5949ee02187210fc21d240ef800b000649ea390c0430dee1c8495d53658d462d9a9b1c80f0f094d863138276a6bf189c13c535d8662085413a535b8c4e09ea9acc6a5065d4d5e051818b00c20bbc151813326724d567658728a5f34be45ca53538fc21d729a7c18d00be4d3a3d3c7890f4d4d463528233041d4d3e18f81330f0e1f8439652c1a582023a9a6c707011d4d2e97880baa6933a6c1778eb6a68f4bf419f5345870a472a9a1c149029a4c3471153418d4a084a99fd2ad03414cf6021809100d6014c99dd2650dfd4ce605180dea66f1384214850b09a14cd62858daca6671a94195420380c2080a998c64d0c8a15f2997c30d04ba0cfa996ce610eee1a8c32886a5265a050c0b382d305354cb63bb8e6100960b4c995d2671c2604623bcc8410ef14ca60218097030a068406f93279d961cf2992c80f0eb51f4e35d86450d6e193c3e9532380d64c863ae931f8fc21c0a98ec23904e939863bb82d31cc14c3611c92cea5ff4a3472f52fd905e1e3a3bbc777261a1adc97c92fd062a065c97f531b8d024c4635a882d108220fa3a8c81d0ea14c363bb8b7f261a39649338e430546494c736530d8eee4be497e86a30d4a4c3498853198c8a193c98bc48501fa11ea98ac013005e06040a253118eee4be497e82dd1cc14c0635b810502160d5a6f3c2dd05351ba637487c28eef1ddc8ed47d38a3211a423f852f1ae11b6e36d8e888f1721043e947778eee31b416e865126011dde522869b0d4a0cc418383291bce3b245bf827d05ea1ddc3bd884b10621e2c415877326220b846f0531384d20ce2988c6670d020aa40f98338a61f3b2c3ac52498eee212c924530d8352050a417c831105d4c2e386808ea613398c9338e4ca60f02e414d5305a4ce39823dec8410f794c0e065829aa6030a6c7098e60a5ff0b741ab52f986624be48ed51ef8eaa47bc13652fd8d4a4bf2965c1b52596497a97ed2f917294bee1a08e60a5f32dfc18b8c6c8ddb0ce43768776a5ef16348e252f5a5660d6a979c0a902d60512978c71310761bc271bce371361474672e85d91ccd38de12b80e524ee3a2c0f881f31bfa4ae476f4e35a3a237c270bc243048a3a1a709c0a92499384670b8e351c22052c7094e3582b2)) (q (ReplayFast.packedGroup 6 0x4aa4237886f9db2132c9d38e9c8f574aa495d8e97256a1a942378f0b1d561764177886f251e081a237c4cb053e0adc9d392a9273611ba3d0c6b706ae0b5c9294785811a04446ff45718d4a0bbc2b846db8e16023a174c08d0d461a946fc8dfb1be638d417782e88ae3176497c456f808e4d5a266c10b02f5039697080e480df4b0403740e581ca0cce9c78e6081cb03941998eed05de4eca199c4cd1de23c2c17785d90665133626593a70db61332236c03300b5039672e864d0c8a3a843c28eab0b0e4dea046c46d0f561a8c352808d028e0064109808d24ce15bc23680e5265a3b8c6f487a125364a4c71b85710bb2086471545718d461a940a3809d25020524709856f0ae2022471d8d99004a4d2a38bc80f0e2d1e862b880e5265a4bac2ec92d2811b15bc2b88089011a11b407280430d4a396c72f81f10f4249b4109821506560cbc0d991f08ae311b42b887ab8d4a0cbc158832b25521adc3d092810f5606a41ad47ab8f4211b4025928d265515c623686510c8a15c43d592671bca4ccc9ac834105951eae04c809708da039497f8e588ae311b435186510c8a1a94700832b065e0cc414e8e1724ce4a040a3927f0596052400c809d0682084c2b887aa9c2f1a94236832b01ca396c12292fb1cbd380670086a30d4a051c04e801925020524933846d00860cac197927f04260cc414e87ab00c2023c3828709107220a439c871d0342037c7214e018ade039472f8e5b03e20394733806308da496c3d0456f88da039432886450d4a0cac1978341260a0b2a236c46d1dda0394236932d0ade3a3495487df9d3e1b6e2ec8ef48adf039423693090ade064c778456f8ade11b475b80e51cc61a8c3528147015238f46f28e390dde20e4382824500c6010c047446d88da3be436d846d01ca4cb49548efd0bb23a82236c56f01ca4cb423692a90f42499c6f287df25763802705c335034138063d086a30d4a051c04e926701ca4cb40218e0100c6023c38488290e3a1eb470585d927520382705c0431df63aaa3d6c7ad1cad38060218ea71ca23c0403084710c2537a675d8e9b0bb23b1a6f2c0970132380470f4d998d461a940a380a91d3638ec71c8e868baf4da49c08e9a8adf0394996856f1dea4e7c2b785d697e71814524456f8db64aa43d092670d461a940a3801903d6027494081490ca21934322857d03d20a7416480e5265a189c8eb827906621eac5f985d90add2fce72b93291d091eae72393291cdd1e8607293908db7039499686a30d4a11b477e8e65028e00641098ea10bb23be2236c0e502564dfc99686a30ca2191435287ab24ce051c1678019013a084c236809701221b6c3d085d91cfe4a6c71546db8c8a19342c387850db51eae072932d1cd64b848e8446d81ca4cb4021846d00c2023c38488290e3a2fcc2ec8e910f5639425f9c0431cae1eac74c446d808611b47438e4700c60a8c0478e0b25b51f7e0c88e571ca21eb62ec8e468f570a8c06f47a19d0a4a6c71947859d5a15cc74346db9d0e391c1518b7c8daf1e7437745d781ca1a8c3528e6305da3a7a236c0e50d461a947338ea705db39c40a3412b8322065472a92671cd1039609580e501320bb42368e931d7111b617680e5012e39ca176c2ed02561a8c2368ef51dda176450f805f02560394176846d1dea3b9c77691db0f5a20a43d080971c9a0d947788e750086013c1d780fd08ce3bba266ce8d1dea1a8c32686450b0e3b9c2b98d9888db3a54176c12b01ca02641768e9b2552385c75c42ed8256039404880970dae0bb49548e6f08de4e6c75586a3263203f46b684671d510bb607280911bd2133409586a30c9a19142c387851c310ba619a8b8c853f4d949ba40e5853e04ac2eb82e901ca1b6c3518a2085d304ac17482ed05d23a5c02f80430bae0a7c5f992a92702023c383883b0f5604ac2368e9505d32fcc954812b08de2fcc9548de51d3e3ab474b805f0086175c14f9381011e1c2c40787df0e0e20ec3d5812b0d461a6c35282e92541175e14f85d724ee3aca749c0e51c2d175e14f8eb9053e04ac70b92a90bad1b6e0f886da9c2f191432685870d463a243c28ec68baf1a8c352934917c1174e3d383ae8ae3385c1258e88853f3a4c14f818d0ae24a3474b429f9d264aa4352829f0ba60cbc14e82bd00be010c7508efd049e023c38488290e3a49a22e9c29f1d264aa4095846f9d420bb69d38ee6853f0bb474986a5065e0af4954812b1dc6174c237829e8a27144c047446f8c8a193c242846e8ba70bb474986a5065e0af4954812b00be010c723824f1ca2023c8ed85139c4a1c1a237c6a327310bb674992a900be010c176939d011e1c1c41d87ab1d264aa495042ed9d264aa4095805f00864e74047870710761eac1768e9f08db3bd48ed8eec85db017c021808f02561a8c35293a50e16203c3ef870710761eac74992a90256017c351869b0d4a4db46f282e98a2a2f846d0851308de11b475382ed05d2175c2e9836507ce13ac40f52a18256017c7858eab23b63c02934d3391c9d476e1b2938c853f0a7c75551c78d4635b277dc47101c13a5e0c6818f1de13a5609593a69d272fcc9468e931d2939ce352832b06824a347394e9597e63b8c352832b06823a2c5f986a506560d04198928d00be010c129808f0e0a20e4739873926860682749c18f03063a0a720c24b24bd) (q (ReplayFast.packedGroup 6 0x1e1a3d6c2991fe51e1e0c682510f0e43b2385c7af0f5a0ba438590b7215a3cf48228fa7048e0184177809900460864103875d0fc21c0c035814d02a641d43e9c1071fd91c2e151870b20151eb63d787ad0f5e017c0c687d3216e42b479e90151f4e091c17780430432081c9bb87588fa7063402f804704a21f4c7ac90ed1f6a0bbc0da80910fbf4a3c10447d384a2063402f87d306470bbc0da82090eae20ec3c083228fa709440c68787a0323d340f887868f5f4334890906321f23dbc8178fc9008e091402f81b50132062c10c92e68f5b411479390511f36412c023825103e2017410c92ca8f571c3c1044787813249ea387d3250e551c2e02f804704a20a8c80e8f2120323e540f8809905de06d401182090eb220a437980508baf1f843c3457184a2011c0c693730ae2497a2e9c6bf06a915c63a288290f0511be88b81f11ec50ba686182b78546408a04ec09d02574d64043409d82561914328809d05961944152c0f305350a7e3c487ae825702743c240e590721c9204ec6a5010e0d0419540878ba63b4404385d31d91021e04392670ba6194432282c908de021c09286510c8a499c2e982c90eee1adc07283550ae2175c35186a5028e0274940929b00c61aec35c864f056e0ba4152829f0812044c1e8812b0d2a11fc0d58e4b01be1c7c407870b011e1c3c04a8e228e1f3b0c760846923322d7a2b8c5d30f0a021c3d585d324ce1a8c3528147015215c408e45d381ca021c04685d30222381c6ff85d780c64a040b381492536499c0468dfb1bde4b446f58ded048e01140c880290bae1c26960806a8e0b20ec9a645d7811a085410c926d1bf1174e04687050e1237fc08b8eef010e04949848e7501ca3adc04d8eed00c602346ff87ab030a011495485d700b6473c1db8ee51dce023c1b0846b0ba61c3a384c0e5010e02343848e071d7639fc085809b066a045c77f92671ca238fc04f80451cfe4b4c940814903421cf4414871d01c211a4780470981ca1c1495485d7010e1c2408b808701ca4aa42eb87090f5a064402287ab0d461a940a3809d00b60edc3e987df01c21c7c40787a3239e39dc73c8361075d1f7e74084691d051f4e04392810292039495485d70f5a064402280630fa6026c19a92848fa7021c07292a924ce3b046f487d31d851eb603180e52552175c04392670fbe01247274709a4ce02346fd92d51bde37cc0c88335011a499c6f7804500c64a040a492848e0b021c9338125011a1c149848dff0f56042c08b86bb0c9e11747778e3d1d1a02346ff864d0c8a016c8e783dd1dca3bcc77385830902111c2b6846b1a551c1604392670ca2191416786b701ca0d6404686bb0c9e1c147038e911d7639fc72887ab02160a8c19a8e3f022e117477f8b13088e473c77b4705810e039493386510c8a0b3c35b83590f5a1eac02d87ad0216045c092877707ba1ae432687ab239e159493382b7054a018c3ef81910d761a8c3529281028e1c140c08019011e076403c829f05463a3c7444705a4ce0adc35186a52502051c0a4809d03221c14384883910521ce438e80df05463a247368e8f1c151f7e9338e431c92061c04d8335011e1c1441c8739034e394c28c8e548f5b018c1529267056e02346fa8dfb25aa37bc1518191011e1c24414871d25de1e8604f80de81cb039404392670ca219143d082c924a51e86072808705a611be0f4833380324932072c0870d461a940a380192682021c07292670ca21914167928102ce04943bb865108de0a6a14fc333053d0ba61748e4a8f0b02346fe446f822202347038df90bb2383a072c08701ca3bb40468dff0d761a8c352846f26a2084c00c81450302042c764446f824a499c3288645059e1f7c3bb40e5810e499c3288645059e03943d581250eee1aec35186a500b61e149a88213003205140c0930102160a7c13c841908dd1e1604392670ca2191416786b70f420d5c07287ab00b604943bb926704f210643c247ab80621eaa3c2c7851da11eae35d86a30d4a4c523d0c0e5022e04943bb92670c9a1914327803300b64ae42bf848105ba09e420c87851d223c2472892591df23c04151847116b11e1614f87ad07c62cfc1518e870bb23a62237ced107c6392c1748b3e86670f8c59f42e985463a2a15bc045008e3912072c1250eee02347038e0f0bb24b846fc408781ca4aa419982b71d920adc3c28086856f039404382b705d20234703938b1c1d0ba608886510c8a494c07c82c8856f0394043808d255237e40888e9c810f0394954808d010e0adc6ff8eed1d3e3bd42ec846d1dea3adc0468dff0c9a191435b86b907ba18ac779857d1dce185496b42b78d6e021c1ac80e525521a9415b8ebb1cfe3a9c19a9388856f039404386b706b211bc15b82ef05d2193432286b90c9e473c02d836d07ba15f42b286510c9e06e436a81ed003e475407380b68dab06e40ec446f8d6e0d649548e9b1cde0cd42378eaa8ae30f6c02d446f8d464df2174c6bb0d461ae43528031005e1b5401a8e110812241448583e311fd0ade95482e8810f0394954808d0c8a193c0438dff1dda3a7c77884cb1dce39340808eef08f6119c8e3408781ca4aa40438ea705de3c2415b8f0704f10ade3d080e4810f3a5c07292a9256a4aec3d08275042a21bc3d5808708de3c2c75585d905de15c4103829d056e1d649bb8e5488df) (ReplayFast.packedGroup 6 0x481a3aec08d1c111d560468e068e8302346fd472d811a37e2393c08d1be51c960468dea8e2702346f846f3811a37fa098c08d1c19023e098808f219a4484190908f20c643e47758ee906463dbc2158ffb01ea44d2266d1ef040910ae0f8809b030606d402f8245008e02840a58e01004a38e419b86ef0de21bcc41c883b10521b4c39287410eaa1c4c39e80111c1604d495b925f040a02f40d1853b08560bc4335821b09d2207a191c0ff22690c8607d9134811f04c439383210e5a091c3ae808f208a3c9c7cd904b207a07c402e8219036a0814266876c811f0634191808f1e9a41e419a8e011fe20a648774deda67e0142191c05f048e42b479e90751f4e0bbc04c814d00460864191475d9bda03c412380610eba3f8c8228f271f3606d410c82050eb220a43798df48ebb01840788247031a0bbc3ae81b504121d6441480fb1bf9383e78c81531e211d760308fa71fda08640508153040e1c3c099432182620c84396d051216e43b402f818d05de09440da82090eba1f84396911701f641f470580f51fe5382e02f80a1029604ca190c72702620c8482590ad1e9a06346f69079066a38047f880f521dd380604c814b267e38e26f6c0fb21dd1e0636886c28ecb02649a58e388eaf20ec38980ba8e0f20743b243218e4e04c46f68e01011e3c9c81e87071fc603d482c408f836a0184123818d05de023c104875710761e0470580f506424212705c2ef031a091c1908fe89c03091c79e904520ea02640c682ef066a38047f680f521851c1e19a8187013206d403082471c721bbc379883910521d5439e8205034208540a492ce811f091c03081b505de08243ab883b0e0e063402380a10e76052c7978099011d38060a581b7836e06826f6c061048e1c9c0988ded036a03ec0788dfd10521d6410482ef20b137f63798f631fee37d604c8e389bdf10142964ded826203ec8614b5f8d9e46ea393c1310e4e03fc88b472782621c9c5af80ff21dd37a6338869096bf03e45af4de59bca05340a58f929bcb3e8c0a98fe88edb091c3b64b5f96be366607f905896bf06d41238b5f0e760284695c0ff01e63fda5afc0ff01e61eae842814b1fed1db604d833504d91cee030818d05de1eac099472781fe430a0dbc0610e7e1cec407883b0eb61c9c0db44cd8eda1d5a191d323040d04c60988323219a448483190f9205e091402f81b50e32423c04d84cd1f9208640a682050eba1f84381806b00522d667fd876b821644d2266d13520c61c64847818b00be13343b548ff88d645aa3b5c09b0ed5133601782150dc601fc28384cc8ed706d4122804725cd1c66088913486470c8c82890b721da407402f82ef04a206d43b5432386461c6447f904b20323ebc04a890520f20cd40a6818d0e164c9c0d048ff848e01840da88ff20163e540c682ef012a0864104875d0fc21c0c3969023022240340a6806b000204ca47fc1b500c2091c0c882a316b22d7c7cd8219040a23fc3ac4b5f854606440da8061048e0bbc05182090eae1d7441d87e10f021cb49b98133066a3e8c842815305323fa25acc745036a018412382ef0ed70824395c7590e3b20a438e870a8e33091c8569045202a3e9c030818d05de028c10c82070eba1f843968133029a054c83a81051fd90c8e191872b209640640c6802f048e1c2c38c88390e721dac482907901360cd40d081490dc6085413681f300b60f748854905822243ba395c72b20161d14482809b207924161518191036a091c3a2903d066a241447fc82911fe4162482c0610e7a1d640d082050292085437148ff808e1c743d0886f82163f8a3a2c11120b11cae0da8061008e091c0c682ef04121d643ab882910761c743a2873b0f021cac04d886f0546497c133937290df408c088900c8e57063438590230222403419a81a10296042c7ee470b831a011c1519338864742b48229015031a0c8c04d907502264374385809b20ea405405182ef00c2091c103872b04c205249a7811105d11c2e05180450eb220a438e80e1099311a486f4323a02a01140c690ad05de091c19181490e561d643ab882910761c743c0933905d204441909074864740540518045031a0bbc03081330e521c9c414883b0e3a1cec99c82e90222382c83a41318e160c8c866912120c643e47b7902f226a13243908099036a017c12280471c721bbc41c81308993026412284c9211e1c140a587208e0b028c0c5805f008e04d438287268993028c0c58099036a017c12284c9040a1d6441486f31c721c8614c8ffa8993026402f821525663fec01c8e3900f61bbc0a488390e4a04d2191c70b064642dc8568f3d208a405403082ef031a028c26482e90e4204cc0a4809900860184123928f0e5701841038215259d1c86051818d01320bbc03082470e521c9c39588291076203c38a873b0eb608241038003042a1c8483a833503421e1e0a5878385323fb2390c039256601ec7f6871f829202ea264c18d0132010c1778061048e4ce438c871f0e3a20e440788290dde13243ad8783040e09749b944c98086018439087e10eba1324104432384a20c8c17482a320164074790901900be063417781b504121d643ab882910761bcc3c08787201a0c8619a83208f0f026408387868f5f02847ee47879c723f72191c25106463c9c828900b013207c40c8927a8647094402f818d0646)))) (q (q (ReplayFast.packedGroup 6 0x26401c82a7256605c410a826d06621bde0468dee854f0a9c01c81b504863fdc30ac0a11bea009437786f125ca49c410282150e3e01ea153c039036a090c1a18107022a18543a1926b25921bdc10282a7042a388a30ac1b50486077c14e80590dde4b9470c820880b302646fa805920060f0480042a7813237d402880271ffd09968c8856d230d0986153809504c23e8c788809502223efa130c2a7055e090c1308f2f0c2a207496282650e961e2430690a28c2b4ae4850856d2131098604786150eaa00e4724821504c24acc03d807f02ea101420086c31ec60d247ba8f19022a3e142318447186539261578615011206d412182050eb23b2c7248f629bdf01f46f781b09c93041c78c80a101f604547908f8501c211a47c34615820a1852264c40500fd0a9e15781b504860a9c2648fa3043208149a987031c72390e14c90849c733e8c6f28e431fd113260da8047048601842648f11043208149a987031c8e03c471c4e479e22383c7218f188993044407c8fbf043206d4023824309920812722c02902a601aa264d2c90991390e014806a854f0a9c7218f2f02164212721c105020e3d8a153c2af054e390c797426f848609bc1024e43805e380c0da80470486018410a820526a64c2c0c5900d01fe421271fc02f00c20cc42668e05842a380e371836380fe141c0bd42a7855e023c30a8f631e3202847028e03036a011c1218061062a0d0c71f8215042e00e403d807f029205d407d81151e423e1416682a7054210047ba8463005a111c05e8c330e220cec94b86d30f1a4b1429d836310413906172929e9c7f06d4023824300c208149a980fb1c733c840c5930a8c2b38e408886149c7b47a42ab4615842a1b8c089802f00fe05d47fb86151c76455471e84012282118c1e28447192138f620c8a408c2b185471dd2b922b138e615781b5048608143ac8ecb02223fdc05080f92046044c0c580e122aa11ac8a546158c2a456a3c3d0050ada4002264c24300c2408c0c5934c855f0abc83a84c91e7a026c12190c30f061e1c021818300c21ea401280a11c6b1c4405d47878f0e430a719c0a303061bfc37d87011d96039439f80df0266068414e82e525c52106931806a8edf499402c426d8486018413684cd0ede000c4204e2b8306052c0128dec9c47100403f4e1f840a4eb40284e1985ca0ca2418c06b26420812264d0c30136060c121806101fe045c80a90dd008a028c95f8ecb09910abe1578fa7043202547008f3d0046430c07d8107022a40547f690dd0316028c0a9806b10621bfc38a8ecb1c1702f424580e08fa70a741598dfb20290ad635a879506750abe0478e0b0fa620fc7f690c300720a7474882b3056a0abc08890151e7a026401281f71bf643848f686f500a60edc08a90dd078e434c70b856108020e8270bc36b06d21962708c039047e101c03f4e0d80a249e46fd4e0b811e430c1a18329052a0c123e9d0c31c023cf404c87d30142009407d811500a2405486e86ef03164ac4264c4c901c138260128e078142210a700c1112185212e36286989093054c3a3484781fe4062422c42506e61122421d34b00a1210693280508e8f028439d42cd9bfa1d1c8f68dfa858b0b1432582cc907f041c861483b83264a3a266c243099901be02e806e800b01240024839819e475239dc24d0e7520c602e933c8f4306143d04829830a4e5a413c18526dd1c3602e870c903b092c966405580860152028c04300a1015e021805680a7010c0294059808601622efc69d0bbd177634e85dc8bb71a742ed44d38d3e134a267c69f099d155632e85548aaf19742ab413380be04ca0efc04703bd01ce02e8072840b0184102413580be04d21d8c049076101ae02e806a87d3018c1f443af80920eba1dac04907690ece02483b283cb011c0f241e1808e0782070c04501c1038e02280e281bf011406f43e780c60f9a036c05d00d901c602e8070889f197c227444d8cbe1132225c65f08950826030820887d7018c1f546818cb61a02179c6a105e5135634f84d489a31a7c26848138d3e46da17cc6a105f10bde35082f685eb1a8417a46858cb61a12224c65f0891081e0308206902346a48d34809861a465a2acc65d0ab1154632e85508aa719742a947c990621f223b9c8310ee51d3e418874e8feb20c43fa47ef9082209a3d9c8410f651d8642087608e63210439846d990521b6238ac8290e291ea641c93828da720e4369479790721ea23cac7970f291df63cb877c8ed31e5c3b447538f2e1d4a39bc7970e6d1fb63f787ec8fb31fbc3ec47c38fde1f0a3dcc7ef0f711cd63f7873486cf20741b34803903a2022400c81d10011ede40e87b68fef20743fb47fd9096200a3f1c84b0ff91e263c488128fc31e243f147cf8f121f3a189c7e10625203e3f088108f9b203c3e6473f901e1cfa3cdc83b0f351ad642486b4907b211c35a4827907e1ad2412c83d0d69208e42286b48f33210c35a4643904e190a3bfc8250c851b86411864286cf1e641b343138efe0c4a008c6e100211b7636e80108db31b6400846d38da600426f6c097008637b26ffc2ef031a093418f4dfd808e39026fdc0a3008a4a726fcc1831c1537ce34f93369be3141491941c58ce207126f5c6c524090c0e352830289b31a8c26c44db8d46136a26bc6a309ad0c06352830089bb1a8c26e476d8cde) (q (ReplayFast.packedGroup 6 0x16410a80cb0dc51c5e01782af004238ec0f9805b07ba4562387c0f320450166023809b00c2060c12281b525cd008602c8021216e43b438b870e8ecb024c37886f50dfa1cfc03681a109ca4732387c2991f6a414483e814d01263fcc01490b70496060c050805f008e1c3a38bd0ed20a23ed40888f590e2e041c7f947178496054c05080230122017c02380fb022a4074894818b0e2e4afa3aac55b0cb11c4638880ba8e2f499438a8ecb1c16014a30fc023012220c2047c1530142008c04888428043016404782af048a187c04d802120963e6c0da8219040a1d649328755048a412c7cd81b510de026c0ac80290ec9008601087171f5e008c0a68ea31d4a07c40c1809b1bda014419b86ef0de21bd407286fd24e21cfc035806d0346088c27586b50efa1e1c7f880f52032028c413919d02651e1e05080ba8e2f09140da871700461eb238bce271c5210ac14c8f92804300847a6884700423ebc0a68f4d0216045c7f8910908da077e05181831ca900860da82450e2e07cc3c3802103be391c40e80290216478480241df848a06d40f987870002060c04d8df503be39223c3c7ad1c951c5e38b8e390f0e391e7888f21005203d478c4e398e2e06d412287ad1e22207607f8f948e2f06d412287171bea1e1e085802123c238e410c80290f0e207271ccf93005a493c7e64df58146060c04d8f1103bf08640a682050c2a0b940ef4717814606d402f8197048a011c3d68f11021637947c9846d249e0f6c7e68fd31f9e111c38b47ad813605343b2c2191061187e157824500b2187c8258f9b207a06d410c8095040a1d6493281110eab3c9c0f8874b8046014230fc2af00b211bc7d7907902223d340f880950c3e03ec80c461f80460144378927101460d0c0838ff08687054c05d42afa08a0abc8564059811e38e43aa8059216e41448768f59008e092c02f834320fa060c04b861f0eca407407a8ff301421d2a3b2c05f0306028c04b82991fe61d2e0a5870f8f5238d236ec21525cd187e01287ac86874144876824b036a0d0c07d901d0316028c01c8def02921854172912b064e449c8968471053a15cc070927d03c9133607091ed0db90a9e02b876f0ddd09be311861f0d85016671c8059215a3d3413782991fe109be82580a1004a09bc83c814b0ec909be825809900be091402380fb0e1e406202cce39011e39440da805903e23c9c23782a7053209ba11fc23f0d850b360bb840300f909be1218f271e32052c0c180a10c2a0b9404d803904de3c841598e4684df090c0a5818301421854172809b0072077c102821504ba01fc0d084010e7a3dd438a802d0175077e3ac8e4d1d960a746fd40599ca238e4047831500b2077a130d2dd104901661308e51059a0a6404d819700721d2c26681b500b2207413783d90d1e159c30885ce8e9700e40cb8e59099a1d2a38fc01d074109867288e3904c23c9c81e810701f604547f1900b00b200e40128df5013e0854378807b24e21c7a72dc1bf03b1077e79381df042f0a647f141df836a090c0128df50dde1bc494b92e524e200e40ef92c5040a08243358215042e09f403d82f502921dec05d8773013e0aaa72ccf051e0610ac8024e399c7242dc82890ed008e06d402f811120fa042c08b8ff32252052c050924f224a00b42238717224d38e60178e392096044483c81830216045c07f8ff1221240640a580a11caa016a72bc51908d2068c99380e09cab0f4487f91031c7f00b4223846b017a0384388d2b10e2138e61218e51036a38e4088903d0216045c07f8fe31c7e41b4805809f040a06143ac8ecb01c211ac8354e399ca206d40238061005e012c23782cd03e6493c02d810b022e0f748029191230246240a58e389ca7111c01687169ca30abc8224e418f524a2a71fc02f099938ee017846f0136065c15781b5011e38fc26681b5048608143ac875b25be4aac7fb81df1c8237e2166c08f055e11bc14c809b0306065c0da82431c763c64166814b0142185417280391c8f39347234e4f81c24d5409a4e4d83061d6c39f92e3034138ee0cb81b5048600bc71d8e47840a133610a84cc9c77026c0c180470486018494742cd853a0acc1668f209c7300b422380a10e2f0d7c05e87170db913361b1807a88df0abc0da8243011e0984266846f1f46421410c8095040a4d4c38182991c7111be0f981f1036a38ec082829908dd38ee1218e3b1f7e3fdc10c809502a600a44184e3b848638ec10293530e06391c04a8e4b9e22392695c8fd69c8f04447234e3b8432044478844cd83e607c41538f2f25724282153c2a703e638ec23742a7820e0d0c0f881b50486044407d87551e323c8401c80a1031637bc0a4861505ca4ba2136c2850609098615781b504860184047831504c2026413682a71cf639f47d1821900460814266826f26a61c0c386806b0bda13cc0ab82b49c87041c7df4e1f80a2008c7df476f836a4a5c97281df1c820822153c26d04c2026415781b504860a9c0838fbf0432008c70f474b813206d4121881d040a09bc3ac85950edd0a9e1368261055e0a9c04c80470486018407d811500b208647c98f950e1f37d40c5925680b306d412182050eb2499402c42a7836a090c7df8ff7043237d49d6820484db09b472182a68c2b04cc3878208854f09b41308039055e06d412186151fd109b613082af011e) (ReplayFast.packedGroup 6 0x423c38280f51ff51c1605080250296210a2b8c24b00c2011c9598ffb004a4aba1a6d3951c510c9e4248ff6811f092c0da808f205e0bbc714820902921d64932805100460c9a047c207049606d412b927b05463ba4775808f211e0d347e48023029a0abc028861f0e0a0c3410f8764869b023c125820724f60a8c89a8177a61a08e401c807f0a0e4bb2047c24b040e49ec151913502ee0adc7e4808f0e410ade046930d047200e40ba827b00fe17e44374177866205dc8178e290ae2052415b834b201a0abc193d30d1f2905de198824b24f60a8c89a834b069a423c7158ffb055e3f2411c808d006e01ec03f814902ee37b43618027080e45a202cc00b004201641938f270e322d6412581b500c2011c3ef86dc96b3061447fc74520791f7e1a09058864f092c0da83270fbe0ace7908f6301ea0acc78c82e504121d6c9558df901f63cba3efc7df1ec520ee3d081071c1d1f7e1a087de8c531b0c31482788fbf062c12581b500c2011c36e4327864e1f7c41d80ff11fe2d640c1908496b3092c0da8061008e42145ac873903420cc436ec6dd04e92d6603087a891ff03fc695483b8fbe06d4125883b1a5623fc12581b500c2011c3d4934d0e724b24104820505ca08545ac8275254a4032695c14d210920ee0328341021609d46f28215040a4d4c381806b005200ac9278ffe8fbf04441a2824b036a041413a8215040a4d4c3818e451fed1dae0a981051fed0c9e12581b50fbe20ec3b58fa3030603cc6f28f93014218541728fbf05670d0415983268ed7092c0da8061008e03fc84281830ed64c2c36d814926a61cfc0d0935d040920ee12581b5008e34ac7ca8fbf00c20d0413a8215040a20ec7ea4d2b91fe1c5c6959023049606d4051861505ca2d661258061008e4afc7658dfb053a2d648424d2b91fe092c0da804702921daa5acd287064d23fe0c1818b20191f7e07c87df02921e8408890228f430d1412581b50316028c30a82e5064e0a743d08dfa8fbf0444811824b036a011c0c5876b1f7d1e8638d827525920854102476b80c21b743714059801601648318f270e321d1481e81870496018402382a306463f8c94c87a08e33366480543238216416202cc00b049606d4030804700b21c640db872b0fbe2d64191876b205e028c0db8ffb226a00a408b8e3522e64ac447f4b59836a21242b78d2a8e57019412581b5029a3794797908f05de08243ac8ecb0e1603cc8064719836a37fc38c8f6f109215bc5ac47198e3206d4424856f0e5537fe032824b036a054c41f8f6f1c1e0bbc10487591d961c2c0788f20907f1c6412581b505de08243ac8ecb0e161cae07c81051fb90166005824b036a018402380590e5606dc3ef800b036a20fc0058dff064637fc3b58dff205e092c0da9135014600bc0db811722e638043ac8ecb11ff23fc0704e019c0a08126ffc1b50e7615bc0508d2b9a563f7408590228e57016400581b50e563dbc39d856f01422d6679080f11e311cae02c800b036a1cac41fcfc90e7615bc0508f9501e63e4a395c0590016044439581710f0744d40da873b01423fda02cc0210016092c0da8061008e1e0c0db80590fbf3dbc3e9c2ef0fbd016612581b500b21f4c0a4802f00fa09e420c805a8fa706d412581490dc60854102875b26c606dc19887d3211e052c5ac47d384964de23c1c1490016092c0da8061008e1cac7b782ef031a1f7a395c00b049606d43958fc905de08243ac8ecb0e1603e47ca472b849606d43718215040a1d6476580f9022244d43859022840f06340c5902e80b301647e441b7831a060c84740599bca0bbc07982090e563e52005d0ad040e008482280591e7a1e0c7d3800b036e41d43e98183107e0244011804300be09d410a87088fa70d0486141b7804242b402c87831f4e06dc00546ff8c52188436141b7836e081e12790e2836f411479e883f01220d140118275042a01ac37f86fb1d964b9410382e5064e1f4c861400b80b23cf43c18fa70122008c85690450042433412682ef1c02002c37d806b042a37fc83a81b7066209d26ffc0591e7a42b4866824d0f063e9c0488e010046411400586fb00d6085471c8fed031a010c02f802104ea1b6c9b18dfe9c0341143c18fa7107f05340a99075107e3fb26ffc331069637fc07882e88f073a440108783068f4c3401c83468f0738048569045219a382c82290ad219a380486187831c7302840058e349c53002c37780511c170004001873a80170bbc12680e525ca382c00582089c4f0d147134e0b85de06340994e0182924c340104059a08a016470090751c16430a713c32b065a0a2c1824e0b9f4e024c0a681830216045c07f8fed21ba40540508e5721bd37d609992610e5101660109045215a380483a90c300b21c5c866486f8c521b0a418c02f261a0d1e11c931d04ee01fc1a3881d8bf247220dbc183036d1eb61af83ae8e2f0d0498e405985de09340c1810b1fda02840a58df90c2a1ca400192608043008402c911688df029c077405980420164877442b9c2e0e8a157c023029a37b202cc02120b20abc0da824500b208641029353012a0184023846f03064c2a02cc02120b200847df846f055e008402c8f63030610ac0f880370136018412280470e2e01fc2009141004e4aba38bc1b500c2091402386dc88573b34767842b1fed016638b846f055e))) (q (ReplayFast.packedGroup 6 0x941a0935f21420a9c1e190988267385c1cf40bb80b2004404b800b036a022404580210176423c0d28fe881770044046800b036a0164044808b004202ec0fa8133226a3fdc0d2c2ef01424c340a48614826704cc05081a506ce45d20d2c1b5272a1cea099c367200902ee02c8011010a022c005802101763fdc0508025026644d2047c175011e06461a886c2826706d402382ef04121d6493292df0db2015c96283a9229502ee1a582b6811f05d4314401180b200840088f270646023c7cd809311fd023e3a282ae802301640058021011e004405d81331e22024c7978f6301ea20ec79041338216041409941278a0a05f205dc011024e042c768883080e708f42644011836a022c05d80111c1e3c440498f2f0f420aca008c01100e604ce7df8093210901ce00880f91f7e1dac3d09022802306d4044808b008e0d0407f811104f209d46f2821f0c22085405082050c2a1d643af935305ca1c5476592df0f1204cc00880931f2a37ec0ee860d1fb1004638180851f4600a403980bd00220dc4927909482674a7c6fe40bb8176049e38b8f62817706d4044808b005e02ec38b908500b60edc1ed812707ba104c8ab8ff7042a09e4050814b040a0cc43ac875b257a4aac39f8135034a142c28c918704ca0eca093c02f1c0502ee08880bb02921e8407c902281770d1401781b1081a01f2047c0bb011e002c02c808b0266049c7b14133821644d42b7870e8177002c02c808f03223d8c04580b901761cac0a480f302650646045810b024f03d40c840bb907e077c7b1408f801606d402c808b011e02ec0938782855f00bc986823906c5087e7f480931f25049e0da8085008e03fc08b81271ff645cc050924f22d2394c8b54127836a15bc3d7873a81773dbc3a38f18811f06d410f808f05de08243ac8ecb0e1602ec09380ff0f55087e0a48dff03be04cc07c8f62826706d4099819083bf03ec0888191836a3dbc79082ef0e164c3c10441339f7e1b8c10a82050eb244d438e9022824f3c640a58f2e817740340a58fdc811f3fec0a5908e80b3002c0108059011e049c87780bb03ea0abc88540bb8682412c05d8ff101ea40640c580a30e2e3ebc01180511c1a1bbc14e80e5032238640994191829a041c83c41778a16068a05dd04b0142009402886f124e202ec1a18fae8177009402886f124e2412c05093950175049e02c90ef00b243e4005808f004205dc0fa910b05323a9c1b38faf2096063412880471fe202840a981910e1640648258ea706ce3ebc7f8815300be03ec83c81df042a049c0a980a1004649ca0efc0230e110646011871082ef412c87c818d04a20f8480c81771f5e008c0ef8e070321077e0a9819082ef43e4128904b031a0f8480c8177032303d47f84177a72a3822047c059209600847a6808f21de0d0407f810b02ee09d480c8ff11f5e044410a802902a641e4719806a82ef042c7f8811120f2052c07f9019005e016c08b81df2211023e02c8f4d001643e4877904b0216023c7f88faf014200a40a987570e361c2c423408f82163fc4050818d005e03fc088805b2032045c83c91090296395202cc00b00420164047817703223e6c10f81f520de4164157c34126bd087e01180510dde416412583410edd06460bb871720b105de0bb8e27031e060c84f4177849606d40238177032207d410f8fbf22b24d7c1a29085029a187c10a9360843f0d0403086dc832305dc17881b5049615c4102819104120c5435082eb1c3e1bd439f86f10dfa095c7df908500460abc10f814d034601b42758ecd23990bc60bb819104960d143b786ef1c3d06460da824b0ae2081410a834104e905de0468346811f023c8318177030e064481e8217a01603ec82c417780b2023c010800b02ee418c1789059053240f410b81f520de3e6c12581b500c2011c7f181590c3e0854941812685e3418c82c829920b23f8c190824b00c2011c151809f0dbd085e7cd8023049606d42b883e100a2082480586ef252e37f418b905901f640f46f68159042d05de831808d02ee061c81e831d03ea41bc1789058863b061c81e831d0dde0144012930d02e23f8a18ec24b036a4a5c9728dfd063a08220bbc34d02ee41621a6d059011a0d340fa82f120dd0d36831824b07c20c8607d900a840f014c0dbd33b00d9023e047818d036e0c84103408f80b2002c04781f5049606d40108427069a45d489a8fc90c4a423c390814d0046028429d833124e918961a587210a77054c30f821526b50d361a6800a864f14ec07d83271f7d14ee7ca88491fb9109e046834d22ea44d41b3d30d047200e403f850725da0bc69868039047201fc283834b04f617e4178434d849606d403080470fa50bc631286c2825f03d4842412783420cc49ad408f80b2002c12581b500c2011c010808f01ba0d340c681b71dd23bac3218fc90046014437786f1252e4b9437e92711bfa4b14104866b05e2049c09780f100da1b4c7fd83ed06ba14ec05e8441084e0dc4370916906ce01041d2856d0ac245d2321c18d1dd63ba40db824b036a0184023823925663fec050802500a21bbc378929725ca1b4c9388dfd258a082429d866b05e2049c05e84270c861bac155434d8016016412581b500c2011c1a6857104120bbc7e4870580464aba2b8c24b00c2011c947434d8042002c02c808f069a44d41a682390ae2) (q (ReplayFast.packedGroup 6 0x8ba751c4b70e1d3a8601d80829d3f45247b583bd22a53a7679a90bf077a430274dc4c30b953a663fd875303f13a5e85490c30bb2432a74ac7f510313a4e3378e918d921a4a747c6c909761a52746d01b21660a8c8884e898bb242ea743c5b70ac93a1605c844a9d0719bc3494e818cae0a6a73fc8ff0a3d39f62558e389cf706bc1ad4e79835e0d5a3bfc77f1cef1f0c2244e7589de3982739c5f70d8539c61f1919a9cdf3f947ef814d1f1d39b625a845a9cd7199c8e24e698cea1202732c4fd09421892731c60f101e4c2a730c2f10f31397632d8e5c9cbf14d42a94e5da62239662d686809caf0f8c2674e55884a112a729c3e30bbd394641186e70c2d393641187f70aa1392e40185dc9c4f208c373861a9c3f387c7134e498cce392270fce1f1fce054c7cf4e279c4e40ea724c2ab0d061bac41b4e478f8620d48d54261825a098417a4e458046014c99d870c9c8706a41ab4e3b8dd2112a71cc6710d2938ce373882287a70f4c3cc47198e321122715c7f30fde18e42a94e29906e1a02713cfe102b23e6270fc14b029a3e4270cc1c103d5383e40d81b903d219dc13a834505060a6c07882c893cf00ec03f447f940e27cc1ba89e6839303ac216847e838f071c0e486589c1b0d942b983b49c170bfc09f4e098462083a703c5a50b3e3312702c5eb1075380e2c985990b1a32f2700c535238937fe2ac8dfda3861a026fdc30d0675132621a84c89bf31404250842d2439379629a85569b3301042154d2b8cb62d668d5830d2621272e18682632399241630c87cf8dce20ca37cc49f0f9e1be247fc7ed107902f61e3844700a64bc405e486f8bea0ad2309c0450c252126020801e908f150c421c6770cb120fe05680ee81c7061494c80e2856713cc188806907f60acc0b24831864a0a2c18047d38a0e01e40c046ad8c961ab491447af898247d23d5c1af09fa14ba356c7ab0ce619c4330864b0f06034c3d787d3060e0c2c184891511ce245c465827d0846074c458891d0b221ab23e9c90f061e2e6a3d7c7af06220c2c53b86710f560b84069864b0d921ebc18587d3179a1e0c05c86b30d62074c418835b0212042c2c488430fbe2fc441f87c0908719c45ec483181721ac4139884313962f442c888311075210e35986b10fbe2ff44e98bf10f82168c41fc7f7107714cc2a948318d661fe43e18bd90fbf108c244844a8fa719cc3d7830b05c24ebc36487d28f5f1b2417086730f5e1f4e19783568f5f192c3c182e10f5604240858589121e192c069878312be192c3c186730ce219844b583090846238c47c81d304fa2624356c6b10d5a1aac299926e8f5719bc32587ab06161e0c4c747ab8cde2fd23d0c2e106ad1e0e17093028edf1b24361476b89fa1b0a3b2c4fd08b51d5e33985bf0e8f1b143494745886a136a39dc0a9027d1cce32592288e5710bc22d47218fea201a1d3c6c50d850e761ce8017074d1c7641186e70c391c663e1883c8e2f1b1c361471589c2147a387c4f7085e1172193c5e5064d09b609d826c8e171ef43f985510c7a1122384c42f08c11c0e2e085648def13e403c86e3827605fa370c0eb0cf2121236fc3910dbb10b422f46d98722118a321c8231006177a314c6530aca01041b4839e8c4b10b422e461f8cf203ac16446158d961b0a2ebc4fb099115c639a883c8a771f9c28e44c98276136a213c39123fd0f863e188350d050f4e3df844a87671b3436143a98bda0fda1d2c5410a7e007a191c4ed06450dc624b844b017206040cb8522859b138c1664367a5fa0cea1b1c82f23550d36131822a8697043c0bd4347a62219fa1a1c7b70fad0d061428300866b018c02e83f6864f018c03082ea8647017c02e8321861e06740b1431f9be60c763ea82f1905e1a0a175c5350bbd0ba636786c2859b109426a42b785fe0cba159c7b70e650abe03187a8854f00ec03e405587621b5c02a4247848e0cd498585d7063d099604a83ef005601ba11ec5010301087e01383bd07621b5c0294217805e01f20efc43509ad0696056813e83231804204412f81660a1409f410ba3ce47d40d840bb806a4762047c56107420e941e984f708b9022621a84f509ad01660548167027d00860ec82870535004628286c28017008402c800b00223d3404b809120f23ebc753930d007201ce039808e8023002c02c8089002241e40498faf0176042c87740bba0f2412c7f880a1029643bc01780ff00b6406408b8e5522110046482800b80b20224045800b004200440468097012202ec81e8f9b025e3f8c01b817100e60b340c88dee825f0694012812f068a1dbc83586ef00ae0edc1e183bd078241bc834906d0c4e1004295841e834b02340fa906f06ce4162097d063042e0a8c04f8dfd24fa037a05dc0590022024404b808b0016008405d8fa31c8604bc7e48345034a07d49af8fd6834b3e4c0978fc9068a00943b786ef00ae3efc1a2935f1fae0f2c08a8fd2825f06d417782090eb23b2c38583268177016400880970016008405d81a5025e077c38b908483bf00dc1a281710ded069604681f503be08e4959412f817601640088097001606d404581a5211e0bbc10487591d961c2c097900c834b06d49598215040a1d6496f8dfd01e2041c1749134817701640088097011a002c01080bb034a07d471381dfa1420d9c84241a5812e022c7138fe9210a) (ReplayFast.packedGroup 6 0x169476652d58cd619742c6931aa5a706bc29752d18bce197c966d2cd0f314b3e24684971add4b062f292c0a59b1fd480a52cb85160c9418152c5a58a17cc2f88aa8a58b2b942fa8d0ca58317a42f38aa4a57746fc11652b780d220f43dc83f8a56b4ad495b893d09d6254a95bc4ed09e6336295ac4ef09d213c44a152af807201f2954c95d09e6338a952cc1509e62452950c19d05694a7e2f3929d8bca307294dc5e70bca344294cc5e70bca251294bc6750af9258e2468962a51f1a7429a85e5251747a42a9528781e2120a941c5b10b3228ba93fc6651b0d49ee0968932a4ef031c00f52758b3e168466652738936124c6b8526f862e45f2885c665221549ae3c5853aa3c317ac8f05269892e0dc43425267892e1a12931c5af0c2d4986333931aa4bf10dc00f525ba68e1a0a175c5e505d5496607590cca4af199c34043718a0e20b441a87bd0fda0dc2926c67508f5490e34e85390cc620848f750f9889a18be3e187f88c5b43e4316862f0bbe3b9426a50f9904a190c90590f8a46710e400f522d892e1264659521d8b5619fa906c38f1d0d481e1b78564a40b0b248ffc0ad028147d62468e60a3e31fb429151ef905a1a028f0c59f23bf1fbc4168684a3af16d429e91d6a3b720148ecc8170c2d475e337857c9913124424d8c88a3ab007c14991d1887219628e7c425059a483422447e5a4161f928e3d20b05990f861f0844ea36f125c2274005800a04828d6c5e51c011fa629187e90d0946a63028d588aeb0eac2ba51a786ee47f28cbc8352359462624a8489193d45f61b391aa8c871a74321516b833a23fa8b4c5eb0d69456e2f18dcca297125424b8ccca2930ddc6f2512d905a19fa892c65d224944ae0ce8160a253123c6964ca3892a125c2448ca2a24f178c2f28daaa24b1a742f285350c8544866ee85eb1b91442e2488e609dd71a947754ead89e63ab2047c041011d42b61e590ac8e5f16343975095812e068a159c5f50565072625381c8a02b179484a44758cca11d27cac30b20293e4e7c98f949d9b17947664e078b1a381a19ac5ed066939b627e8e6ca1e713ec879501989ee40627e7c0291f9d3c2e3668f0a9bcb17946f24e8f85c63a3a755c5e31d5538162c58e048fbf13a43ef44c989f61322386c0910e19442636391de9ccf017c0318e669cfb1b1c73e510781963b0a881c02f00b543fe29c85de800715cc00150f98c7a1352879c13b09b10d6617f8358a03304ec80c50efa37e08aa876c28b058d438e332867e863b199418e919aa1bf128c22d50dd896a10bc3b250d38ec208aa866c4b1090542ee2c885f3107542b61e090d883db06e40f650a38c3a1f3c34250a18cae0b2a414c09f004a20a493c8052a13f0a14181400588de048a001c00300093ba60da8ee8a0fb138c83e5099a2b2459c2ec90f4a12b0de46f2508fa11e42542f685eb1a1942568478dc70be23462847c5e30bce17946875085957617bc6ad4475891a108c23a507d89e213bc4a0507989fa117283ac6690cca376a81dc5a1207541be2d085950b56370a835ccc90c0a333a831c67720a314f42be504ba096164c2d689eaa09727bc2cb8cc6a08b0c1411891f8a07b40ec65f85ad13d140ee2d785ab146940be1bc837713c9408e2c585a10b3e331a701ccbf1c0632e280ec8cf11b20de4468501b8376076280cc42f09b540562739242a01b151400f500b860a0cba802c1c10419400e36282e10d2540062808fff8d963e1a7fdc5f10aa11cbe33185330e5e1a027fbc5f123893fce28381809fe3140c2304fed82d201f27f4c4e3084a11227f2c82d09c610947f248ff91fe148a7f3c40304dd3f963de84489fc30cfc29187ed0f253f7e76580e09fbb45948ab85d921e5149629485250d853f660c9847101c13f5e131830d067d3f56129824b220d3f3e0ac809300d93f361f7806c9f930a8c4134fb590661a127d3c11503013e8e100919c9f3f3e7c7b083c7227d3e7e1e083b91ebd3e6633286829ee706742914245813207c412287a90c261bbc0008050878b0efc1e28f729f2b3e548be83cb22fd3e561e383c923153e4e1de83c30782460a7c8c24b2589072633c81c89f1f3e041dc8f789f0f17ec3614f8589c639527b7c7a3257a47b495f800901c13d6629a85e50aa53d36329864709013cbe29985508b0b1b3477145818b0a191c2c04f218a061892128c3c122a1038e151825101c50f9e282931e80ab0d941f3400f89ee1b0a001c00f0006015278cc5f70ac90dfe013805306fe1e6c3784f118be61562785c27306b50b6633982d91d213c262ff86c29e0f108c2244f0584d20cfa10fc35f043d3c0e0f8911a9e0313ec09d817a9dff08c413a4efd89f61b0a0f0c53d0b05001600281e0831b062c0c6922c9df70a2c1814ef989f6060277bc35f07720eba77ac965092225e2778c017003a469422f4eed838607a2775c07b239201fa774c24b03c9077e27c81de9dcf062c051814b1c9d3b9640187d68e5f20b43f9855082c71cbc0b14ee38d4a1b0a76cc42d1da319e432c4ec18be23b02767c43107413b361bb8ec78a6a1542761c2d324493b061ba85a50aa13aee2f584e9092a16841bb870a9d5b0c447564e878a7a3a1a75cc3f51d6f1ee43fc4ead8bea01a441187b707f53aae30285390bb53aa6300807904810e561c28395003d3a962f9830d04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2a849d886d12762188c903c2850bfa47e409b81d727d615941c491ca95434f7c5508d4915424fbc9188dbd15c6316418693ec95434f7c66c9231275250949ef8cd927522a846d08425272e3474667941d27fe132c9134aa1a40e16249ef8cd924624ea49338aa119fe36946278caf15b20dcc24d830d27e20d1a933c65f240e16249ef8cd924624e5ca149401184e348c557830d24cd50a632f8cd5283e499aa13c12523f1481e9ef8cd924624ea49039425a7f235945608c97186e196c24d8b592847441c5a852078cbe4f7c66c92312752481c5508da5189e32bc56c849b27fb2d648838b66a40f4f7c918828503ae47e4a1185f7024a33649d4939727fa1254a0e8c27155e0c349f592072629508e555865f050a47e40928cd9275250946d28c4f195e2b64a118da2a84b2aac32f93fd283a309c6918d21155e508e2d58263061a1c729fec65f283e4ff4643542185aa4892268d20b09a1507e609830d15354ff69fe8825241634d2a0ec4250cbe0fb41b98495089232d43e1939707c620f4636830d15ed506e627830d15b1489e1b98495244e3fa29fed3fd199d0b8e26182e323cd506601d817ea82f0b6c34b54159a6a313aa09c32d060520561318618869704541a547e38fc62052a08c4ef1a09503e3028db2a81b342469a8d92a8171a746f0540986e647f2a03c69d0fdd501629e9296a74f04949d347038bee1c0aa01c5c10bee47e4972829105260e52980c6371cc147d633291f499b34c0466c5401884a0f8c9ffc49506e611241fa87b70f814ff624a837326294fee1b98fe8a403480434153f9a7f217d42f38abaa7f3337c2f48a9c9027109440953f780fe05fa9fac2cd1a460f8c6f053f3953616645784d35884a46e2603cc0706e6306266cccd909d6138466b4cd999b2139469a53f18c6e1c62933d30127524e5c93348438a7a210a933c7ef27da20b493353a98d3a4ea29f6d301196e364c9f6849926294ed651685b1196d2a869da85e70bd22a829f7d3ef0bce17a455153ef9a0617d456f53ed9a120dcc65b53eb8a8214fc9e85085a10a178c2f48abca7d3199c3318b48a7cf097c38e53e59a92126c64b53e384be089a5b7cb6f092a2cb26c8c4e909c636428e7c25d067146de5a28499164d328e6f085e915f932362118718991332346518c8927c535d627491b6996b138c8e74c9ba7960c02646cc8d193632d2693c4e11a7532366938d470926323264dc48d0932326a65accb5091635d29f1cd31091e32529f0c6670cc62df29efd3d907360e2c0e793d0a7bb196c73044d389c214743f284d2a7b71af42b253d98a0a03349ebc46108624f5621991caa7a74f2c18153d1a7964f3e00f813726e94f3656b8df315954f2e1488293003d4f26333866516294f1e34f869d1b3d4f1634f869d18954f0e1f1926aa78313ac2708b34a77f098c19c53bd904a482c8dc53bb85c61a629cbd3970bce4ee62f48aaea72f2bdc2fa8d1ca7234e5c2f485e315f539fe34f8825241614142858df31cfe04940cb9222a4d7142c935919a95574e442f385e90bc62aaa9ccd3990bd2178c57c4a5d8bd2178c52e53b78a0a033425c8462a76b2b4c2fa8cf8a1db0c9416b90eca4ef141432985410a7e49dc23052e5a5ca15929d9c5e30bd22b82906c5fd24194ec62fe931ea75f2d8c2728b36a75b1d8c3c78339067e0c540cb8301030207fc032822aa7570c540cb833ca7531a7c6d053a7832e05ea9d2cdcb06f234729cfc4c323c94c5634f9314a73b1fbc3c6833ea7370c548e653999bba17bc57a53979bbe17bc57b539589d2138469c5391a72234642fa8af2a72713b42758946a72317b42f78aa8a71f4e3c2cf85ab19754e3e6e385a519954e2e9c585ef0bd62b929c6c66716fd4e2e6e385f315e54e2627584e119f14e0e27684e112e14e0657b85f31b954dfe2fd8ee2a25713b4895537d8922126c64f537b930a17cc46e4ed98d4a3b629bcc4eb09c233da9bbc6770a8a196297cc28b25f202a41825375841a0c129b9c4a708f54dbe9b78c1b09ca311a9b7c4e109d630629b6cd0109ca36329b4c5a509364d642a948b989c222e29b2c91909c2246a76cc28b1db10d1e32d8346a6c70dbc230535d86de37f29acd1c30cfd4d5e2fb853d0b6615929aac6631a2d4d4e33a8658a6a317942f488d8a69f12e422e5343a68613ac2768944a6974d2c60d84f312354d2e27584ed12254d262d389e2a68f13cc45d53439a0213cc4bc5341a68234242798982a68313ac276894ca67f13dc217933d808200f4230533b84ba473299ccd3d09ca339299bc5e70bca336a559cab309c22ad2999d33309c2139c4a953339a6a13b44a846e58dca1a026fec5e51bfa3b1a996c5f30fdd4cae1bb93299cee3b1a766c42306ee3b3473bce770ff14c862789320903f138c2778cf68f4b203c3d2454b8a96207a993c4e309d2363a992c5f126470de438c532189c613a44b6531f8d4a472298cc4e309de33fa98ac4250e314c261bc870aa60b0c3441e530189c613bc2748cf4a5ff138c2748d92a5fb1b142e28698a5f7125c5b452f98516050418242eb83fe0baa97bc5c525e3130c34c52ef89de208a976c4e911e54bae3f1882aa5d314cc33192f6a5cf169c50852e58caa47e2971c677059537a62598de88e33197c38c52e180ca08ba91dc67924754b6e2dc8692a5af) (q (ReplayFast.packedGroup 6 0x2a642ab837b86de4eda1b1d2210cba31cc6c5830d1cfd0cf691891f902763692178c5e5270109fe550827e8503169c8e2427f867a05b48cf92e7288a441c24b93a90cb609fc57b8c6d16fe4e045ac427f892e4ea432d85e504fe1e649da859f0b4a4b341b18b3f17021064597427fa3f2049429a84972752196c0a4941b084a4d4c186886310ca297c33391ab05e220b43ea87bd10420b342258fe904fe0a041f2837b0da638d29a9c4970bca2c74333934923854b9e61b865b28a64ea4a228ac1061a1fbc41694230cce4b9c340519fa20e467a19ec33d25c348c40b68dd0867b48c419e8dbca5a31d843c6433d850a2a8419e52c3886e150c9a9433da462204c883833c9fe710dc42348138be6179457a433da4622bf49188ff317063784970940b2716427c1a0812503fe13a432e8149115222ac6398da5061a4c1496886b510461f643b487f71026143419e8319045a089c6f2809500564b0a9c5d2e128160c5419ec4e90cba31cc6d2830d25a2208c69187f7067a37946f1837708323352970c285233f04eca094ff3a4623592713c30d0be619743f788170b3e467a372c59f04c61b9219ec65d0d3e17cc274830d0fde1e34131833d0a0e098c2f984e90cba0c3441187070f321efc21281971fe6065c27493050fb2109428c8813099e389c09285d9271605f27f9c5f3089602e49708ff29f6b1fdc7da54578a6a39aa72fce5f0d0951562d391c2a59b197434e92cca8a717cc2f28abaa38719fc72fd1c31cbd51463f98e5ea89f17e498f544d8c5e4052a25c34307e94b4634e92d0a8630b542de91e4a5ff4bfc6a453ada8624eb2a24c0d500ef01dc7f954478fea3812a07d40f1b754b162f0931f2589511627484e11a794b6e14993749bd71b1433982d525b512be33884af1bd5510e01e86d4a87f09a4a1f5441895e1a5aa1fc5a30c3150d6186865d0d6a1da440485d91c4d4e2e032943495cf4e2c2f185e90bca2b9aa1ecda31be63622a1dc4e9156550e606684bb08b9177629a85dca3d31a748f48ec6a86f08b43b487faa86b0c3413190eea86713a42708d36a77f4efc30e54318fea397aa17ce950c3950b61bb9314a8571a7c34e8d9ca3b33aec8ec4e4b904614d4725542984d22bcaa13c5390cd618142bbc1dd0aed50961c693b6a83b31241868ad0996b0f8c1fa42eb87c60de47f48cb50f82049440182eb0609503670b83a0a65712549954c8d86f23232a01c37926294b0696092c4a7ff482c3f853fd8cba4a3a9fac3791fd24fc63178558a7db0de499453eb861a4a3a9efc0b9090e112a9e8c13b23f14c1634e85e9260905b60b6813b050a47e29dfc6e70f214ed632f84e923bd0c7e332831ea7630c541a0539b84ba1ad48e68769268b0c541358226a5cb10dc8e552278b5a09a48514cd984c6097c4eb4623862a09ae0ff834084b709a453c416d82da096c20c922704b705b412d93df19b2188c13582850cb635246dd92e515423162972cae31b724fbc9d48263061a2094905940d024a4e6c84f462382da188c20c8623244f4ec4135867d050a2a843685197886e0db2311c26b02da4f7c66c862304b60a149d48aab1abe2bdc24b9197154231b28cbc65b16b2441c5bf462382da096c9ef8cd904d60a149d48aab0c4634f456c8497232e2a8462751978cb64ff2311caab27be336413582852752188c5608d63232e2a8461b51978cb6098c186871d0b5a2842311c2851542125c55582850cb6188c8cb8aaf184e2d648838b3ea32f125c142910723f2049469a87d5105e0bc434286670b5a2712311caab1a422bec638830d104a482ca138d3484d7188c1354e2784c60c3471346238c46452e9188dbc8c47188c651c28515430b74981462382da188c1c793b10bfa2a8420c86d09543170c9728565026e14fc8e5462389c205b49d493df272e48c46398afd1aca0c3432f88250d6a482c3ca93f5024a427ca018315277e378a12dc1d727d6500c3818137268905b60b68da1154205b4918862327524f7c6dc8d5f199e291412d914b1a3a0dcc7f487c3232d2a860b692311bc105b6311816d19462b646c985e9050a2884657849b15b21a949338aa11b45481e12f8618994705b4135d2311b4905b6918862327524f7c651816d27621b349c8825b276a28b45718cb71a9236ec12f84992145096e9d886cd27220cc49ef814905ca4fb41358a1104b6358a135d3df27621b349f6849b04d629242d592070b9e1a1414281d727d6138435288350fda14742858a19039e19d49e88313886e1962135c42527be4ec436693ed09c2489a12dc5b10936138432d8685214620b441a825b04be09ac3f787ed10ca218c189851d0a1a4c2a913c5b109360a149138684a7db4e4464b8a9b13e2334c24b926682db48c43118ca327be05b46848cb71a920f8c1b984991fd232d43e18125106a4b2c6f3d1ab16e105b69cb93df19b248c43118ca3050a1a940b68aa10936379ca008a111582499c6b14de7893627fc5578d210b62379a0b6d397050a1a9464b8a9b190e27c424b926719a61b342fb86c323f205b4092829b1a6a0b443ea8363165d499e2d68de784be428a651c28527be36f466a8afd1aca328c52584e12802109424a8d232762481c36685891bc6097c30e8de7102d489e4168de78f7a112c05c8de695431b342fb86c323f205b46f34623a462) (ReplayFast.packedGroup 6 0x17a4331859b068d511618b8bfaa86b17d4117542d9992166c4f85423938a274c18b89e2a5ff511497f541d9bc208045ff541b8cf247429f9d3f315f9490e062801e9cc30a1c144801e9c47196c9f08e60851f0a3414744798076388a23bc47908ee1962891c65b24850a3e147801ea19f448c7b881f1219d500e5168a1914960c7c510456fa0c243dc865913d0ade40aa122c047048950062758522a7d7166c52253e58bce306a9e8cd0907c6364a9e6c4e909d633929e3c5e728013f2681390c722363d9c89c8fc921114ef618b830722f94ed67b4911d03e243229d6c505234a007c063845c8c2b140430a53ab828e05fa9d2d3ab274a4f92923cc13184e0dcc61b4b6f8cf2491a5a7cb6f169d4eae66a8d65092a36f29d2c499092e32da7f2cc7318ce304c61b8c4f1fca49129c5d1390996414a99cc30705f11c5e2808716a0974ce485981f51ea93316283819093db412c4f68cc50b3633429c0c4fb09ad4dd633286631b014ce60f981f71e6939d632d848d1ce94c6698c9338a69314040d580cb260b060401c807ea603328c8838e26a5cf4d7423152cda59a12642468c9ea59b32442498d2ca58b300c2498c28a4970ddc8f44fb5884a138c2684ec1907e046a713c32d1bf347dc1a04d9f8a6a3b026cec667170135ae41f817a9a33163c6eb4cfd8b4a169c2cf89ec85d70bac8838cfd050a03648fc816d1bf220fc28084630356493c08d4cfd896e05b22bad3e10cfd0bae1428aa105d50c0e27184ef16690bae14282eb060615d46af4c6b89c613bc67c457582da1b2ca2792c515ee31b418693d1263236849d2931486070bac181857502da1b2ca278c6b27a23ed42f2830d191a33f4271931506ee10746434cfd861a33fc646c5e509de4b32635c16d0d96513c6358d6b189d31ae2f284c9188a309c21184ef26924fb22bac2eb060605b461b85751a7a2b04365944f26720c34365944f0a6a179434e865d260a1f6467283e30c8607fc1828125260213522bfc6770afd2b5634e8d5e85d72b9c18193d119fa323498c8d9f18d60bac68c8af327023672175cad505d6348256accfb15aa0c349664c6ba75231ac7138fb595b20bac5574d9f989e31b46b5c2eb184d32369d48cfd2672323267ecd6b1b3e138c6d18cfd251d367e6cf8fb502da368c20b924a9f6b3ed4635caf7275231aa7dad3a902da389c56c8425201a105c54d4d9f98e233f46364d6b9abe358c67ec5350b3e268a646cac1186e358c635c30d102719748f04575899234cc508866505010c0e142830289570de47da43638c0a15d2181c16d0a021a941b18303258212ac2648c6b191a2bd46cf842519fa1b3c20a881299fb13249e38cfd1ad532361b18303095631ac2648c8c98d70d8c18184ab1ac9204e30186c2895705b428086c709561a9438b86030ce209bc348430386c648c4651881302da13246b2830315ea31ac6cf830d09c64c541bb841719990c0e0b692e71aca13246d2842506054b9e365944e9a63025c10f4c8d9b4a0bac6914363a5ce4b049188aa1281635949ba8cfd06c634c4a058d2305d635ac57a436386c632329bac13b02da14049ba801501964fda9c0c30d28054b9e9188aa125cd13462688824a6a71ef474252e7a5ce3782991c16d21e71b2c87952e782da1a946c58d6508460c0c365881ca1e71404771430395fa31cc186940b102619740b685011bc6098c8798da509c64c143f787c30fb21e3422580b906060494a1a84d4a51f36842718d5e9a7719bc69d524b98e22bec669830d285940361bb85a1265134ee36384bd249533f667e84e309ca338a67ecd3b09de33f27dac377190935ae6ae8c6b1a360c349914c8d9ad6323467e430386064eac0bd4d31884a10a4698427f8a0a11720b6c27f02da36b40b6827f1b960a145508285201a3ed4910827f02da1324a194fb59f6a48848064fb59f6a09fc0b6869d15d617a4883928f16f2199c32d8e6125c3125c6a9528f98c20c34575500d84fe05b49e8900d09c2365a806d3d11f6a1a7413f816d23f204948069261221635f2930c5e915d5467e2488d28a217196c885514b80ca0602806d41d063e30f41868ac49f6b4b8413fc28504fd39fe2728d029cd71a7427293bc9c6b19d432c8c4d8a864032621c48d1aed280e9bb801e84ff09fc6dc8a0304fe441c5b88667050228b25adc5a714592b5e1c38460956310b431284610946295602083a1142b00740ec4a0384fe452a140c5350bca0a024d1cfb50aa50f962748a0285e3124424b8ab084ff09fc06c829b05ba0bc219ec5e523850bc619e91f9024a0bc434f84e1063e441c91083e5158e268c52a87d58bca14d42d38e6a87cb19742f983e5142a30fc5ad85a7061a49821f2c5f30a6a0f9433391c50da7169c50c43e58cba26e458a85a727d50c7e248831e85e30cf406c91f9027614140b68a2105e22b64627941b1b4209742d393ac867b036414d82dd246247e409d93c71026049432e833d1b3e31ac57a84e1061a20949058df32442361219ed23123f204ec19e84e11b490cf629a9231102647e409d81250cba0cf42a9928f0fe2482c1b18df32442310c1868aca86c731341868ad6867b48c406c91f90276049419e8535278e204c282865d24420f941b1848708c60dbc2ab87f10fee482c4118df3061a310a1f2d221279a26bc3ea85a90fea))) (q (ReplayFast.packedGroup 6 0x7aa17d42f0ab10aa60ee82a886c716541b14f1f808601140248f1ea9ff010c04c82430db5003e351800ea40719942859202a9fb12dc23154fb89ea14040a054f9805e01faa7bd2d709324d62a7ace6509fa128401f845aa9e310a472b4f978cce39626ebd4f11bae3e5aa79c50508c1437e21690dea9e305647cb504d80c2017c82654ef8cd60774a4d46eda33a0c5c37654ed8a06118aa75c3751ff540e632f84f10fdd3e5e7ce814b1f2d375e0a99038947728ec6eb8a35148e162c51e47cf8f9e187251dd4eb147628cc2c98a2e947716342cf8a3aa9d7166c2d385ad1b81375e6eb8dcd0b2e370a6ebc5910b46375aa74c5a91b99539e14c835a9e9f3d3c7a583bf1ea1539605180e0a9c7028c09a54e1898e0502a6fc67d0ba1537695680508e274a0438943b186ca0ec2a6dc02300a553662f785eb1525535e3338665164502c605880eea9a7004ca6954d584fa0bd2a69c01b0741534686082a32265533e1ee91031b4f102420f41c1838207a26a5cda71a96125c6e154cd8daa1e9614182d1007a0a6a306c569076a1e9430642ad808a011c15654cb9aa612dc6d654c981d6048238ac50b0e291ba63748f98a88319c4a2054c79cc2007c060829aa5e30b8436292f08e8f0b543a3548985a60a0ca449468a98b034c25c845ea987036491254c18d4613ec1d347dd81b21c3a288c511026a4a543ee54bf862a076c16354bd85a24892a5dc30b0fdd52e629a87f70aa548563519214a3bf196c279830f23bd476e8ed85daa8d30b4ca344e4b8cba392aa5bc5730ad64542a5ac5ed13f1346e6e485f11a3552ce0b58140a9630d941d754af8142060c09a4207878e0fbc103437d8a32062484a40bd804a02f21a4c3490d850d7e1af83b9088e0df28ecc5eb23b152b686282a3226d44f689e8573226552ae275851ca95304b46f9534f8a0a03349a754a789721c3a154c27d055152969568052a9470e4438147cf8f9e1a02a50d0c108e2431aa4fc4f1068d527679a85731ec138ee71d867ea93709f418b82a8a93317ec36682730c5550e62fb941f87223a1a895c30f22554cce27d941e998b01e466253218a0a50e22eec5e50bb946d699093329d8f1794763433589d60cd23a2c4f50e891cae27b872a8f5719cc8da429185220c02071c04701c506360c1818c848f1b3c3d54187830e091a7b7c0451edd525e0c29472a65b19749964e2b8cba38aa911c125244552562728798a9271fcc2ac549184d24732a04c4ef28110e7e01f839ea91703bc144829aa45b12dc83c436786ce1a0228fc19d09da147a7bfd22d1922126c6a14f779f263ddc7bf8f8aa8370a3ca0d4e13862e0ce221cc6490c9602da05fd3cb003e02fc09b8439291530ae29f838b0ac930667098c1909de30aa98ac4e326291bc694a86f0969f10942264b27964e2d3a05ac1d30169523e2f3910b89d6442aa46c42f0866051aa32d46518e5522e07480b6862719e4189544f83ae513aa44c1b916dd211e60b8373180921161418846816b211405a948908364e92a44d349274a02d2a33c201044d4b16962848d09323012709c4e309ca305230ac05b023502d62fb80b51c26519c30a808704ea11b471bc7411c6e1c92a43c0cd1d4551ee1d58d8a816b211405a53d78d421a745fd53ad8d3e1a845f04845908a03649eb940328ce06041cd81cf289e04549d65403871610c423051fba3f62f6c2728bb0a7e717d42f48bb6a3f713842758baea3a317d42f48c20816b384c05a8c731aca36f4525865f09d22bf412e830d02da502c6f08bff0bd2473418b910717053e9e33a91d0822304446a384eb19c5044627484ef1a0d02d6709884528ce17dc0eb80cb02fe06040888125032e016c20483890aba39848e58fa7283e02d4056875d25fe11f432c94030cc21a0c41a88370fda1e542918c59265e2b8a088d467108a05b40bf811105125222088d467108a51ec08881d700b605b47098fa723f64d5c9f994871f163e4c54d51fba8ce21140bf816d23f652260a391cb08764e02088c84528ce0444328826e82233e9c0658181053604443ae826ea79b4f346a484ef1a113e9e0658fa72605031609b80c502fd521e8978fdb04320844886548589d22842a40c4e90a45507e062813902fd4fce9f9941f1fcb16c42cc8a3e908b140428293a50a0e140428284fb09be3f94422946e9fcb17dca3d86bf0b1218aa422d47b0d7e17dc42285b30c5521167098685105a1ef432d84fb27525204283850509be3f949cb8845060e477aa41c28526055206280816ca8ff16c4510547d84ba07f2a3dce1304e951e61869475860e29da71bd26d1c6e08643964e138d9a519c2fb94750d8606a40be8e13030151d60d49474a8ef0a1414d5475994613eca338aa101960a240a38178a8df3594a378dbca8e7027c07054718ca22a82a37cde119aa348c9e38da4908b2f345f08ba9108a2ef28dbc0b124be03ba593d1b709362c9a768ced128364b92a36c30d239d51ae7b2911903e24312a34c1eb16dd519e2079462a83b507457e546597fe0c5c5c15463807251860e9807ea8bf196c8ef4ed185063b42923d10706513f969238fe49eff0eec7bf545d887a4e02593cb21164e125c596545b86120c345cd544fa3963984a2754598cee0a3c32c544f818a0a6aa0fc215192e507c6678cc913e232dc66a84e90d3a) (q (ReplayFast.packedGroup 6 0x35b49ab8665243a50f20abc4f70622074c56c40678bce019a0a7c5e71d71019e27e84df00ce0fd41fb837500d236b40e98ae280cf196c3da87b7105e208c1878c59297a379a003c4f72752115426f86c1090e053c2c485b1000e16942988565146d001e0a785b10b3216ac2f3865b00ce0fdc3d887b70ffa1fac41185db0bbe148c188830b049e01840cc819b000d019e2f3805d00d2019c0ab88ff1046190c0cc88030bb6093c307878910ae4e8a0abc05d02ba0c2c0ab852309a61f9c28688050bb6177c12780078c1e20343c492c92746001c101414f8bce196c0a783f70fca18dc33f8347106a05748f847e58bce1f9447f814d1cd51f960ae81570a461f948dc414f8bce196c3da87b10f6e20bc90587eb104619fc291814f0c6e46e2935c99509fa140c4a684f712ee0f8c4c184df090e49ac253896a9d7316941ba85351d7253aa837c43d0876472a701c4b1090128be517858b0b2a27a2517c9eb0b4228ba68cce0320de34642d285991b8134668378dcd0a8e41bc68c559baaee16949ac5599892e0d1aacbc01900260762acac6a106164f72ac9c5f90d9646eaac8d4770d2a02e4243844e9c971794725558f898619cc34b558d86f23feaac5c3991fe1562631c91c4ab0f0a0c169861eab0b364cac0c6631b36199c5b386651ada198407584ad16de079cac09583886e1202ac0c2d320be00f4019811ea0bf007c0608ec296df0a0c1698b6e85df44ec87a82ef20bd55fe141853d1da155f614182d106aa0d5c70782c6aaf713c449755798d7a0d52abac50b1b1155ce13983549d2b17ac2c585330c2e3a542a8544b89ca179c1f1944b29e155c62169500aadf129c31252b7862217d495b52bb862217d403484f325750e361c694ecaadb0e4422f86530e0555962d38a129cab12345ad4d918c920364a798d4786de15625adc42306f213bc2244b5996b22d6c32486751aee351c33b8b710cc21a0c41b87950196074cab68ae318b228b4186932f239e065c18b8f0117d52d6e32486751aee351c33b8b71235636b45ad882d0fe636446dd859f1eb236e26c8cd491b5a36446d6837906ee55ba6c8c7f32ae12d6e33a8d770c9203646c8882d0fe62d6c2f895751a1136466a38f9896b7192406c94f306de2d6c2ac4b599b2220b43de87f30c9219d46bb8d471caa2d64a79836f2aca158cab955658c9219d46bb8d471b2220b43de8e5516b253cc1b795650cde55b43f986450d861b44aba8d09269e32dc05a8dad0be255de2d28558aaeb1924a79836f072e55ce6d695719bca36e25acc66f1b26364432486751aee351c41687bd2ada3164ab287f30d3e19dc5b8864525fe3524783836f16b21b0c36893571b5a469c1bc956f996e10646845015861a4cb25acc65b0bc22d6457185ff0c0236b46dc90151a1155b63258aa09cab364c05c80d925fe39546a455658d82137c28385051a123524a048f07196e0dbc1bc8e871b59364633a8d770cee2dc432491ab1a8f121c246921f1a9126064c084f109da351a1c3c01f234a0e1ca794d279b22349c6a354b38d7e1af403d84089f6b1a7c32f8fb4a63b00e403f930d0a0e4c741d98276a04702a4a594e0781365592701ce031c0e408c668556b83722122ab4c491092e30a2ab3c56107392fce5f98a448387070c0f5556584924afa157c189055d558e04b8052aac306ec118820caabf08c49b046ed860e1bb20e3c1c7042555762b3881a9093385c424555b847211e2aacc45d243e1cea82dc14b20b5555e2f985f1155d55566288497185d39be24b8a529baf375c737555398ce2fd418b8b7caaa32de4630831717e1553e5478a5f062e29daaa6cc3718b2125c639554b95fa2b8c24b8ac0aa9326c42cd8af09c8b02447224177831647b4955873f01c205dc09a4fe1861e13b47f0516b861e45aa9dac00d075d412e82593b4816702cc09f554796a22f3418b8c36aa8b2f645b083171889550e214847291fb304c187830711f955060af8ea4a4a319cc92848cd861a0c3c4664035806a016a7e9c3e300d23f4a73ac6651ce954fe211848d089548268d5920923391dae365876aa1bf0e4486f553d89fa12d436c553b896a41e2790c4a701a63c82a9cc601239154de32586550af9272e2f789caaa6b01a41fd55338ada3e0a3a3c6730e8d45ae276916a9e730eec79c55319e6617647a2552f886a1372a96c5fd0ac954ae2fd83a6aa531a742f384f30fdd241e2d286652a452406a94890709d22402a94c4ed09e22f0aa93c43b09ad549661684ed1229548e9ac8ec6a9ef1694a7b498192ba13a44c0552189da13a44aa536592ee13b46c94c47a6ca13b42738c46a7134e241058c9aa713007c09e93d286b30d641204e7fa71239fc6c75383a70625f42738d8eaa3f1a742f193dcaa3b0c4427687eea6e30de47634271a6e209c2a8dc49b14093ade2f883fb1d6e1562a8cc79d0f95545e09d92ca8daf1b5ca5841ad835a14ba7e7c6fd1f9d015e36b8056aa2b10041534e4d8a6639328f4c5e523d10d9e3338366aa27440c08d435f805a0d7a167c677059d15de33585768eaf0b543ab5511a19240a4151913aaa1f0c5ca86c6a1060e4732a33c30928cd542e385912c857319642c381c30571542610583048e3f005438f42b9857207a2a83c6a1068d54161868338aa07074c13d55018a060e5c22d541ba836) (ReplayFast.packedGroup 6 0x11a498e42fd85fa02ca63fcc7f19ba0ddc6855181abb2243a880c50b1949405e8c291010bb24602807c1890326403a023c045008e405aaf8c4f309de24aaaf7d167296e4322954d2a909e213bc4a54ef986524f2ca0948418052025410c80a102a621020bccef902f157960bc818109f6051a895d477244a0ca2028c025012e014202bc3bd00ad3be677c925c80af1eb401380569f43025c0488fa09c5f015471794b08bff17fc2e095e5039a0e522b8d12b09da15c2816c46708d240b29ffd3ff23712ba6af78d110bea2ba2af7c5f30be22ab2a75c58f0a6653aa8f4c4b907193ed632e85eb0f110f4e32e91e8829f109409686a11f6a0f4c28c814ea3b316848ec5249862e4924aee55ed892e3e12a67d24f299d57ae331859b0d0157a66ad85e719c115de29c8576abcf0c5c1b355e58aca07541d255e3916216b449155d9abb2249a3a5c0910e951d962168764a54313b495055e189d613cc4bf55df9bc6292c1348c72abbb0c5ca6a55db92be13b46a455d9862e23e2a92d52509e213a448d4bb19ac613a46dd4bab9756125c5d855d799be178c67055d593ee17ac4fd55d38052025403755d19bbe17946e755cf8bd6178c6e555cd98be179463441c78c96194432b81c6a4fb5354179931d24fa3e42057c0af01dd04fe09f84daab97199c5b0466d8cda2e0aae4c50b2895571e3328d6c81a3030c068801e902b17bc40a53098be24c22003c505000d571633a8e02a8cf17a4a3354f189ca53c2a7fc06129fd0bae2a382ea864313b419055b5897256d23e8c6c90fa106b636781acab1f0b6cac755c38c024852ae0c23304ed48d611a923495af140c56b4e37a52638daa6dc09129b555be2338ef6a95f052ca5746df89461b7aa85c17100cd53d60b3807ca9cb10b4a7a51f58cbe47d23bfc65f0efd18b634f862ca01b179480653ed8bca4fb2995c4e92655499e2fa9266a65317949944247896e091a0c3c09b030d4fd62f893f4a87717bc93343a989d60ea29e3c51728754dde27193c6851b0a349bb52838b4a4a0a91cc03d24714c760c594e4a14308e498e4e638c9242820cac1951cc545ae2758379092e542a7f0c0d32add1fa625c86d8866f0cdc3f444a5833a3f820e2c4a522d60712008c5fb002156fe98f816ca47f12ec91f55bd8b5219b41d5853303ba15e298fc601263d19ae41292dd29a90aa633582a8ab77199424b84e9240156e62de8e92ab6f10bc9a755b581a20e4c22f55b38bda185aad8c65f07a556be3d580ee816302c4237845cab5b0e0c22d55ab896e487a482c9050d014c262779308835b14040d653fb89324fea3e8c66f0fa156a63008ee2ab4f0c442f7879884c309f41305491861e5242ad2c4ad0905568e1b79356ab4316740ee90d8a73f16f49cf559f8d4610bc99f8e5aaae71b34ab9559d8b6a0b629f1c5ef27c5546687b8fc70432447aa5dcddb1bc618146f0470580ba010c0488704a8ff0b4ca639455819e48928dfc31100d213cc8df822ea87b197432f8c8ea84f4a9c825438f871e1c0a9e8c597284d070e0e182caa78707049b4c32d068149ae34686c2a4bf04b4a6a51c3a9f204628b5c42d0c4a03d42404ed185063b42817d02f238645ac56089b105c2497c93585bd15354d56a218b6ea4d72bc430884871c721b2413d948914be07740f690b2a4bf1224566461f864a0a2c30f524b862a5352922c0cb0245470e56091c322d54876350827d1041470e2448acd2386486e13489b0a387484c547516b8a2e552a817c49515813e56a2192249db30b6c75cc4b31c7139ae24891c29bcf12245ad4a0399aa32dc2488ca487ab0f541ce48ff8b42167c66a48fb87b2107a42bc4230cca38ea422c185034520362f2924a900708d403d47a18d921e823f5c7eb11960c1c46447eb861a0c2447d47b586220c3c541447f8f6a27dc23f87b506e627a23f2c03f08551ed6817847e8f131a84a5d45db85ba51da2d5c4710769134e28c8467075e546424e44578f3e0eba1fbc31718250fd63cc86390aa102ae055925e863b0a0c0cdc845140506662f885e71b95053e18585711f2901f6054814080cf00dc03e4007800e019c25d84a71b15019e003850300ce12ec691406780ce001c27b84fd09be121c0a784bb278636920a7c4bb1b79019e00384bb1bc1001e00384f71b4213f46dc845509be121c25c84a7199e361c332850b24061dd42d285991bbe372c9ab8dd4800f49ac00384fd09ee140c9e893a9029e1b0426f845519fe121c25c84a7190e33cc90185a500ce344a0a7c4fd09ee140c9e8865b09be121c2f383e30972129c6578d6d0cca45ac627814f28fe0d1a0a7c30b24362f82003c4fd09ee140c9358007029e179c9d484df090e066465b84a31aee19949ee84fd06222b8c0e98dad28aa28b20ccc4f724d6001c24384b9195e129c18e8ca482af27c42d38cc0829f12e4643400789ee4ea42818007029e17949cb81d31a25053e27e85031a12115422b84df090e053c68985350b4a4da42438667167e517c18794bd184d053e28184f719fe196c26f86c100ce053c41e83470fb218dc333866526aa135459f8cf30a7a04b476c8bbc829f140c18881d3155d019e2c485990aca14f468b40078cb613dc9d4845508ae137c24385e700ce001c0a78d9702ae23fc4118799107a1edc41787d907ee4914253814d1b36)))) (q (q (ReplayFast.packedGroup 6 0x1414387845d08c610cc218814713a10e1e282807902fe04dc0e881cb070d3b3e06c917b20f20104767563981b251da4e8c9d10741480e2709202a9af535c33f55dd824a5772a52c2010dd9298ea528b85061a298ab1bc295139158d665f8c0b06ce2ca2b19c505096e06ac2975631ab2e0502496c939091a24b2b17c665263558b60ce8fd6990717c42f58c82ac5717942f58cca92232334488831114f158a62f985eb152d56a6ad49300ac4f138c2778c78ac4b0974a33477f8bce39d22a7c5f10bca32022a6c4f109de24a22a5c20127c51526332842304fa15342a585490a9e1dfa2a6c66508460d1c33f882d0f7a48742a68f06888714d4a9184432439588e38c863727b9588606587d29ff718043b74e7789de0de46e186350c6e39dc7fd561da61244b2abdc4e32af52a4ea288ca718162a4c59484e3062e272a3b4c7691eb14f7e92093df2841581690e854d1fd152e62f594b8aaef0804404527d860e09f418b8667293647d493e82aaa95b138c8f042f58cce4c6a179c307105a20dc3bc879505ea0bcc19c812d03fe095c75489328ed31da43fd49eb8b4e16344f5532988464ca2a52c309060e29e264cc4cb193152562f685f11979514634e8ccea84f51b4609541981063a8401b8460a7ef32542558cbea743129c387537383a209b2921c0d30e1d09b613685d7041610f2158c2b10381035606a924286c714e41b15359884656c273cc2dd0d9e39e2963c5fd16bd49e636792c6a42f13d473951f1884648728e1c6cd1ce50ece2fc83b2a2eb097c3e7516d80d208ba8b5c5911e5d1c2627b8708a1db049466348158c0a2052819c28528253ade2c98eb6a06317241ef4eb78cc6178c30289049d1f1a7ca4a4e81a2da40ca5f7c4e9092e2fbc3414e47a4f24c72716c835033a47c26bac4971c8e35d26e1c5f122d51ba624686e9173f13c45cf454b8a961c62663c3072bb92fe618b833a97df47c441a4bdfa94a068a5eed4ad20492eee06c8e8129e52ebe3378694975b1794a284ba38bc645d25cfc48d1e0d2e768b69030960f034c75149d1807e506222ac42f23610ae60d290ed107d001e15c92170512195cb0e80d305ba001c2308041003e500c01042ef85de11546e185a9198d11562ce8591197d0bbe4f78a350b1e28f2003c007048d0ae616e92170cae194432586551d1e091c25c80d303a60ae4a4c82892c3a074400f8ad7245a107a15cc5d10b9a0ae4ab9424781a6485c32b845f0082117428182dd2432487c144870f028a091c3258e8f244a5874b02801f0716115417749c980820082177c6bf0d8201040ec8cfd0ba227241aa8e0905dd27260e389c908da0d1409149c9854e090222ac04103b20cbcab94247848e485c22a82892c3a27240eb801f139b195432b836c9393485c32b80d308aa118427b84df08be129c2438ff1298a55dc3258e8f05ba489490c89c917de2e9c5dd8bd717be0dd4ae48bf8939327244e885a50b6227324e8c9d117ba480c5e849d193a22c1c5d6866726b12746332920326b22eba4e4c9c917422e745cf85a724051156abb82dd2432034c90b864b1d1e0a2432a86510cae58741b7804108aa074c00f838315ae2e8c5f789d1174e2eec2d484eb1d6e019420f924f04e655cc2fd8241284e0ae42e64ba385ba4864069961d244a485c144804108aa007c1c181d306de38b44e48b011742169c3338dfd174538b6abb82dd2432034cb0e9225242e195c32582890082115400f8ad70706074c1b7849b1c5a199c34188350fda470c5d99401032e3c2c20f51c38b4a566c6fe85f1176d38b624d8b03161617c4acd866526e62c1a22ac0412aee485c144961d2742007c069804106de485c3258e8f0512195c16e921907062b5c1c58bb3238629b45d08bef12123a8424d865b00d23ab434f8e2d17ba115409f53a1ac3a01049d051c381a60b74912850524424fdc0d48181107e470ab0fca4d06222392abbc2dd24322faa9acc5a506ea17c49ac9576ac0b56d4a6383832c0958761439216abf314cc2d48554a47f19cc91f54e9a7a21f8c30c517b8a0a118a8bac6050c2d43f68bd91750bb243f29c7c4b92ad90bc61788ac3091a2ad2018c03100b549d62ec91169bbb4e3c6e492751bb910fe27a84fd087d40f6262903b9912457a3b4c76928cd33f681d8cfd207a32f42d88a32a07740ec66894e9148d40ee81d903d0b4627ba019c0332bf2016a7cdc05d00c63e6ab0dd60100f958668448fc3029a41727a6ca4915f631c612e8c70890319e42408f4d0c9e195c189561784ba09a457c56158cba197c6a855cb8cca572ab09c06100ba018c7d7561184d2098c456560f896a506e27e8462a2ef46942304d899b1231141348a1886270c4ca0d516da2ee11c4234916ca2ef45bc2359176abf306e40f583dd2bf2494ab06c67726cd582e22384d2ac13034422f536785064d9ab03c0f31d8539ae3328e6a829f0c2c0a756018d465802b02d1a52989580632c843d887a5802919d5c5086e48cab01c1ab0a0205eab00c43b003d57fe24b8a0cabfb24f44a5893f20fa47d2afdc48d092e284aafcc677037215f42a1947e93c3291c4d7826313c115563fb8554a68f13ac9a355f78d422ffa378c1b504960812028d4af0de20142afac5c328815786af0894909da341298dc65b263557ce2db9062abb304f421e80b699bb) (q (ReplayFast.packedGroup 6 0x169451b4c8381aa060263ec54f0bce31f23b2c6c10d7e18aa250d4e509420e843b2457f8ca615fa63ad23908c12e9e2728ce8974b0a2c1929205259523fe47f85a70b3e2922375c6a10dd52e862fa91be970b54fc5adc0b91d852cb627a852e9657031c8bb4b01887a0c72549c69d1b95280e34e8bec91ff373c2d68a3691fb54842788978904320e4761477d9a9e16b4503477b861e40e23b9c4371c691d1663c9643125d15362a695f118e91c2e6608cd311fe322c41994b9199d101e1bc8558828f051c66a42618d4613d41744147965e051c3a2826117521c2c003893b1982199c366865b192e13c420393a50d06565441685e10be21ef46439215195e1094b024407992e24ec66086670efa121c2468ca51042101c13e94d50ef61dcc15580dd09051df63be8821862a39e23becc971276199c410882d0efa19fa410c7790f7a53540968407195e32943518b5b2b26321a3a2c261028e0fdc59788fd0cb65144660893b1826208465b87452541208649d866728a2106c64385f109e61df498d481da5be3e423a2c5e5199d101e092812d0e8a32ba130c261000e101a3bec5a713e1101e0a38261080e2cbc33394511752330464b93a5196e13a4341882d0dd62a6c13986cd13e2169c73b8c872a7201e494946eb86124cb2203c261028e101c3669632880f09840a38b2f0cce2ea46608c9704fa2a4c366865b28a227c466785a70a6a19fcb0e882d190e20842fc8425242a32ba130c3f7028e2cbc2038ba918260984375922114051bae1838505235649bc41681970ef2488ca6a4407965e0fdc0a3866728a22ea46608c9718260c1c20393a5196e46ac93784e9105a065c9ee8779265a17c4a6a8a9b190e0494255c0790a0e05f2203c6cb060e196ca288ccf0bca101c17a92d50d6a169c375877d24f9101e27184ef195e321c179c6a3103909863659632828f335467e8261000e2cbc0a38ba909560fdc17984871602101c4168c8a96030fdc1948261126658d406985d11de50bce1fb8b2f0cce051c5d484ab04c219fc416877929aa0bcc203c77929aa334c49d8c131f6a05441b342f399622c1c179414799fa09840038b2f04c212ac5d480d90a0a0fdc58084870fba11748bd814713a2193c2038bdf16531b448e44b018cce141433f882d0ef25354092817b032e49bc6094937828e01e44e844ab84c22ea418380071825110e3678e7a84c3335467e844309560984594848717524e9427a893716012ca6a288cc1165e334c64b893b0cce17aca4f444399fa098427d8443090e2ca40d480cb05ba060488181229653110c5d484ab04c22c065978c9718264e942468c8b194a20b43a287792bb9110e5d484ab287a330466985eb28a22cbc64b86670cfe0d1c4168443199d12ae255870a926f1b3c96944ab926e2e9c67e84aa9527121c0d644ab86122a641838c11197e325454981a901961f4c2e8839d0956451a549c30705ba304249bccfd17520c1c49b8487182606b49d2493799822cbc33385298cfe20b43f98f59199d098666a8cfd126e14a41308a93175223a4a1e945119822cbc6698caf274a24ec2f5812d104a4b749258e7895272cbc333943d1526330249bc5290e172ea4185893a8a5333f466a852904c224dc16e870a952751446698c97195e19fc2f584e3262124de49b86670cfe2a4c64b943d28a2334ca568cae952720b43de9451191e329c2718fe928be2e141b78cc529b124dea1e945116562ca464191e08e17121c0d480cb08da048a294ccd504c2322c4168cc10a521acc3588ba90612325c54d870b26120dbc414ccc5190d14a624393a505ba032c7e5426199fa0982179d27b194d098629483f711fa098447488fd07ee50f4a288c8b105a2e143bc87ef05e617ac4148ba51956497c49b48e9aaf65944495482996562c04474963f1f690bce1fb943d191e32f46058ba11652329c549827d05e50986a1e9451192a32fc6688b2d174e32b449c957b0bd60982294c529090e032c5ef93a48a530fdc1948cfd0ba214a42329179227604540818117021e424481a8f711ffa025c41448ff998223fc6694fcb8a0206ac0bd925d0239322e3408667165d320e59084e316492e16417882d287a514464187ef2c4e322c7478c748a530fdc19485d119fa2e14294892d19aa44ec24388fd07ee0ca496295cb0d0220dc3ca833b05323bce0cb8ffd02b2052c7e590672206069408d45298ba233f45c288fd07ee0ca4779943d127645e4b2884c529ae320ca6c84ff0a5247725c2c3f706522e148bc8c8901962f7a5c2c0cb17095366b1494d9197924b6496892aaca313c42738c8aa9af51443f7882d29ae3352b27c39d06d90fdeb2683f7161d2f7e28081ab047a05ec881925d02352e160a48329098a145c28081ab047a05ec881925d165e0fdc7b88ffd206a424404b8025030a2f7a1fbd64d07ee2e12b26cba9062e2cba772cee529e1592e276931aac9358c48fc4cb985a6590226ac59b1971058e0b184d4ac8f1fc43fe85dcac8b10b471a4c7989ce13cc63c564389ca24a2b20c0d3244932c647e8ba1181624cc6588b29062e0674b1a40b7816e562c00f563f91d2139c5924931926213cc2768c7a926324c42758928ac7b1184b1dc433086207448e95495853607440e5865715ae531a641d495190631f24e8c5050e1e117421993aa828f) (ReplayFast.packedGroup 6 0x59b45fa4cbfa59e32fa5b5c157083a055c5b589e724ee599c9cb93cd0bee4c8c9eb8c7d01ce46fc7118a030b3626c418489d2a4ef17dc28294a307224a0c93b4d158bd23452969c655050e0a2472bc3950e05307e2128e5696d7055c20e8b6a97eb2fd44aa4b6ba5a6055c4f38c1f090e2daa848d0352ca2247260fc5890bee528c61590912ad9118660f8460a7d71a7456a84971b714cb66ac84971b654b4e5b58c7d237d492eb0288b1061a22b25b5cc7d02ae4cb496984ed0832492a46dca8711b60c3448f4a87861e0c445434b4996d6125c5a452db827a4b6a925d32d24960c44aa4524ba72e039c9f08e2324964facaca429385265762b24c2852c915a067d18bea96772ed459d567fabd22de28dfd2d3092e46fab3ec31114ed279e63e858c85fb0bf439dc73b053527468bd89e713a159ee1848b8ea8bb51748e55679962613bc5885677acee2cdc2778b44acef13ac2748b30aceb31642748c36a8b7516c547567396e2125c5a8567181aa398414d5475a8b651d45474a4dace20c341838a4cace32bfc1848a4eacc7598c27684f3166d59beb37895f09de2532b37c4f109e63392952d2a509e213bc489534791ce13c458941e983d22d1427688ec93eb4d1c4fa84ed116959b627884ef12892dd6187830d11c5296e5ba8a590bca296a5bac5e90be62dd2a53c0d3294d59ae2f48dcaacd3406c9b4537ba6a24deab33c41902ad5996929858098fb039c9298c7cacc723ac27588f2acc34e4c4be565f8d3a2dfaa29d453156e17a46a655218d3a2652a6cd4d9166213cc47654d989e213bc4755051a9b213c482841e18cea078247ed52111fa34fab2ec589085a56d4ae28fe5aa6e03a471a415782ae3f9263ac19d265d307e0648c74976b17d42f38aec9677345459d8aa7183e54b45da524b8cb61a0c925882cacb713a49ee4c6398c617a45435659890e595e06984fd20f2500c9ea565589fa3f8267dc50501b2500c9ea845c827f04fc3874a9199f62a442f38a9499f717a42fa8c8092e7514465b893b2a3a2a6a4a4ccfb129213944b94cfb89e6139c67d4f6d877e3db259ac4f309ce2cd2b29c96f09ca2512b28c3111509590e2738cf6954b2a942758adaac6b2f8c2758bb2ac6714040e791cb01aa06ac0c0817b220602b408d4b97972e0c1c1868a72972f2a2c1848b96ac4f05b46da8c5716da2b84a968be6ac471a8434e8bf69997589cb114a97ac66332c2f48a96ac67178c2f78a94ac532d0c2728b30ac4f18ec224560989e213a445d560586220c3c4ce52ed89e213a44c141e989e24bb20abc15701ce16240e781e90b0134a624984991a5157fe183830d14d957a66308dcb15d62fc4a96c2012411302e617849918154f1e0b68978a4b31624a9b410f8212043c1ab4b858a7a16242b2858303ce2e122aec55d24b12b3e350869d14e12ace9e38ab309c62b3a1c4c3892a59468ea21859b0b26468aaebd5d70bda57a2afdc039007a0602aeec30d060e266c2d68a72a8875774a214c658d421a745ca49dd93ba16b42cd8c64ab4b03acad24b8587162e12af8d1a508b557762f185ef15d9565634e8dd4a82350446a284eb19c150462749410aaf71a746ef5311a34a4c42ab4c01b28fd559618a946ca9cb09dc1ad54d993e613cc45b505189de22d2577c59b15dd322e82894d70b26322c51254d7abfe28a2828c5ad0b3636c424b8d5681cf414407394d70b5a166c6ec54d7a0a2039ca6b49dd9492164c4ee54d79492164c51f54b98d3a2912a56d4ad0b5a166c6ab84e91b6152b6a4f8593144a13a4504549f945213a450651a3a34626b2a21cdd30bd22bbaa16c30913394ee66b985ad140357ec5004b858a7a0e6c5c2532d918a166c4c7531181a248b2941c013073631d62c48c2b0aca194c326864718e9492e34e87ef2a524ee2369c497091a33a2073d2830da6039c9255309918a0c3c4f1491995020c4448c52df8b124b7a073c58905a6075c0e780e71e320e14a6352df872a0e942b252d587224eda969cdb30b3628b22a0c391097215028dfcd590b362842073d1bf01ce0e92941c6d3249617dc7438385233d2efe5df8491178549f601981e0a4f735242488d32a4df55a461d848d1859497e9f7849727f1258e4b18952a4b3114432c524ba0a23f92911d2af048115062c48c2b0aca194c2a09608a37f19548df5205800e13128f0c589074a212478c51bf8c8e45e28cfc1cf28fd45e640d82caa12315040685067894e55c27f2cfe5285941462c4867720a21b4a81ac30d061e23627fec6a52b253f2e542830917212e4e54383091725322e24b8a088fd71fac645830b0622298200bc01d002e07625fac4f319b5280e578830917e927ae3508a028b1b163451b859b1b8927a607882c48b1b16342d38a3e89ab4a0c4f5928309aa27a27c8c11d0062048209fc42f09ee04fc779c0a909b5334627484ef13e932f627289508da732e43694c7d8b1216025c2d1a528b11b4e47f815724b2441c65e8c7d083a106495a8683105a1ef43698b8519a132f620e8cbc9cf706646894cd19422169c6a94cbd997a28042d38cbfa33e34fa500ca010922281265ed2cf091a125cab24cbb861a29aa658d443053531f633286d38da635f22a7cc7d0a9e32ea655c0350235329e64e848d191d322e18787ea82af055c2d88c8a97b7138c2748bda9917))) (q (ReplayFast.packedGroup 6 0x468e6a990df89e2262273ac493093234ca711c29926c615626e3cdb909d2357a6d5cd5309d236b26bdd36509c2139c4c14d25929e139c6924d4582da351427084ed12dd3516b3693c696872d0c27884e311e12d0e5a184e711d933e648e84ed18a1334647a84e716c92f065a384e916d12e4646384ed14ad2d5e59c84eb16d1034614380d12b16398258dc263288a0ce24f9cab313e64c9c1008bda93e727cc1008af3978213845e149f5a86634fa4f9d3951a85279e6af9039132927766149039122d26e63bc8c8b2072243a10cc2191c8926d64da897109ca251a4dac4e709e633e24d6d3932cc213cc68149a987260e0c06891a52a752306ae5931a8efb196c3cc931b0fea18d433286670aa22d5a2cdc4df0b27116c231843101a1055e4f381d302ad109e0f9911882af1df44f384272946055c63e85930622166c460477d93ce074c4f384272946055c4da89b90efa27741868593935a164c2d689a89373109ca5189b5129205b42d695dd285a271a4dac8110b5a5814456830d2bc50f8635983e091ef2c6c18788f68dc70dbc662426d89f61b8c03a826c931726441888af292f70334282817a921325ec484831114d925ee184830b11b111862308909061e2e424bccdf31b2d25260b68b968db305b4711458d983a0c3c4a2454192f20c3c6284461860e0c2c48e442781ce11842c985ad084e26fc07384272cbe055c2a0858908c2164c2d6858d13164834a0289b7136a39d44dc45418b1a15040ab4683921213b45f14427884e1636b448460895312a493d442788c216b4a5c868302ae1b64a0f86c121be16241c8920d08c2164c2d6898b0b1a075c9ec81cf234a109c24389f50b5a039c4bd46838d0611842d694b88da713bc369468382ae1b6490684610b5a16343418cd1140a13ac4f9468382ae1b642c484610b2616b44c5858d0cce196c3f7882d0d06501450046d982ae25242a0c5410972034c36086d8929311842d694a302ae164c4c5858d14721a7433389489317178c51c920d1315322e6af8bcd186e3e8c560458d82ae1634577c3912a7a39b44e1c0c90862472a2c6c4610b5a164c0ab858d147e1df628081ab019608f4afd94608b1b11842d685932bb228fa230d4a30b1a5a0c07394a324b216340ab89c308c24b54b438b6d241a2cf42758aee88c34964230877c8b1b322c2c692592946055c6e3869d2ba236ac3338d45019a48848f48d7b22165a326a2cdab29ae596cb164c8b8b1a199c92c94a302ae16248d192d519164834a088aef280a35ca645d25929465a4434e8949a95a322c9ee459b85ba2a840d481d3050e0a240eb92df0d7a53922c6c66724b2528c0ab865b0b361634ad680d3294e47a4a158949211e1fbc41686831a8a3f8435d965c8b1b16342cdd25908c21df432d91a32d221a74a5188c124b2166c27687ef105a199c6458682a8c34834a304aefa946468c0e9816d2c464f74a5180e70b125014aff4a29847201fa4d6caef1359166e514859b1b611186a5181570722073c0eb91a51cda11840738589084e128caff8487234657349ee869d2d21118626f95e10bfa1182213c39108be109c29f80d0ad23528c520859b1ba557360ab839103ae073c8d28e6d2346528c2c4853d241a109caf084872b99468ea5181572d22074c8d15691a41a5a3e0e98aaaad1b27ec2d38d0e9af7285c2d38d7aad170c54135c26b04555a262d6859f146d58b66a785a71419576692c877ca773072c91952598822055a3c7cabd1f462f223bec5890efa50140ab877d24b2162429e878f05ba0a6c06081cf23960e547ccd1af06d925ee32d8799105e3e649ee866713711e3ea5181570efa4ee4aec85ad241a074c555897b0cb65a243c787990d3a289c45f89df2c5a26aab44c0e7105e3e648d589b8abb31df42c4940501ce528caff8d7302ae1df490681d3155625ecae6d57b27b91df64bd94a301ce56b42d6859f144628c43be89bd092e5762ad6c97b29465a0c3338dc70d3a535cae693dca9af36aca6b84970b4e353a6d5d5ad1b55371ea518dc70b4e2902ae6c1570b12573425891af24995736a5196832d1236ac3be897b0b1235cc6bd91ab105a20d43de87ed0fbe02e44c395cd05ba54dc14d5689a946169c2f28a40918323042c985ad1179594eb29964389e6590a93dc43524992d16b44927b16895a2624b849116815a1e5b68497169932f683e8cbd09e6139c66b497ba946055c95a897b12fe48342cf88fc9a8323b424688ee92f725fc2c98d4109d213c44bd4d419a8213b44ab568589c2250aafed5fd12b213bc4a355fd89e213cc66f4cbd8d521acc83e8cbd2bf95766333951ea96b2da427688f49317178ca5a48c19182166c4c549c381ce57644e1568381ce2ddc2d389c29a8b35142d38a290922285ab36c4e71b19261e6d58f73130d35166d584911af525fe4bf895b09da35124bfc4e909e225fab33cb47091a2d5ab28c6650cce2d5aaffc6650cce2d72aecc59b16f5360e67785e71b0556b62d38a28aadb141406c963d0726072c8d295498972117425c95ad01a1528e2098156a647198c5b952cf8a7247c293dc48d16a9310e93d849718854a0e2f88cdea4ef17ec91151bf8c9e1b0a66dccdb117d2e4e5c9830d060e29ba69bc8bf1356336e03489f8903f207c66d84e51a6d3f2e5e284ef1765388eaff8fca97eb) (q (ReplayFast.packedGroup 6 0x55c333867f10661b9c33e80b5186a178c30e8cd903a629f2156c77f225a055c333877524de19fc41a87ed10561dc441986e7029219f4358850f07c202d4303807924d2190421182ad1102310442386168c0f1ac40ab867f106a1fb441986e702921a740b68b2b0c2e18744ce94810c0e026c12f885b10ba48021f0c1570cce1dd4937867f10661b9c41a87ed225a1dfc28786b30d6220b43de87b307c202e443a8c05182e50049bb8373032e30e41fd84fb229521d633f88350fda20cc373882d0f7a052433e80b510ea502443d887913aa308c93188478c3a181ca40809b24010f863ef884707c1143e35986b1029219f4614887f10fa300c05a850f18691dfe89681570cce1dd4937867f105a196c5308c2d1876108c3bf8c1b241a314c29c921d171a2e3a3bfcb8b0d3a1dfa5c6c1d302d92e2e0e9816d150359ec5414a61a25a055c333877524de19fc41a87ed105a1a7432d8b8b241a2a040658c372ab22e342f48c6302da29fc9678a60971b1f4c0cb9480971744b40ab86670eea1a745408b8b2ab2074c53d4b8b8d3a30a4a478c14950344b43ba936f03a605b45c581d302da56ec2859381171a0c245405381a0de4e029b7c1d302da299a8f7cc151b3e300a8dfc07924d12e2e5c5830914fd44b60ab877524de3184628c66706791dd633381570eea302462891ee8eeb1dd460780cd10ee1414a01869d0cce19f489693dd28ba4dba896ca7b039a5852738d12d18a34edc1b795b70fe61e2c7638e708eeb46fc67d866702ae19fc416878b019a46fc387917b06de548c738877518a139c6a1292d5187b30746288c3d1ce231228dfc4b918b21dd628281570cfa303c05a86d10eea0e5c2fe91bf07cd303eb4a8c6090ef0e5c9ec47758cce19fc41a87ed10661b9c41687b30d661ac40a4887510ee21ec60b88791846143e3ba86170c3a148c287969690ef14140669401032e060403283fb06de4f6243ac87510ee303c60094012b6652ac30e81892d2f181c94456958cce5a4e0ab833cad230f4c5bc568d8cce1a7498d550182da2f0a4e1d501072e270ca7656898bce0bd27ffc6a309ea3ffab42d68515755a1e7099445285351b4a148338963729c458d8bf69c2726ac52089cf04c6384ab42d46d062e2f1ab41ca310bd62902b13c23706814a0e9418d4c9393266c4e452858bd2397a44cc4190169213e44c8323109d4806274948124020624942544f84ba2b224e3c25f14fd26764ec89d7133a271c5ddc3092ab12cae61a89492c4d266e5dd838b289d17fe34e865b11622764a93899c83ab14e40ee83ab0af1035e183830d1335031e06b80c70749073628280b50bfe0e440e681d516553b262fd86c30652554476456818d3a4cdc5e2830705e959b60f89110939303644e48bbaa91b5234663566189da517a5a1d4d92b862d0ab2fc01b0ee5597666f84eb1a852aa656f940115512a2e2f485e31515596e8da86d12b8529ee2f485e714f558b60b6968115c5589e34e81571516589c2f49558ac474c6ca8f85e9151558562f185e718452e265c4820114f957fe0ab86d92635578e183830d14c92e1e53d8309170d342e6858eb71a1d57861de8f68999717d427783731995577666f8e8f1a710a86211866705415766359830f061a3c1c46955cd8bce2cf2ad6c69d29b21fbcad4c5e90bce2942891c4eb05e92346187830d11a12776a6b89dc854314e489183ab0af20a8423a5599966a23ac74788f091cb0c3c18388e4ab130c3c18688c6922f29fc48b8c3b2a4f17a4a8e4bd595923e8c5ea53f382ae24444988a91264d374e9f98a7092835a144a04aa792263ff43f54a6f954e3ff45374903927e3ff44814aed9ba6098c576548d82964ef2103c091040d034632b80d08e1719f4385438781b20e1a73bc4971ced135628395a885df1354177466d8cca19b2319c6332919480e2489202a80b16dca0241e18b6e07827cdc4f92a4d0e2629f838885f7017c7cd42bb8cb658520e3c2fb038d02be15d80ae95af10c456b526989d249a2a37cd2728dd0dc6274837087eb19741fa51d58d4a47520e2c67103890cde3598336a56f13cc95b555989d256620bbc0a302ed476e2f191da840f00ac1034511831e1442725c69d1c9552363539588a8d35234aac49078926241a001c25300054fb61419468a65713bc9f646698bca4caa1b1c66906c52d5659984eb16a94dfe365937e92c7258c24b8491129d562e1888abaaa7754ec1888309121554f618588c6aa7729c418588dc94cf299c53e83091711299e186830714cd239e4738311149d246e3da891aa9af29fc188891695ff2bfc18588e6972b4ca4544830917294ca6186830714e14076489901d2792587448aca7d0622245280ec5470d660c3418788d3203a4ca44684913a95a244c1888a7aa95b0c3418788cea9472dd4493946186222a3aa16d42d15120c44490542d861a0c3c46e542b978e0c1c619541f860e2ef2a08c30717995036630830717e14f1e187830712154e564a6961d12bd4e4e2fd876aa6f326241878c60a6cb39fc763937926d94d8e0e8940ca64f0d1c17a91989cdb26a47364d73967e13cc47c497f92fe4d8c6b99326a6c705b44bf4b6d96da13a45a65327ac4e13a461a8b4d1ab62af4a968bc89ceb39d4652848d192d4b7e35184351c6949ee4c484e71b2d49666a184ed12b1) (ReplayFast.packedGroup 6 0x217627e80d3035635ac42e4a6981a613f425b8463073248b421881cb262125ee0ab866701a613f425b846306de37f4916843308621a748e5893781a648b432b864f0c9213f425b8463160e2364b29891310b64d8a489c157258240d498d48d989fa12dc06981ab1d9e06040bd885b08a353e4760413981a611444d481388db30c5c989413982b6199c0ab8681105a1e2c22881390bfe074c41a87ed0d3a4d0498d85e90bce1a0e9f78f73119d17fe06981d3061e0c343f588d311ae0a148fc8125107e37cc46a84f70526244a09cc0d303a6199c0ab868110661b9c41687b30ef21a7433e899b27b233ec28292d502da0d2c08a836f07160e5c8e580b5024a04e40c08aab198e01948fd8a7f07f234ac1f18a6888a3055c0ad893718a21144930815702b61b6449b85ff18a2114434e82f511b225ec3414a23aaca0d0246cc69d0cb654b418b8adb254223624bdc15705ea199c34088370f2a351499f901b13120d04b30831515b6473c511445181a6140c56b845129da11741cc843323a5114662886670d02034c56b8503105a1de44bd963d01a252542288103039602dc604c125198e2fc24bdc0d315ae140c2209219050a0744b1e81030396114405b801f024a04f46be882d0f1625e4a6549378db2056c0ab85ff0cce055c34e8c5126864c6c38fc5e71a2517fe18785ff13111b663338157067a1b641c3816d2cfd0e1e0698ad701a24c0c8f483870fa6045449b46d982ae199c0ad833d0a0a034c0ea86d9181258f44bd871f182d302634e8157258205b428782f492f7199c0ad81d502ae199c19e897b1af91b6633381d502ae0cf428280d30db258f438f8c09182f487c5acc1d1234925ee3338681105a1de45ac8cc7277a04940cb897a9813199c0ad81d50a0a034c0ab8681105a1fcc33e86b1060e253c604963d16b20dbc6fe8d7c98131b641758d9f2bc52d6628280d30cce1a04416878b2c7a0dbc6fe8c0917e21414069963d0cfa1a94b1c828506964d8c092867b12f22d62604d01917e1253e28281470d4a05b4142963d26c6364466041d582ae1a0441687f30d3a529c9db934f06de0e0c02084331bfa4d9400f81cb03a924b633e894f092624b2603c1570d3a59bc17a4c058cce1a04417882d0d3a196c2f395291d1e0bd4275896c97732ee424d849319d12ee663b849118f52e7e697849319252e367b18f6b0bb23d1a5c5c5e723bd2cae21191be954b13bc5514a87ab463c1a53fcbb92342299253ccd29194d2986b2991e90e16124c4b284e71acd2776751927a866f0cdc3e749d7896e3a8c83c96530c9e564a4eac9d51ade126c64e49d58926330248ccd01092233aa287d6352a5a2a92156c36f0e11075696095fe82b7199c156815b0a1e07544ea869d02ae1a0441681d31516249c61b946120711dd63ba8a8b0d3a246481c88112c0a4f4454349d5896e595a48ccc3518624f444eb41d58cce24640ad850f083a4b140ab867f105a0ab40ea935706de30dc62287bd173e249a0eac667258a055c33f882d0d3a249c0e981d514fe17a44ee41d58cce055c33f882b0f8a20cc400869d03aa13c44ea834712220a8446d49d582ae17a463182a114f1246628785f702b612dc48bc0d320f2193c3b5487b87c60fe20aac78b09e2307443d81551a691ba62f291c482b7056c60482ad0d3a199c0ab865b0cfe20b4419882b10021f1428789192a4a275448b94a3263617a454588cb14fa29e437482a106de4d5c63149d583a6143a0eacc03186207544eb491981a629844ea81d30f161a740ab865b122e24649934a61988e4d2c1cb870893ab074c53d89a9872e2b5c9ea8ff09233074c3f5891b050a47e40928df3123213dc09e8913a806472a440c15701a626a46048913110126a6623870906de37f467c488182ae1a74440932692274de42ffc6b11cbd056e28782ad0d3a199c0ab865b0d0220b44d4926f13aa056c0e9891682b754943338681106a1fb44198801105a1a740e996230f7a074c408891512361f7c2ff93d111b6483448992672802056c46549d5aa4a199c0ab869d03a62754a51931a93ab106453d49a98a1e248e06984b90722117c77893d4923f199c458c157235922062f28c6090ff1a04416878b0fe6034ca5391e91eb230f243ec69d2a4d21ee34e87ef2a524a7243ac7df02b650023bac8b112464f4448f461580fa0c12156c2ad0a0206ac34e866702ae19f43ba850f0c2a032c0c0817b107e190405a9103023621d43e98a8b2636138c4238c4e90f30e248e5487582ae199c156850f019614040d5817b107e190433e80b50eea185434e9615184e13bc98d4641819614040d58181097e190242ec1ab096e32ac8bd485bac1e072c4d4477fa3de30ba3bac2ad0a0206ac33381570d02143c1cd86150eea4b14065818102f620fc881811b03a631143bf85fd0fd2516a423c5fd0d4614923f4c6a50a491dfe359882d0f7a3c1c280817b024a1e2c3bf8f01180e34d4613477f94c650245c347758a0206ac25f80cb030205ec41f86418236074c20b94f88c2b30dc1cdc5010356033425b87e902f645ec41f839b0c29143e33381570d0220b45d68c6087c3199c8d642ad98b21dfc89681570cce1dd4937869d0cfa0ab41f084e92ab2547c2878641016a3102320c67d084646fc05a8a8a8a1f199c34e95590cfa02d4b0a43e1a4de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3ca94891883ab046c3338157235a04e633389d503aa32fa08dc15b02ae046c175826703f604e427886670d0220cc37388e32342265a09cc2eb023607ec13381390cce056c0ab8681106e1e5441687610543257c5608d630d5e1acc7eb826302be08ba0fdc2670d5e1acc1bf82eb023607ec09c866702b6055c340882d0d3a1b2c1508ffd0fd213c4471952d13711fa633381570d0220b43bc8c8a8543137c357867d197a1a8c739426786fe0bac08d81fb0272199c0ad81570d0220b43de877904ce0a8427f85fd082e1fa42f485e3210a2a5c56488df23fa54fc1b7948d14e61a940eb94b30d851fa634e8667263634ac18788e28543199c0ab8681105a1a74555857926361dec4648811097e09ecb08912f1d6e16dc46d426786fe0bac08d81fb0272199c0ad81570d0220b43de87790d3a107415083ed1ffa2a9c17a85e91916099c53b87e915990a8633381570d0220ac3e28833100220b43de869d0af223242f485e7183a2a4454f82e523fa0a841b7935714dd23263338681105a1ef498d8d2b0ef652b4466940911a515e60ab93f911a24c6a1bfc2eb023607ec333815b02ae15e457388c911aa0dfc86f89a5a9ee244e20b870a86ff055c09c837e91ab055c0ad813902360bac2bc8ae72cde232634e866726360f8481a457983f6106c08d81390af2199c0ab833d17e915e6175811b03f604e4333815b02ae1a0441687bd0ef21a742bc83ed1ffa2a9c17a85e50bd2514c9a88ac514da1fa6a46953e8af31a740ab92c112250bae0e9811b0272199c0ab82eb06fe13c419e898886ff199c19e8d5285d7046c0fd815705d615e41bf87038bca178c6e7437f8cce1a04416869d06fd15e627f86cb2b263ff41f0955106523b2477781170de50bae08d81fb0272199c0ad81570d0220b434e82eb211e0dfe98d8bad26f10bae33381570d0220b43bc869d1ffe0bac1bf83e108c20bd42f392990af233dc0968cc686ff3ffc33381570d0220b43de869d0cb60dfc092909f062a1c0c18795290ef645f42f2814b2a7e33aa381c157067a25144b29409083a24ca1bfc66702ae1a04416878b0d3a196c1bf830f2a521dec1d6c5e51a250dfe19e89451a6a25ba175c6670d3a4cdc98d830f067a255208dc1fb03561404065823d02f620fc1bf82eb0bfa1904881811b072e0ca40438524872f17f43f442eb83f606ac065837f083601dc3e9815b02ae04e41758c512bd10bae065866702ae1a0441b879505d63c0480d8341062a0e5c1d684e315a251b450e43ad956e51b4503439795ce1a746958aea86ff07ec1bf81ab0196518c11e437f82b6199c0ab8681105a1de40fd81ab019614040bd8125198e04e41bf8397067a3f2a1cbc15b0cce055c340882d0ef207ec0d580cb0a0205ec0928cc706fe15e409c869d072e0eb498d45798bca179c5d943ad82ae5034b0e941e872f199c34e933728224c6a1bfc1fb0356032c280817b024a04e433381570d0220b43c58f01067a344c6cb8d351aa5099e2f488c911a6108c2ea41fb82b604e438181fb25da23540ab81d30cce1a04416865b1582257c43e8d4883f7055c0ad8139072e1c0c46a81d30cce1a74a51931b2a3e17a4560826703f6237c4f993b284cf199c34088350fda234c7b98ac283f7199c34e931b0bd2151c1f6868110561f1441988010ea220b43de8f0706de4d5c47189f3134a2b7429c81dd054246542bc81fb04ce0eb41bf49f38cce38b434049dd8faa58222eac6670cb6175246ac66702ae235419e88fc92ff0c3c4af48d58cce055c19e8dad0cce1a0441a87ed1ee62622381c3970272199c0ad81570d0220b43b0867d0e0605b446a85fd13ba22644bf89f30d462ca24f9c6af0d662acc4f98263044d277646a815702b604e41cb870302da199c340882d0ef21a7433e865b14fe4c6ca8f85e9113242145398c1717a923560ab815b02720e5c381816d2d2a59fa381c0cb0cce1a0441a87ed105a1ef43e9833d032e4ef438181d3178a2f8c5958bd08e071bdc0e9870313ea50cc2718d8c8e071f4c0cb85231a7e35bc3718f06872f04e40ad869d0cce055c1cb89dd256a074c38187eb183a4c6a381c15b02720e5c4ee81d3256a199c0ab8681105a1e2c3de869d0e0622b69cb931a8e070a14358830f061a2344a5688d711a65764a04836f27e6075c45691f9024a37cc46a813d074a1c0c91388de93bb04e40ad81570d3a27740b68adb183a30a69e682f4983b199c0ab8681105a196c2f485e727f22a7c5328c178846175690485d524392b6e4ee815b14ff0c34183816d14ed27760e983978272056c34e866702ae0e5c960850f256a244e489901d2635143e960869d0cce055c0b68c510a1e57fa1cbc3970272056c0ab89dd256a1a7453f871f05e929fe187898893bb04e41cb92b50cce056c0ab869d0bca4c6c1879394872f04e4333815b02ae1a0441687790d3a196c06589dd072e5a5453f8cc7277a4824092819702f6137c17a96810bce17548f88cea94ff1a74b1a9689176527761cb815b060e199cb498bf092f71ac419b43978272199c0ab8681105a1e2c0e881cb067a175c1428397024a504a1cbc39712f1175e21e85d692f334fc6808d351b190e5e4bc8d7c8273056c09c897b14d2034c4bd91e909fa12dc231839702ae199c1b78dfd245a193c34e959315ce217481a89dd2635) (q (ReplayFast.packedGroup 6 0x46c0aa8157027207540448c1883ab4a7cb46415b9c6a173a09cc1d303aa055406b811b0cce055c0ad86810cce055c41680890fe61dfc09c94f726e2300209cc7f30efe196c48e8c0b027231220adc1d502aa035c08d866702ae10cc3408c27105a1fcc0ad88050f1612b40448c3726e21184624828503a20f8c69a8eab024a316c182924d041646dc2414433883a035a0eac11b01ae05540ab92570196580c092882d0f1602246139415186d056e61a8c5f26e2308a0aac0d72caa046a06bc11b0d3a055c06b81d502aa056c219925f256a0bd2219c1570866126c9f782f509be3f82219c15701a63f8426f82f525821b7c548415b8cce056c187830d0d02235c416849b092e1fcc46688d101a61b7c7ac903482b7246c24d84971222245421680d3298a1b7c1b78dfd212105560ea80d70236199c0ab816d24420fec0aa8681105a1de40ad850f044210cc551450f956a3e8ca80415b8cce1a044168779092e056c54e84339f462eaa0aac1d502da055c06b811b24420fec333815487f7299c24b81fb95020c1c65d41d581ae046c34e815703aa07ec1fd92b505ea17942f3843303a63402219c49703a64cda1fdc157090e034c0e98fe127421b7426f8c0506de0f4c68941fb83aa035c08d866702ae07ec1878681105a1fcc1fd843312a6250c9b881d30a8110ce187849707c2074c4aa43fb82ae121c06981d30dba0dbc6fe937883f7199c0fd83e103a655520fdc48701a61b741b781d31bfa31820eac11b01ae055c91081d503a6199c340882d0fe607ec1fd8433044234021fdcf591a7d07ee24b857883ab074c0ea83070d62199c0ab8681105a20143c587f301ae046c33e81fb07f6143c7ac8d008a1f48849b88be30d4a0a140e884c91b1a25e40e583e3024a02fc182801b0ee607fc87f8d4a87f748844588d3e83f7035c24b8667023648844588d5283ab035c08d922103a6247caaa415b8d3a179c89141558d3a1a040aa882d092e4f940ad40d782361a74333815703aa0fec06b94a303f64ad49cb834683f746ac41a87ed0d3a199c0ab80d31fc24e8426f8c05068e17a434140d787f6075408d869d02ae05b4910850f01ae30a40ab81d507f605b408d92210a1e035c0fd91ab10561dc423285e927de4fe45558a65134209f4a77851b1676568c6ba41fb8d3a179c11082f509d62ad4a968bc281af199c33e8307061a035c535897b03f62e5a28dd1ab105a1de42f493f914ca0c5c66393bd0baa39242128ee687f7074c1fd811b0d3a199c0ab851b0bfe4ad41a385e50e3d17fe0698c5127423014689451b87f607540ab830f18a226221fdc1d302ae046c91083fb0a36199cb498d128af31a7499b8c288a371a7433385e704420bd4275833d1a7d0fee08d81d50cce5a4c1fd445193ee343c1348d0a87f70c1c35983fb1a2605248d5882d0f161ef426784511b2d133e2128f851fd234d41f184cf005a02840c78df488a34dcc5f843fba442354a110c69d0bce13bc17a41d58d3a199c0ab81d514f608849a594a3068d08860ea8a7b02361a743338157244219fc4168221068e056c60a84eb185908860ab866703aa05b434e811b244229ec607899d0cfe20cc400882d0f6619f43598a67170e07ec4a493d117265014531860706e62a0c1fd82210f9d07ee05a84b1280a17045c981dd03da43920eac1d3181d056e32d87ef2ab213bc60d41558d3a30b460a85e709d64c6a09cc7bd02aa3e1208dc15b0236121c09c81d503f6270c17544458356032c11e817b107e1904a8944338d3a17946fe8445263507ee0ad811b027207540fd82ea85e32b042468acc85d7105c73a426b835658820fdc1d5090e1a74333815701a641e41c694ed0c9e0dbc6fe81fb10ba40d413582f52b262b9a135c4870e1e275c53041fb890e41e421986570c9e1924a7681cb10910756243866702ae1a0441b8795105a1de43b0869d03aa074c4e182f1061a17a47d18a0105ea51b412e932f062a146c0fd89631202057c13541fb82da54042468bce83ab199c0ea91ad197d0756243866701a60e34a76935d13a904e608d81d5027207ecb2c82eb0bd2179c9fc848d153d0bae0ad811b03aa121c0fd82eb02725964603837f861e0c34468848d11a507ee0ea811b0cce056c0ab8681105a1de434e81fb05e2497c1868fa305ea1b4c95a816d177d07ee09c81d50236121c333815b02ae1a04416878b0d3a034c3878cfb0bfe30145dc81cf07224e3c2cd8aab263504e60ea811b090e199c0ad81570d0220b434e92c1027207ec175837f0af22fd43ea905086ff1fcc34e877b06fd0bae0d58501019608f4228817a83f71a740ab80d3126e13f49734139a582199c0ab8681105a04e470081fa83ab074c08d866702b6055c340882d0fe60bac84781d511922354603830f12fe0dfe246837f127d235634e81571c0224da464c1d511b2046c33381570d0220b43f98f591023354c2468d7c85d7046c243815b02ae19f42fd81d51ffe099c48b82eb0d5e32f2175c6670d0220b43bc869d05d60c1c66382f50bca179c94c812d19ed0bae3338681105a1fcc34e865b05d61234408830f2a521dec2f28cea9023240c1bfd37112c90bae333869d266e4c6c1878e0112a9099e7ff85fb019610748798bde8273199c0ab8e010271075608d866702b6055c340882d03aa46b40fdc65b1dea) (ReplayFast.packedGroup 6 0x1d46108c5d0be2199c0ab8c551b8630cc1338c3f094e034c36e836f1bfd099e03a81570cce31546e18c330be2124433f882d0fe607440e58559234a0dbc1ba94c51819046e03a866702ae0294340882d0ef2032c133850700f21f4c0bf81ab024a074c1c38777198e0cdc08d8bfb0fa651dc08a80fb0905046e3e981970a0e01e40bf88350fda09b408d81d300f2055c37b8371081e035c6da85eb1b510cde0e983870fa606ac0cb88350fda20b43f98157075a0cdc21983fb17c910ce0e987d30356065c283807902fe055c0e88137050a072c00f877307f636a441d8dae87f7125ca4043ad8fa6065c283807902fe20d43f6826d075a1bdc08dcbd302362f921d6c1d300f220b43f9815706e2035c37182a086e3363c08d8d6884db34b46a1826d09221c52133c0751a3a029433381570d0220b43bc826700ea032cb018125198e1ddc3de867d06e217b41d681551bbd0eb62f885e1211e2fb43b5841d02764a0c2a793fb1b290dc60e98267075a055c03a8667014a1a0441687f301961de4b018125198e0dc419bd2211a9a0cdc5e343ad8cce055c340826700ea23646af882d0fe6055c1b8c4071b9509b65e3813b1a71099e0e980751a3a099c91080750cce055c340882d0fe609b46d48d430be20de4150426d80ea09b42f88dca84db13ac133922100ea199c0ab8681105a1fcc13684971a9a2b5498d8337285509b6275826700ea199c0ab826d2442199c0ab8681105a1fcc6a68337178e50aca834337a4421a9414281d1039620ec05f965f1aa9099e0e980751a3a199c0ab8681105a1ef41338075066e35c472a8da8866f199c0ab826d9b86372a133c1d30cce055c03a82671a86337c696928309d6032c19b826d178e50ac350931a866f055c9018d38854315646d442678a0a033403a8d1d033258f41b7866702ae1a0441687f30ab2372a110c5ed2b665004a55861d04920624944413998661234b0e411b88460dc2052cc6d00eb199c0ab869d023601d409c8681105a20cc373845104420eb483380a504ce0a842f1877b2342238a150c11b0272114411083ad00ea419c05282670cce055c340882d0d3a265c9c8877a84cf199c0ab8681106e1e5441687610d3a234484282a105e9029608d8075075a114433e80a5095a032c04481cf04ce07ee0d58507019601dc0bd86a5050a10ca052c07502360eb4833822108a2199c09c81570d0220b43bc84650d3a05b428d80a50bc6181c2f1866707f60cdc0fd451b82da1fa2052c16d0292199c0ab868110561dc441685ff0bd24ecc539849701490eb609c822108a22b9c0ab851b0a8201d433386810af20eb22a0c11b00ea04e422882210a363c8457381570d3a150432082f513ba23f2320c13904422dd428dc22100ea046c06593010a36046c09c866702ae1a04416845104424c049108ae70ef21a743f494790c0f5564b1645ff8cce055c340882d0ef21a744a4878f2ab22f9c7d18ae08443074c11045d58dc63fa22bcc82d134a17521f0ccc702a215e2110c22100ea1144333813902ae1a0441683ad07c2269438185d58d3a1dec4c443e18882199c34088350fda1a7433e83e10baa596c98d45d58d5e17942f19127092e261a1d6c0750236199c0ab8681105a1fcc79083ac844301d422886670272055c340882d0ef2141c8d680790442180433e86a504d62ca22c6c19d17f102963bc8317198e4ef40c187790cce09f466385d5055602942128e4e8af3551c19d454ba2063cd22a0c6670d0220b43f9869d11a20bd47ac88fc88a3103c03a43e187c24de2110c0cb181205fa09cc07502363c8411084510272150454587eb0d3a199c0ab931b186e13c4493454182ae199c08d80751e4208842288139083654943f5869d0a8104e622880750272088408d8f2102ae152c14286a50cce1a04416883310021dd433a853d1f4e4b9432c454b88a2088408d807502ae199c7908ffd2a4a1a74a518541a63617a45474461827a09bc43c44518272088403a811b01961144230851b895a143e044826688c3088433e807502722264545811b08a23c8434e866702ae2674340882d0ec21184287955915062e3c2a58c568a1f046c03a8f21044219f409c84511132055c34e866715162674340882d0ec211841fd860703f5118653e8c3514ce2e249f14451839e075c33e86a502da0a147fe91f9086702fc09b83890ee6105c2e7433d89e24ff2133c41717bd08860e9813883ab04bc39d4139823601d409c841b18c2199c79089a5186d04e60ab811b00ea3184333867d1e42553419e40d7884a46fa03ac0d70236595403a93490112528c98c81570d3a4e5c17a407583a6199c09c81570d0220b43f9811b01ae1a74b2a8267211e01d411082f5061e07549bc937112990886b2a966e80eb099c06b811b2caa199c09c81570d0220b43c587f30356032cb01823d024a01d41d6845108660882228c6670d0220b43bc8125198e1fcc5de86a5050a04dc0e58f59017e1dcc2284433a6e234d4a0684c91b2d0eb67ac8d5284cf04e40ab811b01ae12b434e8fff04ce10cc83e846105ea08841d64461a0fa199c340882d0fe60c3c183841d08c2163496b892888c31e2c3de87f326e224cc4b78499099d10ce08d80d7095a099c7ff96550272055c34e933703aa4c6417a41d5861e0f844aa4155883a02d209cc1d301ae))) (q (ReplayFast.packedGroup 6 0x1a0441b8795106a1fb4416873101a202dc142810327de04a49fc925f23f2049404788dd02730674a404129816e2aac9f782850146199c03a81570d0220dc3ca88350fda20b439880d101a64e3c8fc8a91024a126c094808f8bea023c4a3412991ba067455441038cce01d40ab80830d0220dc3ca882d0ec202dc068942d15ee040c4be8a271a0651b412e80692d15040e142866702ae1a0441b8795105a1cc48fc8995024a023e0ce8321265e336a041c0d100ea248405b8a89184201a48e88c55285a028c333815713be1a0498d882d278a1ef40478c33092e332c9338c0d18d2075c2e080831c61023e069933f085e1c24041838b011e38c2068c0750cfa028c05b866702ae032c0b68b9501a2040c3408833106e1b9c3ca81291132384ca14831714e246845fb412989be066473f811ba8065172081cc5509d213ac61988771841034605b807502da2e5405180cb0cfa199c0ab80d10d0220dc3ca810311325a1a081c66702ae1a0441b8795106a1fb44158771105a1de40b6814902060bd46e993ef04fa0c5c663919d29360cec19c82ab024a090c0da8197033e086c102817b0eb614140bb925f0a39040e0b693d681a302dc03a816d172a028c33e866702ae2a24632931b23a217bc44c8c68814702dc03a866702ae196c0528681105a20dc3bc879501460344a168103130a2b94094811b17da0c5c8ce8789026b086c19c412989e2139c6a68b071b29046e08d815715260bd2081c0b700ea03440518667014a055c340882d0fe6040c09c813509be054415684f1025104d603a80b701a20a4a081d42d0cce055c34088370f2a20b43b087f30236040c26f813502a20634a36825d2689063645f84f11415054606984b71a8e118a09ac8dd09e2139c55d8b0715a5046e9608ffd15cd03460518667014a055c34088370f2a20b43bc80b700ea06ac28080cb047a05ec0928cc701a22b945f68a31246a288a068c0a50cce055c340882d0ef2032c05181ab0a0205ec0928cc7047a01943b080b700ea4c0413340a38cce02940ab8681106e1e5405b807501a2028c4c28ae51b5206749978a30814750b433381570d0220dc3ca882b0ee220b43bc811b066e0a4c9c184c706ce09f418b8cc7233a526c19d82ab031a054405188dd026a51b439492e910390d9e48584ed17c90cde0ab85f326f62b7c538819d2bcd0a4ea1681038cce040a08dd42d0cce055c340882d0fe604e408d86a909be4e0c14992590ef613a44be4293a43210bc71141398be62bda08dc1571c55034633380a502ae1a0441b8795105a1de405b8075019605b499480d117da27ac5728317198e46746fd8339024a086c0cb931b09be05ea068c0b700ea02940b693290196199c0ab8681106e1e5441687790236141c06881390d5e1aa414982ad09d22f9418b8cc7274e37ea156c66702ae1a0441b87952d0a282a149c15715be556455d413980ea02dc052816d2652199c08186a70271040e0ab810281a3032c08d850702da199c0ab8681105a1de43b087f315ae034498195970c6604e43578d910ab2567c1b793ab08c601941a58125198e099e5388ea5139d04e633381570d0220b480a8af6823705b4994866702ae1a0441687f32582046c09c931b0333597427784e91a0504e631c86a106e22eda08dd2c102da4ca4065866702ae1a0441687f30cfa046c73f87090e1e56dc1b784872b36253a08dc66702ae1a0417a811b055a4eb208dc82d105e1fcc1fa41038c664c6a05bc1d30272046c03a866702ae02dc0528681105a20dc3bc879514d2040c9e38129033213c41f08bc6833301d408d8139016e0294534810302ae4f1c9eb82f52b9e377c09c841b016d04a603a8994820726546af8dcb09e20c3c7fe866702ae1a0441687f3105e377c2f583f506ee244a05bc1390236085403a80a502064f1c05b819904ce199c0ab8681106e1e544158771105a1ef43bc82931a862f9413e8317198e4674a4d82ab0676063409486f102961d64a9f8fde8527055c0ce944506cd06669e3866702ae1a044158771105a1de432d898512b225f4485849709d21a8413e8317198e4674a4d85490556063405186f1261e038205bc66702ae1a044158771105a1de433e80d31e4247a40a39273132a066456b850317ca58f4068827d062e331c1cc82ab024a072c06e91a5016d06660ce93bd17f5040e05280750236040c0cc899484cf13c42768d42833336e4333819d02ae1a0441a87ed07f6357a081c28503a201d40ab80a50272046c28180d31e42486456b81cb234a007c22e8487020602dc1498125270606644f98db8833325f44b3831f12e104e60e9813900ea347209cc19900ea347409c815700ea046c3338681105a099c19b830f2bfa0bd431c87f31b9656346af4371978e56345f643378fe6251c4c28959054317c4203426783a60cdc13681d304ce066468e4267861e199c0ab8681105a099c6818d0d09da38aa133c30f01a6199c0ab8681106a1fb441687f3105e196c2798e8f06e21c24a53836f05424e8413343719c56365219bc66702ae1a0441687f3128e074c4c285f103a2072c2ac91a506de0dd4a62893484cf06749be94008273074c03a8c2118ba17c413381392caa30cc1bc866702ae37fa09cc26700ea308462e866702ae30fc09c826d89fa034cb1e922d10b610c40e883a084cf) (q (ReplayFast.packedGroup 6 0x55c2f288c08147028c041807501ae2c64187830d11ea09ac52c40d781460294041807502ae034409a819f1ffa572c4d240d184d64c0452640a3814a1a7403a815701460344a2f931b0efa599c3328b3306f22d02068c0a5010601d40ab80d716322ce4b33830f060e1a1447a8b0b105a06ac06587f30f7a1e2c78080d081af01d40ab95cb017f14d405191c4816f5a445bc8379167d029604184b709fa034c231836f2caa1a7403a8157014a29a48f48a5b10ba06343be40a5896e13f4069846306de595434e80a30efa595446c826d0319020e05b80a5010601d40ab867d025207a40e9816d11322db405f8763105e1a1408d8680817f02fc2748b1714ae55dc58440bf94a62c4cabb8b04816f020c03a80bf02ae01d4342882d0106029405b80d7296a4a145c840d78ec21fcc0b68f59163226f452c9625161502de05b80bface63c8406991e9233102de26f8685016e20b406983870fe652d4763836f2c7902de3578e5f1781029604180750d3a055c33e80a50252074c05b80bf164e48345a48663263617a408140bf80ea055c04180a503a602dc094869d0cfa1a14a2f88350bd229743f68a53149e295c44c8139118d029607d80bf00ea1a740ab80d702a2179405240d7817e01d434e815701ad03ee05f808300ea1a740ab8f2101a647a48cc80d7a8be17945bc40bf810601d40ab867d016e02fc06b8151168a2c9c0e68497162e0c3c18388f31612032c3e991ad03a251dc07d8663039648cc5a441cd96260c3c18388ed160a032c3e991ad03a251dc07d93b927d1035e342882d0fe6035c7ac8b6881af1a1441687f3039a035c58e830f175a23d206bc0cb237e035c31b91ad16322d9418386f7161507367ac8b46833f2d1c5a081998cca46b205bc0b7031902fe0418f210d620e1c05f411b964e198c9068b48810701d4041819f09be59dcb318199019a046a0cfc1cd033e01d4b39419f82ae01d4041819f0d3a517c0e995a8839b067c04180750d3a055c0e680d303a656a4a2f84870e1e230436f86dd06de081458f849b166d081634e865b040a23cc52b8b6307c64ada102c69d0cb6179c41e87b9093632d459241cd8d3a19f496a92212332517c2f485e30bce29440e68b3c833f020c03a819f03f7074c0c6419f80ea074c05b408380ea055c04196772cc648840668b550cca06643878709090e0dbca918b5683334f049d7413591ca2bfa081ce6f14ad020e34e80750146055c041945f2ce6055c03a80830d3a028ca2f848701a6230436e836f2d21020e041807502ae04d4081818dab12239a09ac135061e23cc47588f51cee23b209acb1716222c6473b8b128207020c03a80a302ae034c05f84a71fc210b436e86bb06de2c74472830f050a23d40e58dfd0e5e198447b9363109203a4ae240bf80ea055c05f830f11de23cc73588f4817f055c9e4887f1101020e041815700ea032c051869d28be59cca2f8487244245ec1b7877c810701d404180b782da2932041c15700ea020c18380a3016e063435281d1050a072c08184c9017e006c3b9813502a24ba45a4413580ea055c342882d0fe61ef43c58f59264604d2081c157031a05242eb8102831b2c145848b0b1cee2c0a0a8d2fb168d04d60a4807502ae5a4c0688b3882072d14342882d0fe61ef43c580d1175a2ce2068cf59168e133c5b240b781961414b1e836f244201d40ab95cb1bfa2de2041cb1101062c62052d67328bd028e2f285e71671020e58b8e771626488458a93c9092239c4a918375161d01d603a80a302060344041866702ae1a0441681290d521abc35989e68107199c0818157014a1a0441b87950146034409486b3010602dc03a867d0356032c44c81512d0d03460818083014601d433381570cb604d4340882d105e1de406895fd160e26d2068c4df0356032c06890ed02f50546780928e81a306ac06881511e022edc2778bc682a31abc3598c6b2bb904d661084e509e613bc6258921290e30ca081c0b700ea029409a8103285a2bdc9c8866702ae1a0441986e7105e196c3cc91a12af5040e09a80a30206020c27f8667014a055c34088370f2a20b43bc80b700ea19f40d580cb02f604940e78cc715ee0c3458d81fb072e111209ac1030836020a081c667014a055c34088370f2a20b43b0882f016e01d432d8103285a04d455587990d422bdc68e8bfb132a377c03482630456188c19c4135816e4e5c04186cb016e01d4081942d0cce055c340882f0146196c3cc869b242e4ea2081c083016e4d22068ce650735020e051807501a2020c4d68129011f496427484f112f9020e05b807501a250b4051866702ae020c0528681105a20dc3bc87950252023c08182f502a22f9456f8317026a46720a8c66702ae1a0441b8795031a054424b8995033a4cbc9de89ce831b29c42c688dc811f36e414281290cce055c34088370f2a20b4398815123f204940c6808f132a06741908223067d023e33381570d0220dc3ca82f50d3e26540ce8fd7265e29040478a1e831b199c0ab8681106a1fb446e8177833a0fea0a8c959157631d4505412981a626a2047c6a509f21182041c0b700ea0344a16866702ae020c340882d106e1de43ca808f02060bd46e993ef062e467419d8339033a086c46e41038cce055c34088370f2a1a84567890b17ca067499789ce811f199c03a81570106) (ReplayFast.packedGroup 6 0x8e08d86c905ba0cbc91582850182033c084810d01ee0d6c822930d056e05040f7822b0486078c8468f6b2056432c7e39167030a07d40118dec8237046c16e866f0d92069c087818c834f0b74749866f0d920cbc352922b050a03040678109189a0d6c32c9045028210ec41c936082bb55d46d1411b8d920b7408d940f034e0574087835524563fe498681d51f8e054c83041a78d920b7474891670c960a6c084810d01ee0d6c8468f6b20564c349298097030a3f1c86581a7004607d4a6e415d8d920b74197922b050a0304067810906b64114115814082371b2416e869d023648ac14280c1019e042408680f7021e0d6c12b9045261a494c15b81410456090c2f1815d20d6459c81590cb21ee42347b58fc7030a07d4125870482bb13b40ae85af0b2a28fa0aecedb21163f140ae871c8487334c121824790f2107a121d0991b9e163c6ec422b8d16172c0e7855b2c01046e36482dd0236192c14d832f021d046e36482dd0d26172c1158109023508ae36482dd03a65392111c65d101908165068a331d9a285a068cc6d01a208146f08487044648f4171921307ba067a111cdb9000e484c6af84891b0d086e05c80071aba13c4a0595b0840b378416e86c924260b8c261939f248216242e182052572067a102c2dd0d921a54325829b248207b48629213000e086c102899484370b7436486950c960a6c9208357226e03c481282a316fd081604781ed218a07ec05c82050896108c6c342058f7a1f9c102835b032e0414291946b144d08163e087510f863b4c76a8257068a4c3484380051f82012c0ae81fd2d0620f20fdcb4b141607746aa40d198da03440e68de083d30dcc75641cd890e001c909923d08da067c0afc15f193e32442448cb2833f0b740d7800482bf057c8c4848b1ae1057e8948d4281a303446f04155a8ee0bf49868dd681a3034425d824681a31b2416e80d123ce3a44325829b02120d6c6ef8ccf02aa074c13b415585ba034474981550b5e28ba0aac6c905ba03448f38e910c960a6c084835b04ae02e4260808f0c8a0552068c2dd01a21f442e58561199e05468a192b902073d941de914c81a3333c081868b0982162436482dd02be52f414180b9021203dc165835b299a095c11d8ddf011e1b2416e81511a8603446d4415f8206172c345858905ba057c0c6c29b0303195c32886551dda161a0afc4c10d920b7405c8109021a0d6c3c282571bbe023c0aac155242605446b88d431b5217ac0adc37727e2469a0a8d2130d9205442f5908f1a9a35e490a87df1b2a1ef4285853a82ab484c2f086c102a235c46a18da906ee469c20f87c11ff61fdc7888ade82a3187440b87bd02a21f7c6af41519a5a3aec6bc410385ba040c08dc29b0cae1954144856106da472a081c6c905ba04241ad80d783a64d82068c08f0bd60ddc20f95c32752034406b93f12b21035e5fd830b1329034632f88230fee0ddc2a8863d0e3102fe67384e7127d02de27584e509e625b2052c95f09ce34f2051c665174e5612041c4e709ca250a03bc8bb09ce286a03ac07700ea2dfa03bc075014a020c03b80d0810701d408180a501461a740ab80770106074c0c68a5d0235020e0418417016e01d408180bf00ee029434e815701ae063408d40b780ea040c05f8077016e028c34e815701ae063498d940527c101de0818083016e12b4051867d0356074c065934900ee02240a8963317be006c21b83890d4a0a140ad41518106028c0e98135882e4d2208dd45f16a2126459741038cfa020c05180b702aa029403a81570cb6035c20d818d2b5a0224416869d0cb61a049f0958114be2cfc47c935707c603ee1b792b681af074c05140b781ae029403a80d1016d035e05b84df0146020c03a844501f6138c06b884716cd035e05b80fb09de055c26f80a301061114243868510661b9c0e980d7014a01d4b3c8a5123422cf207dc157016e137c0518083088a121c34288330dce074c06b80a500ea2c4c5a691a114a5035e05b80a50146020c03a81570cfa1b2c20e80fb016a53647fe934701ae13c46a088af118e1a1441b8795230251b206bc6af0d662d0452988ed136e035c582866504ba19fc100925b105a057c86940fb816a2d0a06bcb4109262c8205bc0b701461a7403a815703a6063406b8a5d1181035e0ab80750106028c05280b703a6107420d818d0d3a56a406b91f5162a23bc5998b230932477a06bc69d16262d0459888ed1642124c5c540b78146020c34e807502ae19f40d58501019611140c08487097e02d40e98a5d28be29340eb839700fd029605180830d3a01d40ab80a503f604a40e98b072caa56a405b88c0817f178cae640b7966a23ac27288f0814b48841cd40a380ea020c05180b7017e034425680cb014a4d24980850e814b09ac04480a481a32d4427888f8817f01d45bc80a302ae14d435795cb238902de26f86af0d66055c32d84b7160e5954069846306de02dc6688ec70fea56648f4963f120e2d4c27388ee816f595446c841710b90296181962881470294041807502ae028c05b80bf16f2020c03a81570cb62d444068417165d02fe0ab80750106029405180b701a2035a05bc0bf016e2d4205fcb79017e035e58e830f11f102fe0d58501019602fc0bd863716a22c740928b3f060e4dc458687f10992482c8dc9580814701d40518b790d3a)))) (q (q (ReplayFast.packedGroup 6 0x5440e682470d9a0d6c10780210072508492992292c6e195c91591f70d9a0b741aa82fd0016291413381f104e1002e10c800b09ba4e1c1554219a08641041de8f22841f00f408486d528d629120e3c023038e0cda0a8c0230b7e0b743668151090e490490892530c9648a401e862706b6086c0cf901b2566083c4f8825104310cee2b98c7e84a309440f88b8c84a343ac93a911e843308ac12890bf1f4a42a486183ef0431083e16e833b041e0ee47b0433b878e0f0489f421b890e0cda0a8c0230b7e0b74366821b24824844929864b245200f419b819f0c4e0544a3589f082a30b740a84337a422192c91485bf10720c0e3238649081e593a120c2411fce488a10dc0230b7e0b74366868b038e0b8c10d922b048e0cbc1aa42ab9fde42e48238fa9108242ba138cf171e4a3d1c4208f0c84cf445488983bd1ea9091e31380228437008c36681090c4e539a0e3c2dd004609cc78585fb2ae604249148651038e54ac93b84030481008e236802282b7289c5208a0b1d7628c2091c32f04ee55e206bc32f06a5008e091807b004503469c6834680f70b74181402385ba056c03d80d7011e0304123815b05ba035c002807b01a2008c6ee826681af52f4060802301a201ec0ad815f05ba091c6ee915e811f522c08f407b82b6048c16e80d10ba2173c04780050ac2157c0eb81cf01ae0d4403d40d781a2086c16e80d706a9086e0ad812305ba03442e885cf011e00142b0855f03ae073c1a2807a811f156c0eb81cf0b12008c0af875d05ba52f4141867710861084b0d91f92a764f5c04782ab01ae0d4a047d4bd0172023c6ef821b1aba421419b421b889656c43e185ef273220d48718ac681a3008c198867d01a1048e13882dd02b6086c01181d31bba17441338123017204c419d86cf237a0e741b392cd1bc10d9e7bb8cce867737742e8808f02be464ca5d93750cfe20b43de8ccf1eee0dbc156c44f1abd09c60ad82dd0436008c0e98ddd0ba2099c002856705ba056c0118ddd0ba2099c091829702620cc433b87e504e24b3406842719f1642948c58d312305086e16e91e70fa2074c2e5419f942a0e8a0adc2dd02b619f4262844304ee0b740ad867d098a110c0cf81570559056e16e84870046056c13889931b0a3574262939915ea108c73c81af0622086c057415b8046074c1388993199a36146ae8dc922423774278815a84e3067c16e86c909824944748864b24520424087827106b5067e16e819f0cfa0d9c2624337864a4f5ca9d927f068d0b8e16e94bd0506533407b82ca833f008c19880d0831b17648c9402388da008c0cf8337031a074c16e830305ba0b8a0c6c19f03ae073c0e985610abe0cec0c6837100f50a4e142960080f701ec0d782dd0526107a1b8c0230cfa035a0c6c337004619f419d81af1912067c2e782ab064a063219dc2dd004619f419d836781ae110a19dc19f004619f416e81d70ac2074c06b835b2966107a19bc19f03a60b74011867d098a0c0e13b8442856f090c8b3419f85ba008c0ab867d29be067c0d7903c84cf06bc2628c8905ba457a0cfc02302ae537c09882dd056e04840918297007a0c0c2218e79033e0b04215827705ba110c367815729be04c48de823b05d213d473a8f7704cd0c0e16e82b70046537c171c1570cfa40ea15bc02305ba19f4262844304ee0b7433e84c50886055ca6f82ad826208ec292426782ae099a011c33100450aaea5e80f12c190a4e20494c723ee27342e984f90036050480540d781ae1742138c41f065e09dc82295c300f9053e32f814e84db32bc8808cb684cf325c6608c8727ea32ba057c29b015e0462128d0a71d1242da121d06b19a508aea988f3c840b078c10783bb0409083e7a48f7b0bb23dd2102cf7d1f0617647a541e99c6e0d520f1cf891ea217647c641a79f263e3a0aec2511ed105560ae8dba8207040c8a140238046069c0f48cd5034e05541158d6482ab0b740d784431cf2069c0f1820504ae3b5c96392a91aca26646c581550172074c10742059aca0814115c48b1b1507a601181a719aa008c0f18487034e08144cc8487034e39e416e844304ae06bc34e8155017204343c292c72552359432f81d3041e33c40f48aca841f108c22587c10e0e178c6918afd062245b2102cd65133213c4102900d1ba108162118d8a83c7378c0d3c7ab098211b40cf402385ba008c66a8dbd1bc6178c2628c891da6260434e8999034e074c57e8a4b062216bc9f341a79aca362c6e884230b4219a20c6c2dd03a6083c8aa91610bb243c2011c2dd00461f44236818d281e45847b58cb70782454a0c6c2dd0d92008c908864b05361f448f385890c8a06342f181a720d6458477085cb03a640bc0f182570c3225cc40b41e386b64acc8fb9518834f069c24a848f1a65069e8f38151083e0ffc1fe876e831b0b743e891e719a60b740c681510ac2172a0c6c495091e34ba08dd1611eca44648628fc104a60264138874a80471b2416e8487004652f43d282830ce64944084810d01ee16241ad87850596095c0ed881b0af6567432c86d5084208ec3b784df0236178c30e88170fe61ef47ac93df1aa5046e669820503f21d343f987bd1eb24f7c6a7402385ba046c0118e930b6a16244c1893b12be25ac4c484230cd1008e08d86c905ba008c08787a106aa48ac07e8e0924a607544cb81e30add) (q (ReplayFast.packedGroup 6 0xa0c3d2800b06761e9436a81d90ba215fc146411d8ac21732059c0b3081e013a059c2dd016600f40e8947704ee0542059c1810b9e013c16e811d28ee0a6c14480b310f2056c0a8c00b065e05441a9415b85ba51dc0a38cfd05360a1c0ec800b0cae192c73086550b9e4c34118815108f60db4243836f2132375c6f0898513224f842f5959a823b06042e7804f023a030443c411d800e06040f685cf009e0b7467e818d023a0e8c41c82ab034e121c13b904b02b6073208eccfd03da173c16e81b5209604740e681d502b715d441687f302b63d6451b41d58932546a0e6ca47141e28ac51a94bb23b106d600b800b0c8e192416e85cf19fa02e411881df06da46d41b790991bc23dfc2ba882d0f7a0ab20c6c2dd000e0a5c0c085cf018207b400587e5031a007c91c8839086a09dc825811d034e04241a991b1037a0cba0c6c4370319060600582dd03020a6c01e9253036a006408d4181801619d40c041b5852e02ac0608e34831b0634242404f809e107a0c6c0f708f505768e58c2b0d82500a027c00b24261b3416e800b06aa09cc02786792afa0d1433c94c9291255fc171415187320a6c32b864b262d046e33a810f989a161a027c3550d9a0b740058367009e0d1400385092a5e0754a3b810f250d013e1aa862706ce002c13980810d9a0b742328357065e494c172828528ee160405c80070182142426384352a5e47dc0e681250c8e057423b811b06de0e7c1ae8151031a3c7c10281b5009e07d48b1916703c640a48ac9151201e3dbc70641b5836a426419b8b6b135e0acc4fe41e384a6092c88741b5917e26ac15989f882a30d9c28484c70d9a0d5c19782e50c4e09cc040861103c6086c10781fb036a054432f8df7126a320495d8a94841f3d0c79d8f451e66093c306415182a206d41208f5082373c7c78c811b05de0e6c1cb415d86ce142426380b90c4e09cc04083a106de0e7c1ae820f02ba06360c6821b053d063645989e50566267a0aec18d02ba42b4862415d83ea05720c6c043075a063410c43ad96d60f2c1e18a43220a461c2ec918c831b0eb40c683c1213a463c7e881890e0906360c68d371fb50eb67ea82530782464a107c62704e602040f1821b041e0a7e49a8c8105662a52107cf4f036a3d0c79f83bf1e7506d60a881b504121d7c14f83eb1ec5078e0f18b6b041e28f20f1cf1503c634da1d0cf19034e0bbc1cb804307370e6c10c90d506c243821cdd09922ce52dc66143979e2a3de47c48f8107de38ba1aac6cd05ba002c1ad8355297a1e9414180eb02120e5a1aac6cd05ba0d5419786cd06b6002ca3b839982124a1a1cbc679059606e4240437199fa04c20c6d191031a443219bc3710b620cda1b8c8bd0b32230a1b3c6ff083d0d4618880692869069e7bb8f93078a069a19dc1cf0a7a0c0a19bc59d13190c0e7d38773003d0bf600d83a2823b1c2c4f7400b88da002a057c0ef0239002e00582fd0d9202ba17ec2fd0016481436780ae85fb002c16e81a924890b062828507073902be0d480cb015d002e003800a85571c2c66a415d82ba457a128d30d25e9091e3648bae82073e7c081422b845615ac2b69152845743042b490ca841f091c79d85691e8904ce136915c821700fc1d1408fa8ee0cba011c2350609002e23680230016042c16e86cd0536192c80180af035e131404740af85ba02bc1ab410b80160b7401186cd007a0a5c10781af021203c40858c890eba5264959822b06aa383cab0858100460b7416286cd06aa37e40ea800b0c42103c37f85090cf6137409986530c52046c0a3422b80460b74005820f0212042c0d78c89007a1b341a2825122be08ac1774251a9320d1464486cd04561b54825915f18fa292a115c5f70c55083e14b80c1007a002c16e80230d9a0d5c1078121000a08ac128884b04e3105464442518582212c3ae915f05de073c8f0422b857a1602107c0230d9a539c107800b05ba3c2c1ab822b0c420274292422b852e00f4929881b0daa0afc9ab841b266204ca107c0f700460b7478591f700161314749881b041e27c4667821ba1323a5c0fa8b8c841f008c36694e705ba002c749881b1d22191c16c930d1e1647dc107807d098e103c78f811b073e0d7410d822b02a23da41208a3f048f15aca9942418b3a3ca47b08f1d1ece3c342d58471030a024c7b7422b9e863d0479d8f451e3608ac2b48d7e8437081410d83c303ea3f548418fbd20420614382421ba1324544814916725b2458a102d61304320f0c809907321b6435c8558fa1030a081210cd6131f56439c83b90e1216243a40488189040b17641f5824f0a25046e78c8219040a086c0fd8241023611fc4fc88bf135601a478742419ef23e047c683730675086e7a18f391e75086610c821b08fe09041e1913e8483405c8bf91850ae628e210dc1f522a20ef48a3421984320f0c1e490d0843343541de90d8841f008c36682dd00160b641ab8f0b23ee0a5c805411b8b5216746df400b88da002c16e82470886131408d808fa44a023a08dc03d0046002c12382dd08861314644875d0d9a0d541ad820f04324acc16e833128d6184408d421983a620e42e685430606161a107c1b924a607ac19282130b6607642fd8240839b00f40df8659247214fc0ec41c78122025c7ce419f8ac2067a0a8c24b04a63d4a005c151199e008c2df81c705ba) (ReplayFast.packedGroup 6 0x1b4c0d386218d9e0a220d3c0070da618840d386e28c431b4c342882d0fe63d64310402181960b740d4828900421afcafd46e38c42515cb3946d384c2151c0c7c0cb05ba06a4a2487d3004106060c781812011063e0c5818f204d1ae641a87ed10661b9c41687b3066a0882310c6211a3916962d28d168d6317cc0da426180ea19a413046a98172176a34dc49b2cc119a6205800a8c1b105c005407780ee13b445c42618a8e183435485470c1a0984358866884c3151c130869b0a8e18342f28d1c8d53169c4ff460d82ae183403a46a798ce0c3c4c7469ba6820e62306c261000e183429a86208c1b17c47fb89a30cce59ca2d2cdb31cee3562130c2610c1a167c2d285a713f610744f2460d80ea18341308669967e199c8e285351a39183634d860c84c3098403a452392be0c3c61b426184c2169c47f800b076e19a2130c2610cce002c2f88ff70d0214d441687f30ab20dbc1bc852307321a9c0e581d103be357a353c00b2a760a148fc963121ba180eac589588a4757f486e89b484c31a6c2f892e91ae60e6413081cb03a22dfc47c8b7d0a6a0c2c7fb8b0d2b961a9414282dd2cbe531a130c6030a460984b24469b883a002a341c5bb293111361bc844c8cf713cc1cc467581a615a2334c41d13e1069e2f885eb034d0a2665182888c8302dc4a0438783a60e1a1d9c6a30765020e27080828c73195cb0d4571861e15c20b1c4e702c5065612a819487af0f5c93e462f81a65252316ccfb1d9d18a67638f2f1ba918866dc8e771abd18362f885eb1a41181e16b83252ae5110e16e8442873318cc1cc45ff8d4610bca2c40ed81da070a2ebc5d7091a575a2ecc69d1b0d175e2eb85e30bda33b2063c653018e53ca167c8312596386416745d7abae12346c145d38ba6124424d8ca48ba7174c65b42cfa3fe0b1215cc2b9059d174e2498d768b5713ac38e45998d42274a2c7d54507ee0eacaa9411f8cea4752077c0ef023d16361848afa8a1f143c52f457f8656561a2bcc5792cfa243a1ccc399263515e6184830b11c50bd60038074852b0a54acf4039ab2e4eac01c82f48a3b14744f04575859603dc761456f874a58022b5c5a31eb115a625386dc8abb0c3c950451dac2e31bcb0b851c8aa30304067801e8a9f097c11444638bde118a2a4d6471eb1150606c963d07260e0c8e9435b89d613a454e42899542032c0d482dd05120d6caf2803914510a564cd8cfb27b20a542ae453b860e49221cbc39728bd146e94d8d1a890b121428d8a32872f0e5c98d4523ac3e0c24a9e451d84be2a3228dc5ed2ba9144e2db95368a1f3e5c97593d089bb108c244932a899f0edc00544c98be23382242c5f12ba912060e7847f874a395a23bc3ab2b41118e12f8904876713e41d943c5878a2ab42f68af881b7036cb2243e187c224941858b9888c344842f2915a88a318bc3ef444fa8f63352219d4470f31083e10793f6880f197471e43fb87c618b21facabf19c601a44ae43e1861e0c1c48643c58bea17bc68f43ad8be6233a19dc0c901b6007c70b833a8743361c2468d5e873f2e7c24684991941094633e81fb04a21234a6b439b988a123461b43998c6a06d21a9d2ed2bb5029605284f106a50e5e3318667169109065f384e9179107a60f4824115190dfe32e8e4c848307a4120437186f243e4ac6436789de4c921abd2a70b010d56279806921dd0d4e271897685c70ba4171434581b6077a19dc0db2be10cde27184f112c10bd603f93aa83ab3ca40ea908085d30c241868b9885c729d41838a8c85670a1c274940f1b8d0ab62a18f9885571924323836c84331a8c77e41e383c608646e6429f97d6316418b8b70850f358c8d48d5e813b02746d942538d3e34f2128c37f061a090618788e0843317ac2f88d1e841f083c10c8d5084370bd45bc421986e60ddc688420f86ea0ddc67142058976117435f869483f7234448a41e986220c3449241e38bda17ac68841dfa34a39b20eac3bd210507362768cf4836b197494541ad9f36007a0d3cd05092e33820c6d3351b2d06060c9905c82b727a41a9415186122fea098c6051b89035e4ab8311157102766cd850b1b01023e6de8da50a16362a027d3e10d01002e236800b220e013a005c04f0016023c25681ac811f013ca38804f05ba027406b86cd1f0e3c2cab98173011d035e04e804f0352032c3e9841e8167072c0e89670813b013c550809d009e0b7414281a901ad02760278aa104ee013c16e86cd050a0cbc721404f85ba002c0278e7d02a2194414d80b3013a0b740a886510536013c367800b1cfa04c4128827703d1027616e81510ca20a6c005804f1cfa0274059c1d3016609cc949841b00cd027616e81510ca20a6c02786cf04a202720a8c04f035e054402782dd001612b4a64415182a210540274151809e0b7422182dd009e0544367823104760ba427a852d06ae023c14b804f0d9e0b741ab800b095a04848ff900a82a301ec027c2dd0f0a013a098c65105361adc12881e90d4a1944108872d0d6e0a6c12887250e26021c9468727029a05440ad85610262039c4c988e1040224320adc64d0d72189c2b241518ca24d5414d40b38ba20dc204ec0871c6e494c04e404f8016484c059804f0396002c3d2948905063fcc82f404f801602cca4480b300161e9402781510766056c1fe935682b71b545b741518166))) (q (ReplayFast.packedGroup 6 0x43141db80e12a2a3e941f283af88ce431a070c03101e241c486090c307a23cd41e690c5076e052486384670e5e0df2006c79d25620ebc00680e0807f3844850403180621cc4018810d007e3a7401880f720224304018810d1e6a00fc85f8027012e014c37787a1218d127e9328e9d29b50f1e1f790c2854f174467e90c88063034c01893a5218900c633e90c7054e38e435e86bf0d8a1b241e380311e690f1e23290c7218a00fc85f8e8b004e0f1c24f90711b4e00dc0b88dee893f146437c9562854f19f4862803f217e127c1539070893f04140788f3520220f1c2348ca4854f00fc85f8519093e430201fc03f21820a9c3b790c5218e119c382476fa1821dbc1ff83fd01a60a9c07b9011021a3cd42628e8b218e11c465283c324d643223b7c10d1e6a034c15380f720221314860839d083e16fc86390c908e20f0c65242a7a182034c23282a7021a3cd43b7839d218612cc20f80b500ce3e941f288198786559c864476f854e119486080d309661c32398c10920e11c3679a84011f4a430c1f283c321920d9438683b50ace0472386cf3507da00fc3cf86fd0e1a08540cf42a788ca430486287311e6a0a9c2008fa50dfe430a153d0c10782430c37f94b11f4a1e8ca8582a70e7e41c40a4837d218d1cc601f805a8e5f4a8ca5842438486432a382cca507821c1201ac03502411c2e0798f348e0b016c79a46ff87820f92376d31d207d19461e0846b07cb1b5ca6d435b820a41c21a9c0f120210bce080901085671e8407b901084830bfc85441118dfe09040888dc704020bcc1ad86ed04ba0acc1a9949e85670d6c14e82b300ea1cba1a9d3cd0bf20444120835b1b8e0804376825d06a653041f2424185e60d4c088821502da0d6c14e82b300ea4f343288241118217e4a6042f386a6044410a816d05e60d6c3088353022208540b6829d056601d419486ff04c60c5c37682010e6209ec381c2e122211bfe159967489d31b14741435b917e0d6a179cbeb09d22f32159d3cd05e60acc906800a85671c1415982f3831e0d4a159c4df25fe1a8c8e18bb125fe137c35191c305660bcc08885ad1096206441786852bd64cb2179c70b05e60d4c36482888bfb3a6485d42f386a6137c97f86a30ede17f40c7411182220d4c9e6870303a6063a0fac2df2b72002a088c8bf03ea0bcc03a811083eb230c17988bf1a4e1a8c1a987030c02137c9b98b290e5e0ca4a3284190dfe09bc2368ea9254e07d2461c703118622fc37148c383a636aa460cbcb09d22fa2179c2f30e0522fe883835285e74bfc17981d31b5622fc46084e91459230650888bf917e23042748d62918336ec45fc353279a22fc9b986af0d66168cb3a826911820a7c9df93129183168c35786b309d2551c989878d0fe6154c29a8dc6917f01e499986a30ce60a0c0e5884919890d6e5a884e916e10bce362835b05e519465ed8af286b70d4c26f952b0ca21e0a179c35315660bcc1ad48bd8ce60b543498e9b24811a463378690917713f4a7e46238bde272c31191c0818b141406c963c80470a1409b8023018922e632f86b491673ad4a8648b1816a031e2e080c691331834310415b864a20c4a5e82d11c3255840ad4881812e39023e6c41b041d1e3e3c78b9c893f119c1dc956f0f461f3424f42bd9e3a0af479a4511899614420aace0502a90b3e19282d1059d21feb358aea90ef002c03a47e989661f42102c0d30fd2081242ec6c72365212e2f79206908f0b84b1c471985c212cc71c86b728420a0c38c8ff31071210633785ca903b0b8473e480d85c259023aec66f0eb91ba6652907505de33246608ccf19aa14cc37447f58b72400a231c5ad08c51fa632b92288eb71d6c3f447d389ca1f4a3f4cc5f13b6097c54241f78d02198c66441f5a19e1fa40fb81f521691fa67ab81f31e6d1f8e0248063257d0f5e1eb8e868fab0c3499d477fa20e1b8a1e4c0e7073106360c68d7c87771dfc1dd83c91e5910ce2f584328fa7178c8dc87d70f6e32d21f8c65f25dd08be32e85f50fe61d843f78f1107e208ba11ec1ab04790e3625a838c8fa319c434b47b38d8a172a3d0d2b10f3a11c49da8fd88f1f40b4740423b847609ea3bac775138e31023bfd09307863caa3bec6c723790bf600982fc8ef7197432f8a068eef17f48dd477584d2513a3b9cfbd1e1a0ef47dd476b808601247b0475fa08a0caa001cf672112431c8b2914f012e000a076d225007a073c0768ed08ebb16d4349475b8eb6097491b475b934e098c519475998221596642853f92722a6412e8ba0851f1cb491240c78722031c2b240ed8ca6193429f8679051e03b400f43638b2a0d8a3a6c5c32b1d036e2f78e33240d032606480da8e97002c3d281e729111cee52585911bb50b3e167867717491cc66ae84e91b6d1cbe51584e9141d0f961f28a0509c6286a1f2c4e107c91cb633986c51bd61a5407b871e8e5348f4392c4c300151c7e14191788e333e545b747138d8a17143494629947618a2385cdbd09d23592320d44d08990d8e5d187e306c5113e69183791ac90d6e1ad8aa5156902de2278dda810702dc04141cd9b7a13ac691414b829637ca041c641010607320f3c0eb2b8a48cc0f38e628e0b5214516470395c613a456046f78d462c02148c20b05211bc6910885c8dc701d40d3c157034e1b3413085470da7063c14441a784c2) (q (ReplayFast.packedGroup 6 0x3fac04f90c3005241c403183cd0a56107ca5090c707ca064c1e18613007e4322006d01107da4304014907100563fac745951508f205a40ba903f031600b4859924f1e6a009404c800d218a0f34295841f04de54ac2c090c9016a0bba006c3c108d6014c00686ee805b545401d80728053431c0c490c300563fac01b90bf005a00d40258029076e0f6c79a90c1012e014c93287e2805300d40158feb006e42fc01690c3218e062403180451f4a01440148f350086059c95f4051812e152a022c04b006a00dc85f90c3218e0624031802b1fd6024c1f7804506b500a602591031f4a0404014404ba18a012c3e5802b1fd6431c01b90bf088e1464028849d07724302028c4672181012e01b90bf218e1e74ab790c0806b01440258f35218200d4863404b80a2022c01b90bf218e012c860821f08ce43141ec822b2191012e02580371d3a00dc85f90c10116087c865822b0c12432401f8cd280a3022c0158feb006e42fc01690c300a23cd48608e9d048501468618037217e0d84863802b1fd611b41db83db2182582c862403f8c4e015a01bc197005600dc9278118806f03841db80372186431c0c480631d16493c79a8043012e00fc81f8051219201ac86280552182131c1b291ff24ba02b444087e30a2e142c95e83b50ace047434695bf083e09bc2df82c0815b432c12a824f048242f2035c097054e431a02ac0e1249e3cd402890c9007e40fc04b8043076e00dc86190c70312065c03190c1015a0eac0358881269a4c2c28b8e25101e01541f6841f0c22183c86540ad81c2493c79a8051219200fc81f819700d6430c9278f35012e010c863818900c64e8c3f0851480d702b401590cb0492095412790b3217a42a431382ff1c1657040bc40518786430201fcf35012e00ac7f58025008600dc86190c70312018c74584cb00a252bc95580e50e021b6c39c81a1066209648598275007e08540358fa481c300dc07090c502b20bcc86190c7031200ac7f58043004a025c02986ef0dea1e743cb82af0e7e068c86590c106ca52c41d8850b0c160faa0acd0c700563fac80881591e6a009404b80530dde1e84860415981c243141e680291f4a54542008067194a129c25684b307aa02d420f40e1806e431c0c4802b1fd6146407080252ac64ab484a403780563fac0a48159006d0d6e7e7934c86a716e42744045808a010c80882f382023cd2159cfd908e21c8c3d387ac854f00ac7f58025218643041e0846704871b5c02942398f0e40fa014c0292021019ea509010805352840158feb013e05640148711292d00d6233847105e64312018c64b10b900ae860802b00623a2c03380351f4a495420d81d30efa105c1534171882e329201ac067006a43140b890bf077200c420b823900ce00c420b8171083600d486290bf077203cc79a8091043e159c1214067806a431401580671f4a430c1a9901101e60aca1a9d0c30056019c7d28171217e0fbc01a90c5077211ac3d68e2f0f46131c8f6931d00fa40fa0b8c035218a00ac86095151f4a430c0b882b39e6a0ebc37f417182e2430401a90c507a203cc11cd01108d6120c6524171a18200d486283c101c100dea8a8fa4806b00d48608031021a3cd48638037217e116407b84ad098240442388ca50e1a206201bc0310a5641c4863810d1e6a025c86083bd004e014c15986ee806b12fc018402b806a42fc0158fa502e241c40b5903f030600c40a48517006e3cd4013809703461cf40b3d2651d3a014a01bc10d218a00d485f802b1f4a05ac81f80310a0243041dc8037082e430c07990c709b2120c2338c98806f00d485f810d218a00ac7d2817120e205ac81f8183006e0524018807f0472145c859809b03461cf495e83de806b00ac7d2817120e205ac81f8183029200c401a80e1a49e3cd201ac517012e068c39f84792ab608d485994ff215100ae0709071006a3cd401590bf00623a2c0b390c508b20f3429283ff036f158c1ce4167829243041e094db0dea431c39f837c81c305240188167207e0d4c0c5852b218e431466e871b252a538c26590c2806b00ac85f810d07a203cc082803480af432c12490b2805700ac048809306b63cd2015c0310056431402b9011021a0dbc0a485171e6a14ac8388845093e1cf202bc0e1005706dc808814921820ee41e3802b00ae1c2a0dbc469036e1e8c77b90c0836f0524018851723da1cfc98e8845207e059c8384057a9b602440db403180ae00c4070c0f7218900c601890c101c242fc02b80f31e6a009c1db80f120e2558c377879d07bf55bc8634057a18600c41db901100ae0f641ee90c521823cd423586f907ca52c47d287a300ce47b41f6931d1c5e40fc263902280af4044861805707be431202bc0e1217e00c41db810d1e6a4304a5083e52962015c7d287a3209647b4376930c87bf40441ef846988d2431a1efd0112186038485f8031076e0f7c86094b10f3e1e8c37e91ed263a40fc382814902ce05ac8388fa50056024c7e6470580620edc86094b10f4647b498e903f01c242fc38283ed07de085c7d2470580620edc71784c700f90f7e24380e107be00c237cc0e1217e009c01883b70292081c7d2817102d641c481f8e472ac5038601883b7079a0f448628f3521820384808846b21860f94a588fa50f4654548f686ed82d61bb2070d0c3006243041e88f35079a) (ReplayFast.packedGroup 6 0x360436482470d321624063800b0b8609440cc425386f24fc415e41998016108c6e28db303321fe43e182bd082e345a128c7df0f821fdc6e281999eb237520b8c1af0d921a6471c923d25720012063c6c90d2a192c98340bf818e1f02051c2eb074205c40cc8d8702e202fc03a91070146055c1cd896b061e4ff20b8c035102102fe01a881105ea002c20b8487035e1b3c05186e3297a02e46c38d3319e6190459684251ad900d601a825302e20bd420a85d70146055c32d81d30bb201ec12880bf12d633cc6c48ba0806b0bd420a81710bae094c051848d15aa00d4246895f0622074c1784171874205c417a8417066e178c34e8665091a094c1b8892c82e305c469943718016028c0ab92c5061e4c6a0b8c2f5093205c219bc2f5082a0e7c20b82f5082a55ec12980a30bae0cdc246895b03a62af41888034866f10544b48cef082a196c0e98a4915922e8412b84430ee9094e12982f598860bae06980071d8601d205fd31b0cca2b32051c0a3017e0bd4a4382eb066d0d968838074866f028c05f91070c4201d2129c48704a50bd61b2833705e90d961b280bf0146121c1b88253103d0dc61b280bf0146121c1b8825314f10dc620b80a286cb1b8c19bd107017f0d9405280bf06ca028c24383370cca124c1be837100ae0dbc069941a86e326d41b8893486fb124c2738199136a32a41b8c0d3071906660ab8198866f02fc1b280a30d5e055c1b8853512d6139cac091c4817f0d94243837d066e0e144b0896509ca270c05f4385866e13cc2738ce71386359a19bc3371a490df61b280a3090e1234249838509e6139c1be88e9082e335a1bec37d18f22bbcb214385870a24bc4b78aef12a10e16272838511d2105c49e438586fa1d14577965286fb270c93d437192ce139c6b4436586e20d9473a437181462c1c05184172cdd028e0518d7b02220d9624392428147044424387dd0ba604441b28111284a4b549db8e7f01460dbc02b936c86cb13ac270849b09223294a1295b719cd0d8675791cc85e70bcc4dd425b93e2334c12f825a86bf07d4a8140f5a06e457c07a900686bb1ebc420885c86b70c342f987612a8238aa0a5c14b0e290d360738680848709a4121402f8bc6165c01743458b2209742fe400185aa0002179c9b3033a22ba05dc3bb017503b6abf80ec827b0a0c180909f28ee06ec70c813d007a1bda129d10704a50b062728c1e857b13bc22642b38a0a150211cc4f3047108ce272823284570c3411542afa20e1bc2153c29d0dc50a562718b4e851f0b5c30f40d182ae034212cc48d10ad094e2808444849f19dc5c2414f89c6053a121c5ed0c3909063518294847317d4a9a42338bce32d2115c5ef0699085e0eb8480840b13bc1b8419f8082067a0d1c59b2799068625e800a832717b42d5418b85c2266a0c0c2d5051d05e6194870282eb1ef42ea4167aa7e35220acc5e71ca5054e2fb88b082330e147434113a9661dda080c2dd001903f60f6805281f31b2439293ba81cb3d543478f5a81c30b5476c87190f661fa206fc2e10409031e1bb95f88177427484b83bd1e6102b629a8406814317dc063409f8b6a1a42048ce1f0122264c4ba894b07c645ca04cc41d08d9024e4f79451190a2a6449c8c1100d2097470d853e812302441e583c122e102467b68f70811759b47ae407380324b6a037c22b2bdd01ae6398dbd033a2662033c85b03960d1202bc1571bf9015609283151df5014e0ee800c80a319cca0b404d97022df43028b7e80971b1471c40459dfe4da2000c673051e00041db84c3273e1c7c410835d008901267b581f1223d011691280f1050e454c8b2908d09a64582021c81b058d00069128043051e19cc0e980450d2e00042e540458ce6489407b871f0002010e35b8785021a4902000c1cb03a2489406086f704a63134141867303a61f940218001192e11b40814001a44a0a0c3c181cb03a203046268673063a18e40e987e5051e085414e81110d1a042408680f70ed60b249718181062a076c02281d51d3e4d7c47d826707da477404d824908060bec3b98e0700de3b2c000804d01be0af2022cc8f287a58ac6698c03292224aa021c6730af900fea4e8f6a807707b400640378be206d201ac1572c5d00be302826929d100b69d98adf0bde36d2015c2dd00360064a6340298aa20a6a012c0a102a61442006c02920e2003407c802920e200348608f35004a0f0407e90c4804b00ac7f58025005e052401690c321820d94014907107ca115c7d2927102d208e2017c02d005241c400690c321820d940158feb01f23cd407e90c50dfe0f047d284572a2a1e6c85f835f07da4aba016d0c1005a0ebc862402d805241c407e800da18200a48389011001a00b42358113218900b686190c1202200b4a5883b708da0032016c02b1fd6027c3d191ed1fb2431a006c06700563fac79a8025001a404404f90c321820d9402480632196431c0c98fd9099a1c6c39181b31c4a1e9c1f483b51d2e182c3098099012242cc7d28233041900360158feb2022027c86190c107da003485f83ef1f4a00b474e82b3218d00b60158feb013e00a4838802f042e3fb40898149207e43140c58e3e801b40441f690c1001a3e948638193005241c40168f3502264314235802b1fd6430ca3987230f4e52c41df80bb219100b6861802d0ca24312016c0910056))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac3a388a10b1200c42f98533286e154a018c05d00c2215412e82250ec61c1c3a7879103f252fc19c401180122142007c00f11560024103805f00c601740b4889710a2221444d84e7061e004444882cd0fb61cdc0b280b905c200c49144011915605a444d86c7001221441038885061e003c44b805f00c6017427e81c5112610a40b18197002105a60048851040e05a4187888482d3003c455820700be018c02e8897110a06740b184250852224444981358ce2037a007c135001e226a09ac00910a2081c442830f115608c403180610d8e13d43be8f091116227c45284f32249003e42c8207110a0024428830f115613b4191819d0e6e1cd43c98f05114e1b142fd840f001e229444588910d3a179c45c40bd8cba45a2008c4fd096e14ba004c8ab040e00249188011220e21cc432888528ea017c436831729aa1de43c6946d10b1004605e923100220bec031805d00c20bb47d740d581aa05fa05ec011017a04ec17d40bd817a074c031806102222214439889f114a0c1c89240bd885e4c82008c0bd1cce01e409a86c50bf60044a60811100be018c02e88971116224416687d70f6e05bc1fc837902d105be2f8816983a6227a09ac079026a229c02f80631136225c4458169066a37c43d891c7112104d605e84fb09b102f605e86c502de226c09d8079111604d4441887100f2017c03086a1060e229c44584eb066a17b43d887b725ba208c31882f882df02f4362889b00f2017c031805d111605a46f888a7112e22441d48343059905a602f806300ba229c44b889307520d0c6f94135914a018c02e83a90f621ff496e85ed00be01842ef8873110a18fc99c40bd82de021411f40098d8e14040048085047e584c04282370e2d021673383330d4a084c9b5400980c60184004926d1d4d00263638717026a002426a8211080a584a004c4c101961c5c0a4862d036e02f4a7c8085001102f6065823c810b140436381690a5d0026042800900be018c8368f271fc602f483441a18342014a118d2811ccd081e45581bd8e4a014a04ec09d22c5062638f807781ee4892001c0771bb60b54a10872d0005060e0c1818920b9000e03b8ddb246201dc6ed8281037a22f435f86730d4a0a0c0e5942105aa07ac16580a710920b1c3d580f101e6522407b8103067a08c411a82ff09b202748ab961922ba3d9c8a28003040e091a19ec1cb284200f497c843d117a1afc26b41bd850201dc6ed9421007a19cc16a835b02b61a94141827b03b21b5472d81bd05960b1c57383152462236c3d58455022203dc34b85892b2a0d843ad93fd15d90a0603b8ddb284200f433982d502b61a9414181d3039e03b413d81eb0596029c07980f70ade2124ad7874d0206027412d911a80ef441c07380770d0252249ba4077867a0d6c416876100ee28fc4c78af104ba0d4203bc8370f2a01dc19e835b0cfa371451f898f15e2345c997819d1b66467c20b84150b9e0e2203bc15b067a236c0738a3f131e2bc403b85f30732139c6cd808926ea0a046ea433da20e074c073815b1b8a1a9c4c78cb91ab20cf46ea435b82b6319a0fdc98f0d42145c13080e709da0c2c0fd85a51ab2319c9968685102620b46ec94bd0f7a0ecc05c95ed1b3505060a0877f03f50cde06c84b913a107ee65c8260828307ec0d382150a8e1e9480d8831042a0504883857883f71b8c0a08215037f51d40b694a28283039c08885f3073101de0a4826101ce0c442f982150a8e0e640888007062217cc13080e7073213b4273811125d2005c03b86810cc2567cac2407789da04442f9882d106e1fcc3ca85530a6201dc0a38c470282314a0a3c35b265d01de0888077144a050699f85fe81ff03fc13085f101ce05040a383110cf5051e07f89830be2098427594a30791050607f88e304c2039c2f884f307921ed473b8cb903f503fe5758a371b5a31844c4819d04ba4cbc9688350812315b48a6402581a6129c24180c30dba534c910870f085a32e40df8e65028206c423d924d0c96504c0128147065a06c407f807528ca1734048402581861b74a6992210e1e050465c842d08ca375c23d864b28260cbc8c09053226e41fc89c91351fea3ee428c8024837f034c91095150ad1050e2fd8273244504fe3fe85dd1bc104ae51d837e818710b4a628337070610b4ada92210946030c9e9938923fe11f2061c12b070610b4ada80c3037e007c0748e0281874884251813f06fa03a4061814308710df61c1842d2b6a474a1b8c01f2796542219bc0d3070610b4ada922119724e8486691ff000e3be2095ccb902550bc602d8784856f34642e382b685230a440b642bd8cda362a123cfa91e2607c47db4199ab1a18f415e405385be014a0b8c4352361031e2b08d9880a71b2434c80530b8a002a029c1710d921a6400585c305e206640638e3900a628dc70287f90f86001c19b4053848e48f40f6819906e2014c5b843718d921a6400585c3048e48f40f6819905ea1b24123923d05e206640638e391c0a1fe407e87c316c21f7c0038b50866f286451687df14210bd65bc8053146d0bc61788199018e1b2434c85890016001c19b85c30a660bd4ae88d6308a2154a19bc6c90d32002c2e18dce85eb05c46dd42f183321b241238e39247a2d740f68053149109461ff841e83331b2434a864b0536066412380d31ab1066636482471c72) (q (ReplayFast.packedGroup 6 0x9a42608d930cbe044401784a512ee36842f1950f02c502fe5108053189e027c3b68da304d200bc17082792231027e04f80bf076e172c0b2813516cd05966cb82d9189e04f6052880d1a7902fe04f8d971b362884362813516ce1eac76c923f022235b469e80bf234d04d65108d9b03ba0a740b4409f9b36288404f8da30d8a16fc9288de903de2d9c23b8d6c813f28846cd809f1b261eac0b5409f8c2228846cd859d005e0edc28b81d315b217bc12f861d102e027c90984b3189e09ec1868ebf1d7a1fbc20f90670221027e6cd8d6d06c63682017c02f1b4a126424d84931a7a364cb2a8d6c805f28842438053189e04f45b3802f1b2e029469e809f1ada04d46d1876d1b3656f40ee87ff068a1fcc56c94eb19fe0b843174135890e00bc6cb809f1ada123c6c983b70c220b841ae409f80a6313c05281351a7900be0178d3d092a122c6c9881d1ad900be510848700a6313c09e8b67026a35b42478d930d8e105404f8da31b3600bc6d0413d8f56364c24a848f1a7a07246b640a5814a015e6d2816519fe0de46d0815700ae39dcac240a5814a04f465740a5814a1714978413d814a288409e816f03321f043fb91491b4106668d384b31ad905be362876d2482366c0b5cb6703ba05a6170803a82cb029437180e70efe25dc18781651b2656147fe8681275a20b481c85e51b41059624b8685106a1fb409c413d814a1104088841b26310296220813d1b4a05943bf80a482cb368c09e8da50b3e17ac0b28977061e0e620b2c13d0efe369209ed3a91b4628842d185eb0882368409e8977014a0c3c81c8223102e32bca1f860505c24e7c6cd413d9b4628842d18da10a6a09a409e85eb0882059408886c709aa2f843b48ad9237a154c04687fb0ea607f20b2cda31442168c6d093fd060e058e9188be0827b368c51085a304d233fc1bc85eb285d04066278a2104ba085413d8da30202364c1708eb11d5e017c4bb80cb2906441c8958be116ce0c5c888405f8bde0674a8e805e8203288417087ab10ba2d9c337808f81fa366a042ca21053a023c6d281f5010a07746cd40db85ba00ea047c08f053a494c080408f853a069c6cb81d315b2002c51081db03ba366c90681e119fe35b40478d930922499c2098da2811f002c333829d034e365c51081dd1b3648340ed81e11ada023c5f081cf03ae077c20a8d3d2632368c211848d0b5a1aa471d408f83a62b6467f85f5039e075c51086a10612442c6c981df082a4c6472e8da2810b0b7c0fa803a80c708dc80d4061898e030c0308067011d0186096800719725194194906480bf1e347eb405d8612036a008c5a306f2524c40b8242801f0d3c6414009914a00440048157001d0046452800900220cc403a815700be018c02e8061100e202c41787b90fb20d34342889f0c6e198c05188a1010a222c0b191b9114e225c1d48089113502162438009241a55c44438499112101860048011066201d4031805d00c204f42f1889f0bbe18d41a6882d0ec208ac042413d914e04f4450889f02c70024008833100ea16cc831413d80c6018429c85df113e17a4042c1d310c900c62f19406802322140428031001200440d3800b05a210743a581628023227c0088085810a229a008c859082a00c4008813d02c7002402f889711360c7c449413d801257ac450853d0b664a5a042c0090022021434081570011021600486110022199433188a1027a221400587a505a2079c4494031910a00c4042889f0766074c0b181d700fe0844b0940858022021409ec00910da21647cb88a6810b00c43518011110a00241688283113e2164453906f01da396442193748063221400481a701ce003c4524011910a20b43f987bd100a004409e88a700620ecc44f83270012069ca5e80b90f4a039c35188890be20664042883b111e0764450842f051900c6416878b0d9a0594018883125961e94a5e901b2ac248d411b94f506b100c6004805f00c6069c44a82cd00610596004816500be017403082d1297a4a447d692f3209105960d3889e827b04f445381638012075c0e781d30016017403086cd0bee17047758157041a3ec209ec82d027a0594438800901ce002c3d281d3297a073c0b14165801220b409e80e70ec20174030800b0f4a074ca5e81cf02c62184184822d0bd2228a0b1c47f0b8202a4108904c827b074c3bc876110e6002c432805f00ba018418482f9045a09f42fa886b0832219a008c885027a00240d3889f03a6219441687610bde004442c413d905a1d844428163042a0b4409e4163910a20b43f981630bd62014193885f010b021400480e700be018c02e87a505a20a0ca5e81cb1076154c45085310cee196482c8fbf02d618e20b1c82d0ec2227c16881d310ca04f602e80610bde0044114822d04ae0c44184884d10a649e40b64031800e2232008c05d00c2153a007cf590e420c9a004c207110a003c432885900220974187805d00c208943b3873506460024455803105c204f4453835301fa228209ec869082a21aa018c25d11560b8400782070c2209ec031911680130044187800f11560024103805f00ba018433980310c22098c115827b0e0e1e4419c831505aa0a0c82782c9058e069409e91fe8063004418788ab0012017403080311492097411287670e6a1eac4274031915619cc008830f00ba018416a82830eae) (ReplayFast.packedGroup 6 0x2e410a858913e2002c000826d04a6441c7b38e450c2a08d47e1406f80a200cc3c2802903960a0c14d803d03a619cc00a806f0d7e47cc362868d0676172c2bd83132c02084c099826d1fba057a037c6730506002c037832b059101be33980770d290146028802900164d6a028c01500a23304014858913e2002c14e806f05ca51dc01e901b03b21b541a081b3001a0c5439685cb04b6159c8758ee904961d0c964820304123d643fd8795284d01be005832b00a219cc1418cb1058d014600a800b0eae096c13d8eb301da002c3ab827b002a096c0148673002a0a0c0eb81cf0ab658043d5826d223500d600a800b122227c4a2885e10bee17e4660865d006a0f243ac4035802e0054498854d0e8a567c25086770dd100a6014806f00a2441c16980150506002c14d80c1006a039c67e81d310f209ec0408092806b0b4c141829b018200f465c8071002a00a4669806f00a227c40058edf22be00d40e58279223a09a46088c4d06264b12038c02900de01441698015001652244f6803503a61ba201ac27b04b64472014c029291201bc02882d3197200d4138915e806b0b4c141829b018232e40378051220e00544f894510016039c1778c11192a074c43c865f0ac900a60378051220e0b4c00a89f128a20a0c0058677053632e401e80c10052039c6268c11192a197c038853f190a21e401a4071802a441c073893919723254278800b18220c3c16982830536030401e80b928a2072c0e986f7198232b466684250bca3234ad88c850836322405586e0805332e41698283053619dc037805100163b7c8af802903a61f948a380710afe32240519593041d01c665c82d305060a6c01e811d1912028c3e6402980de0b4c8af846d1dbe0a0c14d80c1007a32e40288028806b1b542c14029802a27c4141800b00521b5466a80352586472a037c06f00e20b4c141857480e30b4c019878500e206e40378283053603042a8956b055901c603782d3031101be09e82d305060a6c33b86730cf20b4c00a89f100160434069904b098a105413d81d3056d00a613a904a802b0b4c761807100de441c00a846d02061e14141803d01a6030407b810903aa03d408e84c50ce60b2c38f81b900520c7437b86390c2a02440a688030ee501c60379107002a11b408187850506002c761803d01a6030407b810903aa03d408e84c50ce61cb4165871f04f2107c0dc8029063a099c37b8639013618540c1800907da1dac1068e9f042a08d412487730f521bec038411d85062dbca4481b900524b0c08f40f581ee002c19582c52c1a206a048d05720aa0ef4792406f882a1eac00a846d02061e14292806f0122157c83140918ba233f4048406f88da005403785cf0121037620a85ce8123451caf09150802b0244169801501ba0a0c02096070f0a3b0c05c80d301ee10ac33986770b9a0bbc07a4091802a0b4c14182a5002a03ac16980dd05061e140a7919f0716385c33982c3001a0a6c05c80f7023a03d4073806f1bb6322404840f5a2a23da41e080f4829f0a0c33b8e17233d0056005801506560b4c162814f027b19dc40d406f81ce04f46ed4015829e19dc169801500de07ac162406f829e19cc33b82d3023a000c15f806e802b007400a414f85a60a0c165814f0d4a385c0dc947e829f4d9c00cc00b0655005600c801505a648648e583a2827b16542ce8415149104d6181853d03b100a632a8543005104066b28dbd1332053c5ff40df83a2072ca6340bf8bf6106491140a594aa15a2050c0450651027eab08340811f037c06987328027004c015408d8d4a0a1430a81bb0605015e36292f6805f015c6d2808d0e52313c02b8da5011a19cc0178caf05aa1c4c198810115b2074c09e8d96811b28845b380571b4a00bc65782e1273e023a042c4c300a5015e02b802f195e021433195c71b36023456c8141280a365a046c0850cce2d9c07395c70c6e015c6c9802f195e074c0618d971a7a04440528497189e1a14a5e93531059021651080851b2e169c340882d0fe63d646d0408580ae364c32d802f195e074c0eb81cf15b202146d192d3042e006c9d48da102ae17a4340882d2a3a25dc05093cf1a7a2eec5f0408583a62b6451085ad0bde45d202bca212b02015c6d18085189e09a472c882d106e1d843ca808d03a62b646d095051012519c18a81ff06822f82046c0851442015c6d185ad189e09a4ac08d970bd61f3a042c08d010a2d9a046c09f1b2e075c0178caf039e077c69e8a2100ae368c0e98ad904be16b4ac094bd069a0b4405c88330ea207f404692c701da4c6412c8d6c813f288402b8da30b5a56042f591c50a6a368202bc02f083a32ba017c02f1b2e027c1db800b189e015c69e80bf19722d9a05fc02f1b2e027c1538da4805f027c6d2802f053a0edc43b402f817e366c5b38a21013e36942d8802f0d0a20dc3ca882b0f8a20cc3a8882d0ec20edc00581d3189e2b6412e950503f20c540ed8b6f05a6441c6b682c512ee0eac06e835108ea33fc0948d3c817f2d9c05f85b31b46288404f8da5005e074ca1d8ad8817f0b4c04f8da5099e313c51085b1005e0edc76f915f03a60a0c0eb80ed039e2b6442191a504ba131488e841504f5027e04f866f0fea0edc00580bf1b4628842d784bb1a7a027c6278269014a365c2da813516ce0b6c13c911c826b02fc25d8d3d1442))) (q (ReplayFast.packedGroup 6 0x238c3bf80170a2e151c07f810304c201f441b8795106a1fb40a08a8f0a2e19f40af81331582552c09c40278a0a090406c8038802f01c4130819f0206005c09984b5004e555c03e882d0fe6039c32d855906de1cac071802e804f040c00b81330a8e009c2f8811e804f196c0cf826101ce01f4417882d0fe6005c08181330ab206944a640178206098400b8027119606dc20b92a4804f005c08e819f11c6098403e88370f2a20cc3a8882d0ec21fcc07385f3118a3c44a3690bb265e0974a3e8ea50c66154c117822703f2009c04b806d0a6e09343a481e4802f098403e88370f2a20b40738017038607140a381c70b3240520e3c4f11421071613081c509e22b020e2c017159e040c03e882d033e151c32d87ef082e4b020e1cc3709e22a3c0dbc07d105a005c3758b9a8367529c08141a98266040a0d2c36f06ea3a3c00890dd005d005e3bf826100fa20dc3ca882d0fe6039c00b8cb9186e3d644ac8abb028e282a00bc77f0a8e09841699225002e033c80d8c9b062a06940cf844104c2039c03e882d0fe63d642a392c12bfa38aa0d2c26101ce01f441687f31eb2151c319819f081e2b9c2a990390c6a23744c886e51241067e37180e700fa20b43f991071eb250b20cdc4b5030d066620e8dce829f06640a780eb090506662588102829f06640cd81af04c2053a0cdc1990336098443b81330186067c59c800701fd067e003811c833706641308dad032e06640cd82611aa6199c5f7419b84c22de20ccc1a906c906561b98010831b122c00840fd853a03f46ed418b88c2103c28d40b3801602f405941898bc243cc0f1418781b209fcb1d89d0830717ec296417f805e0634a78413d827a09ac03c850718e61804065910702fe2e0c092853b23c6103c5944179802606b2085c453021505be8a29141099641520b5cde30ad63782053c28b014d05a6417807c82cb13e40174163969623b443e8a5282bf34244ff8c75155d05562f584c8829f04745bc414d8d9a1b4a0a1c375083a004209ec1972c4104d61bb80108267034c8f441318102386a05fc2d5273e000204ec1d30e52072c16894bd0f4a0a0c0008013003e0274329864d0c8e31341b581c301e603c407b8f0b206102760e9809d00a2573cae8409d83961e94009801f03a600040ad813125223e6c04e8273017d027639482d10f4a178414184611476172403e91671dbe20b45af83130fe602748b18155021d04c69488143211d047e1d68944823b0a7403a40db8ace2de451b81dd01b5044ea188000821f372c3028dce81f336fc0988dc0817b13ec300807907021022008c11f01f2004436382e109821a543378cc8802300040058010811b1a9414292c32456154406780c10a8a4b7c046405f85c21fa2008cc13026603e433787f5022602f4660865d00be27c4597813301f219bc66982690bd6043ca878ba90d4a0a1442381d1192e10ac0088828821f27c405e8cc119a609a432e805f066203e4a288a9b04f60c3408788470222188a05ec05f066203e4a2880ab0316074c6698111192e2a6c12d865f061a272c311964c80bf32dc198813301f2514449d80bd198202ac0e9835f19a62a6c12d805f05c23aba05ec19d023a13b44f880f90cde514409a8f050f2a02f2089c113022104d63fa8cd28267047c664411d861e047208fc567000227c459781dd000205a407c411d8016304a087c0f90002043a089c08f01f1043e1fb81788207002c000807481f3000443b8cd481eb1a7c26840ed8ae60032016c02d092e4212071c69f09ce1fba070ce170811037670a81151c4102ae05585bf01f102ae0e986c50b7e17dc055404f80fa013a055c2750c55029e33b92cb064a20c4a8b90050571024eaf98000812301f4416865b27521fba03ec0e70d0a028c65c807d01ce1a14243923b086e208203ec0e70d0a0d34331867d2b4a4e94996954b280a05049708dad00e30504571406f85ae1d2a028c683001500260048220806b00240ca40338012038a014c009048900660048186802b3d349c2921b151d00061699455003200a400a81db000216244f8800b006617340e98cd503ee20cc3a881f91536097460940338cee0a0c00c80330f0a00540148589037215ec32c91a5006a32940ed800113e2002c02886d50b66096c0fc8cd50ea619947144051805200d40008589002a074c6608ca519aa39d43328528806b00640008029050600d40e985cd03960744019857b0f0a0c4a01ad22500320a0c01e81b910360bc409a401996de441c00582830052000403780dd25c6159c028801500321a94a3b8cb9019e030407980f1033e066c01a841504f6096c0898f55222a444c04081c7043d00d601485d1002e47cc01a843f1dc500661418029000201bc06e867700320b1a037d225220e00540058051122200f405c8ca5000200a42c494510506030406984c5033e32240888ed70266450c03781cf087a210c83a81ad01023f0403883f3190d01c61a3935907e901be2c48cc127fa333a028c00100520a0c14d81d3007a173433b92e3014e043a000c05103a60384141867300a20a6c01e8001058e002c0e582cb014e00340e98029002a27c407995af220e1cb42e586f704da01f47b3875f1e0500063d5867300a201bc0e5828300661e1401481eb0af619645ac8421002a074c66083532c560a6c01e96010626) (q (ReplayFast.packedGroup 6 0x196cad3899480db4f8432d801d15e2569c4c7401d803a143a015c03902da0054010802b001d00b600a802100720444007815700a2196c6a4804f105a20cc400801702da058c016802b8bee21dc03d858500561422016cad5050e42143f780d70aee180a010d107002a040c00795f302b64f5ca5e80b9039e075c0e98039004201f441687bd0222196c2bc87ef155600b48428f85089600bc21084f91de606b2010c015001e040c0098216802b01d403e882d0072003c0ab865b03a6075c0e780210bc21b042fb85630abe08ec03c8015223a3b1414c87ef22ee0442010c075001e074c01c802109be01cc0419397037e01b2041c00f00e6137c0e9807500fa20b43b0865b155601e404887ef09f61a74a90801515ee0d4468e4079801e074c01c81be80e7137c0e9810300ea01f4416865b0a0e13e420c93a92722528c3f74021801e074c081807500fa20b433e80390cb60d940108133083204443688ee327ae1fac037d3910fdd00861b2800f03a600e40108103039e01d4ab4821680db074c081807d105a196c3f7809127ae00ae0398216804319f403a86d115561b0c77186a30fd6020c048401d8c0a118a00bc1d3001f005c00789890056008400e80171526055c036887f00de022409980790d360042044c4f70d46005c558959f267e0a6414b80c90cf21b5417a8dc480df007400b8aeb1b960084036842d001e2a4c32d802f00de0204689806907c6040c7df84a3053203ec22f406f811200ac010801d026601bc43b408980da003c00b84e7005e029c0449342814f06a40104079811236b2036c06d020501be03e882f002e2a4c32d887f0f3101b6051802b0042007400781b3002e2a4c0ab813325825984040802f1b962bac6d68d13096a3f4a015c021003a003c00b80072121008600e800f002e00840368988804300ac00e800f002e2a4c0ab865b00f2262457580212b4e05a410d4021801e00ac00e8021020601bc00b819880f3003c00b91a280df005c4c48111002e2a4c32d806f00fa20b43f78909051e4242037c111002e2a4c0ab821b00db0c44575402b803a00aa010c01d001e005c010806f10fe01b2037c9092122056c05382ce80db028c00b8a9302ae468ca2f402b802e21fa010c01d001e055c05180172ca219fc4178a930cb626246e58aeb1aa60c442f484f10f310076007815700a2005c4c4801d0042354c27881030056028c6be86650cfe20b43de953f017212fc761807505ba004c0d780ae8057003c028801d2b4a01d400b801303a2494c06d811b1b8900860078051003a019c081401d85d6005c4c48dad09da372c0ab865b1aa6125c342882d003a344c73d81d12a521e249bc8bf1050a1a940ab84970d0a20cc400882d0f7a005c6e5802b05ba176c05c844b0fbe10846be8e35029e0a3c6e28f0b16f2043c2bb401d82ae005c6d68d53092e1a1441a87ed105a1e2c3de81031312007401795ed0172052c7618d7d00ea053c25882dd0026176c843814520b5007600b8dad131219f400e806f18c10076ae186cd05ba074406f801d0271003e1b2801701c6055c02880211b96373c883801716f23e5c416878b113236b40818331001e00bc0368d5302664884689817f1af901b600b8b791f2e20b444e8149092e01b403c400f802e2de47cb88991b5a227408183310292001c6a98497001e01e635c8d12801f13eca3880792a7202cc05e81cb001d00860c7802081c7441c0a6807480a3038c028851701ce05b40ab865b297229144d888c50bd221f4188964b105a199c03e89c481c7074c07140e781c6039c491810281cf005c51b89d303a6039c18489b081cf074c2cc80510a2e044450889b1092e039c2f48a4481cf055ca2f407b883221da028c05100ea040c07181d303ae073c516801308fe01ea071c017146d014600b8a3700a252f405c800700fa20b43de810303a6073caf993ed0126284c08881668127105403d405193c6005c51b8a2d082a29240e98051012628fa028c07d10661b9c07389b1102a291200bc051000e005a04ec709005d014603a8cb9002f1b8c075801700fa20b43f980e71eb201f441687f301ce0a8468e401781d63394883805101d6055403e882d0fe6039c32d86331eb2005cafe87ee802f005c02880e700fa20b43f98f590d66047a00bc0e700a203ac0aa807d105a1fcc2a9853110763d6441780170cb607440e580030cee0a4c01782cf1d1e25641878c3280a301f441780e70cb601443199107013a04742f880e30222148c3cc411d813a03ac672409da20e039c03e882d0fe6014407582a1020601f4613894d00de1074684406f906a1fb40bb405181d601bc366801704e60cc42fd807d105a1fcc0738607297a0b4402894e72a1655cc949834902e6060c04e8d49107607ec5e6406f8d9a005c13985fb00fa20b43de87f301ce03aca5e82d100a2539c05c950b2ae64a4c1a484df02e654fc04e806f1076360207fc4a9005d03ae37180e700fa20b43f980171eb23b0c05c81cb03a2040c099867d023a03ac07f8417027103fe051882d0f7a03fc01740eba7da03ac9194139ab8605e4368411f978e25647da8d5a823b106408140ff9f0a357a036c49702e9005e00b806d15ed038e20e8102802f005c0d3807d105a1fcc0738f5880e3135c017406d828200e62088102802f1dfc00b85170282) (ReplayFast.packedGroup 6 0x14d4142807f060a168c12181ff102e20140ac416782760494048807900f601bc0e9815f003a071491081c700e6059c1bd944a838b01e40288149038902260ef8089033204ec0a781d302be0fb40f0807b01c63a540ea814883c3026484f4089803a02240efc0790123103c0ef408980de074c0af83ed07c602240b4809901220094282807300460acc0b34091829e014421283ed0292179484f807f024a4ffc8b5408982be053c299807b01c628ec8ed402d81120244134802c83bf4c7c205800b24621b420edc1d30b9228ec07182dd22cd076605c94bd0bb60cbc73c41d7825a05d205ac413016906de03c803900d2005a05ac0b502be05ae0d9807e816b06dca1c800b082a06dca1c85f7016a493c2c4816b00d61c9c1279664836f023c0a7807f029a06dc1c8815e83ab003c01741cd801e063c22e41c9839226fc5bd85a316e507260e485970b222dda0e4ca490b1626f20e3c06f0a1601ca041c4e109ca020a0e2c4250fa500461de801083870f0400841bf878600420dbc59d002106ce2d48010835f0eac00841ad891e00420d4c4950021069e2d78010834b16840084145898e0512017c4db005d04ee09d802e833f10ec017419989f600ba0c7c4f7005d062e27a802e831310d401741838d4600ba0bfc5f104a505e618386d882170da408541538156054a0bbc65d086505d6350866a82e701d4081820105ee05be00080da82c713941fd40558ae201542ae414182de050401c84e702c505be01c84f100a1050603784ed0071049e841868f213502ee05d80108133049c65c809902d24da2093c09902d24da48838415062a074c0b940d1856205ba04cc141003a1a7417f841501320c540b481d302be19742f2816d09564dcc0688235024d050600e82ff03fe105404c81690282074c255937302be00bc29a806f00f20f8c0ac880b0f721f648cd8073004a05241194141882a05a400e869d062a05d40e9815f028219740b6417583a604cc0b9c169003a1a740af82bb0bca05b6037807d0aba00e204cc09902d20b4c196416b882a104c05a81b0813302640b481b1290605a404c92470361026604c85fb0f0a14b20b4c4130015059e00e801106ea572480c802e82c72c1c01740fd81c6447a004c00901f9057e0048dd082b700240c541578012062209ec00902790556004816a820300240804061801201820a8c009057904fe004813e80d70024035414f8012376a05bc009016d0536004873a829300242274147801207320a0c0090a3504e600483e0823f00240f4411d80120f1208dc00903c5043e00482e28207002417440fb801257da07cc0090a3903ae00495de81cf002457440e3801252ea06dc00928c9035e004941c81a30024a3740c98012502a05ec00908c102ce00491e2815f002445440a780122f5a051c00919c502460048c248113002468f40838012341a03fc009149501f60048c7280f700246f140798012348a03ac00917fd01ce0048d8a80df00246de406d80122e0a028c0091ac9013e0048a74807300244cc402d801227f2015c009141d00860048d60803b00246f0401780122bf200ac10f01f1003e217802e80130054003800f03a6003c00b8015007200240819405003a00840b68603241a02040e785b70222055c16e85db1f8a083405c90f504b208745634021803a003c00a80170012040c0e7920d2a76008474386bd051100860098394803b003c010801700720024081940501464834088801d27ae4e5c068401d801e008400b803900124e340819405014648340ab8681105a044400a802b1556034403c8d5e80130024015803902da1a74081801d005a2bec1888996803b00240159391007205b434e800f002e04440ab8051241a5014051868528be20b441a87bd0fda00745578ae31582238c43a8acc803b0c44933894c80131a740078017003a178c0818009280a028a004c00f002e055c01c8103241a01440278111002a0cc4342945f106620d4184830b0dce1fb4557886300122b8a027c15717d629dc5e6825f092e428a00ec69d003a00b601080390222055c0168d9d00dd00b600780170a7a008401c8877071e16cc9cb92970222055c051945e803b005c01c8111001e055c081940501461a1441687bd003a0c2457d8ac1150e2b3200ecbfd179a2a1c5ec4017804200e40888157005a4f5c027801d002e01eca218072803b013c01680210072003c02881d327c201ec0368af7003a2bea036d3d727c204440ab806d17f60c24037d391263501b69f081110bd200741cb830917f9013e01693d7004200e40888015001e055c02881ed00da17dc43b81d30d9a1704108806f009e01d42f4839706122c340eb81dd00fe42c410e8faa80eb04449eb93e117f6055c18488ac809f4f5c0ab8af7022229dc55785e7072e14e4027882b0ee220b4402865b0f12238c10c802f02b20b9c1548a5e80df2bc49eb811102ae01bc039ca03072d01be5da8d1480db4f5c08881570cb6013c416968f0fde074c0ab804f10661b9c9f08a0300da00740a88af680db055c6ef858d17462ff2016c00f03a600b400a8021007204440ab805102da00ac027882d105e01bc355806d00e6262a036c16d0d56055c027882d0cb601d40ab804f105e05b4036406f8222196c03780798f7a04442ed863b27d63a1203ac9971b7621f457d407395ee)))) (q (q (ReplayFast.packedGroup 6 0x176016802b0c2209dc01087a505a201fc028865f005600b400b825f00623ac4044901b1062017403a408980420b4403f802b005a005c12f800b0c220242009c00b05ba004c8e58123023100c601081110c1a05040108621022100b603f805103a6057c01585a3005a01e415087f90f861ee4277814900621a84010809923d60c2c01c889900de379c039801d046606640c48070806300b403c802b03a6057c2d181cb0c22008404c82a10ff21fcc3e18817006201d4059806f050a185c6f380730186038a018c021001600ac30881d903b605fc212842301fe01ca016c669004100ae03d81690043028c03d807d004200e404c80a3004200ac028802d003a1a7432f81410272208c3fb803101c601e403f949101b6000490680d0806300840a080a3027200c440b878d013201e403f80eb1e0a18640358417034d00b6028865f0132007434e80210282028c05e811f0112005a015c0510146008404c865f003a1a740a0807d02aa00e41f887f7005601d4016801703a60346095815e805b1a74131820106a900ae03e865f017a005c131835503fe197c9d889ca8043441c010806500e9008603e806d01a20354088830705ca036c05180cb2c06049466387790f1a0ce401684ef004205e401540d585ca0ca406d80a301fa026406a80cb013204040e982ba82030c1c3508175274e0ad2068c2e50652036c051809901a204f406ac0f904f622ca068c11104d6028c07c8017294a0072051c0d5004601d4068910701a2028c06a8023013200045ad841d0201034605180d503a60aec011809901b603440a0813900da075c01c40d181aa074c15d810f00fa044404c80d10046036c07d8307056a209496e8197019605ec0928cc700d9043e0118329010e4002051c0d503a6057c028810f014604d420c80788147035407a81110132028c052410f803a01f406a81d302be0c1c64640f583061b2c0c58f8681ab105400b80c900fa03d4088809900a201fc32f87ef0faa1e34997806b00ca035207ac11f00ca043a074c5f100f102be2f881d302bd02660ad801d0bd204da04ac0811c390156040813a806b069c0d28a36804702f4074802303164dfa011c02302aa02bc03e803903a6057c00e85350bca032405e80990c2219740a0821500de01ac41186b50fee1e5439b805500da0d0484f816d00fe07fc09283190636392c3218321067e0254132852122d600d202ac07d004600e40e9815f003a1794064865d16b60152074c159024a007405e809903a6057c1a081ff01d2055c03c85e502c503a60118155017a1a94ac981d302be19740ac81250046050400e85e501320d040ff80e90192392c1f6821500de050407a86b50e6e143401c807d015e01ac0b683210ae24e7412a95d281d310a421280e900e505660f080bd804605540e980bd00460504064815f0cba01ec03f80eb0b461c720abc02302ab00e4187807c8257055403f40c3a586030a004c2dd001103a60128050818715442ed40ad850a53848fc40a5803a03240564025811e0294074812b1e420092052c0e901863c8406980a481d303a42b0867481d3129c24180d301d20572095c00b0187248c06980c3025616ec0ab40c382561074251922f011e057c0a785330266030c073842d000e05641b794c482b3155c3fd879500fe005c03e806b265d04ae069812a827f4ff400e412b827e128c312818f0d3e023c216827f02821b741b786df018604cc08e8007023e055c0af812b029d055e25186250d761b741c9842d1fca39a209fc4a3011e10b436f924d0b9104ee034827b01f238745d040fd81a203f42f8813b02bd03f6283807881a3137c0cc850500fa034434f806500a201fc00b865f0faa035688380da81a3141c03c84df01a2066434f850503a60aec412920b01aa0144160801c81ab06642828051084a197c280850700f2071c068869f0d82019426f80d502be03f409d931506de065409f8e87039e4fb406d413f80fe01f43ea8136827717d409bc1d3002d03f6028865f00fa01bc28c910703a6036c437801681ab014432f807d00de17c41b38519220e036c15a40d180ca01d4051c30700f90246af980fc81134e6c03f4065a602008e00e80891132019419681d302be008c09b813b024a1a94044900104d602440e2807a80cb022403280a3084256aa051c3410112008c09d812503a6057c0ff801d0a6a10340514065804604ec092808903a6057c1428301003a07fc29a806504d6028e09f880b0fb246e403c4065884a0142011d09f01120344ad5808904d602240d58089113214040be817b0172035481980650112074c0ab802302be0a2c182801d03fe14d409f880710161efc3dc82950146139443d413f82b201e206ac1d30292057a068c657060a07fc329864900461a94044900103a6057c20680d506d210c409f807900a2161c1bc80d0827f02f40af80e3027e1fc40a4862881ab195c0448305041608d428080d48047022428081d100460dc40cf802e81230acc000408983a6057c3528089012201e40b380990522007429a81d5213e04dc14281d1068231340ff830302b2071c772807283ab059c09d81e082cf07540cc8167012201e4044806f03a6057c00e81df00e6078c007805109ba16248d741e3833200ba0efc189005d07560b3809100f600740ea8ca300f9075603c81d302be) (q (ReplayFast.packedGroup 6 0x2c07b93c3001a121c2c48029002600ac1a0955f1f92009c78e80e51ec23d74238809b006500ae0058001065900a60058001203e3d7c8409145227e06142388097005200cc88980a12261009e006801120424454a6888268047001c14286a50016000401382e12462008a013c00b0002009c0e98e26804f001c17080270056149c7c8402b800e1a94170826f06b9009e003828505c248a4067808f001600043529369203648d40138695018e1afc3628191083d009e0038285245200040059369037615440678063011e1a1c77182ab07fa559a011c0210ce2012c04685cb282605c43aa4021a8ee03cc0788004803b002c00080448027004c794401788b2031a009c0070022049a007d5510b22508a004c08f000f003c0e9800f000e002401289230026007420a801700fa01cc03f803900de09740d684a4803b00240078129003a0474003827b01f2004c08f81410012003c4918079002e01ec03f8039034e01a4098871c803b001c13d80f9002606dc04a40138012003c49180070a0a054c67d89c927b203e413d82af022e158c3a08780801f008400e80270012001c0168017004601d400e8039005601bc01280730282057c32e8155004201e42f880fb104a482ca54883d0e6a01ac009800f02c202e425c81cc801f008403c815f0be2007401c802b00de050400381550cba00b400b802301f601d4004802500e6209490594a9031e003c092802e805b0074003802b00d600e4010807900120854034802d0d3e00c475080dd1c2a388408381cc805b085400e8007007205540a0815f004201e42f8865d107a1ee402882388057004c20e801d0121009e0138081002d009e00e8215004d007603280210012016c009c15f02d6001c0098023001200dc0158021010601740af802d018a01d400e836f060e0f4a009c009004a00dc01581c70042020c34f80070026057c32e80e7000201840a8811f0f3201cc3e48429009e11ca015c0550012001c011802114aa00aa02ac055005b03ec01b802d0042057c32e800701d205b202ac009006e008400080d9005a01d40a38009031e0174010815f0cba01e403685f1020100de00484fd006e001c0008329004a00b425b80b10f1e01ca01bc0090042001c011806514aa565c056802b81a60272013c0550043002401280210056071c0998013000e00040138023005a0ca48b74027801200940998001004e0084003815f023e005c2f98073006e013e0d6806e806f00240128151004200ac0e3869f004e0504009815f0cba1fbc03987c72a8500ae00380090266140c007802b0046000499e96688057057c32e8027000e03ec010801d0bca0024099802d02d90086015841b0042001c0118009026600da015c0070042008c0048133005500de009802d19fa17448b84021804e001c08f8141001204cc0af80d311760dbc00e841b0041009e01b8065004e002201bc009026600dc027800f01b227240438016809f01940168009004a071c00380650002084419480d721f500de1c380088057000419440278a0a033425b94692c05004e00980170012009c28281cb16b255240138009018a004c01b8065000e00b40008329009e0e1c20f802b016a0222015c02b0a0a09ba044c01d06ae43f2027c0270012072c5ac95aa806f00240138065004a053c01b80a7009e55b40d7403782be053c2998009004e036403280fb000e009403e8017016e0534183813d10b6051c01b807880b712e40c340138012009402d814f002601ca02dc009004e036410a89c90a0a016c043864f235e09bc2e8408782be00240328505000e0f9c13f836f0696049400e8de50fe24b740b940618012272406c80650a0a061c08a930480b701940048133066d004e004802701b2057c2f9800700ca040c10a80fb0a6606bc099819b2b2e004c32494f306de051c2034027800e016c0118075004e01e401c808700b6024400380230012022407a939325020182044c0070012057c32e805b004603ec057808902d9021e02d8091000e008c07d815f0cba02bc004802d00020ca4043939302d9024602d8027010301740038023000e04e408d814100120204044ccb901b5020600380fb02be197407591cc80bb001c03e405b804e016c00b8055800e057c32e803900aa01e202dc02701ce001c08f814102be0294028c039002e01e4034800700fa057c32e836f028601ac0188ba104ba01fa018c0090d3e063c007941901ba116a013c027002e009c00e80c902be14d4003811f001204cc0a0807f03661ac2016c00702dd009e013815f001204cc0b5402b8de6074402d4027800e008c09c8141027e057a010ccfd07a5001e003800880270024491813300ca0acc013400980fe00ac0048597029e008400585a302be483403c802d002e097c308801300ea0194040803900d20b7413b8fb2802701fc01580090b2e053c01085a302be1844028865f005a005c12f803101320b9435083090fde205c30d80890025002603f80510cbe00ac016801704be00840058091001248342db851300f20b7455080931dba00e403783110325002602e806d00fe00240104091805a057c00b80310122019401c8311027d0246016815f00fe00ac00b825f0121017603f802b005a005c12f80210f4a0174044815f203620c4048c0750ed20072044c021001600ac30895f301c5) (ReplayFast.packedGroup 6 0x9a413c91108037004c00881ef001a002c00384af2882484c00782792572022a009c011003228fa008c007273e002e0058013001e0044898800706a6003c2368f5d0f0a001420f825122660ff40e181bf226e49ac89d40118026003c2368f5d002244ca005c013001e44cc0f7800d0026003c2368f5d001600640df913b26be022c51f4019801e159c0f7800d0032004c89e4019800e159c0f7800d001e44f4261800700a60cb2009c00b00260ca200bc1bd000d003e00381bd001d00563948006801f001c0078001273e001c0078283062a19cc021400f800e003c8eb8007001e02aca818007000a005414f808f2a8e508c0078019003606a400b81ed000e0034a3581f10966163c88a401b800e02ac0e985c3273e09ec0f6904a8033001c00a808f2a8e003c0559423000a0a7c23681d32bea170c00c84c304f655140f68489001a109c8af4019800e19bc3ae86bd07ad005e00781d3000e003c0558015284609ecaa7801d1ea9003e003808f000e0054a119551001e06ccaa38135003e5514002829f035a044478387c10fee3c44aa787bd0fce1eec905846d0f0a00848a391430d1a006430091c9002e460200cc007002a0064aa98353001e001420f4017835a00148ee80df02ca006c0a280168043001c00a94232aa2003c0d99547026a007caa28005053e06b40888f070f821fdc788954f03a21ef43f387bb24160064aa9866f08da1e1417e839d074610ac30083692a6e00848c0812f004605940174023835a001400bc14b002d008600380cb23921a34077401f800e005400c9553001e5544002829f004a551c0d481350966450c02083a3086e493200cc007001e159c00c85cb0d8a3ae4003800f002a5544a118005011e551414f81ad0a6606cc0889547026a108c22485550f81006600380152846554400781b30fd2163c8a8400f800e0054aa89423000a003c2c485bd0b8a554c00c9545004a044401d81dd0cba2c3458e8b81003e1a8418385eb0e3900660038015001e16f42e28005053e023caa384890031007e58e82691701006600380152aa6508c0f6800d03ba130c0269160801f001c00a94412a8a001414f800f011e130caa3848922bd003e0038015001e4e7caa94015800e004c261800728ee00f418a83410376427c0548013002a0e542e183a527b61a6200ac00700264bf4a3b8315213e02a41a081bb007a007c0e081ff050a1a94002809f00461afc00c85890b7a1a1c4248593004e00a400681dd054636cc0158287002a560c5ee84891b010056003801325fa00642de8315068251dc0e0809f004e00140ff81bb0b12427c05486a5050a008c3438849007a018c91a801f0d7e03840d18029001a0a8c015801503ba565484780210f06465c29886a7036900ae006804901e640aa014c02d146e15245224027800e004c00c85bd0b120c541a092fd03fe009c01689c10a9226f2013c007062a0d040e0800d0032004c97e85bd013e009c0039477062a0d0401e802300321afc031801325fa0014a674019800e0c54a3b8341013e070484f82e50fa220fc0149511008e2714825911d020a00648454029800e0c5484f87d1107e47941a0809f00264bf40e0800503922f740148a49146e162c0038d811b6612240478a08805300340f98e8c8047001c18a834128ee06ec01e8013213e02a400f86950d3219243238022804f01340244023879e0db2002c0070d8e001418a80272212170c011909f068251dc054803d00c653ec7714023800e009c8848589004634ec0f685c3097a4bf400280292846554caa8800d03ba00acaa78b1d170242ec3f98817234100ae0038023005200140138d3b2aa6508c0f6800d03ba44242e195510a6639f4aa286c7097a1a5432586450b1246f414d80b900ce551c2118205167d009e0038005004600a40098e7d2a8a023c260885d2a8e19bc0c6858f22990016003802900461304002801308da0ca40134005800e1ebc1ee8007005600a43d785c300ae217432587830cde192404786c7000a00c401b8071006a00ca01bc0070c961e0c32286ad2496589c361403589c6139c45b40338d3e292451b8177147d00c6003800500ae292404787af0b861dec2c4885d0cde13040118e7d09be062c27f869f090a149c09080210d5a00b47284005800e00ac01480570046217433781ed0c9619142608e7d0d8e003489a808b0476027c00286c3053601649c5818a805b2fcc51f402b80460cb4014c1a1000d009e7ae9137038644ca011c7ab000d007612f8c70802f004c00580012a8e4604aa2829f03523e14285905d0f7a04b43f3851f1735004e236800705c2008c009800b002e1ebc0d840178056001c17080130052005c34982ab000e0b84a3b800b000220e47134017800e009c1709477003a008c00b8013001600049e186c50d8e292419682f308de0304a888879006900a6003802705c251dc142801d0d4a002c0008029065a11bc1a080c11f2206ec34488488057001c1709477003a008c00982850016000405d83fd282602a443c94e1021601c2013c013004d00a61ff83fd1dc5009e02f8006803b001c00982e10f5e001c1709477007a004c352800b0002107c0559369003a018c3b283a6804748c4003401788da001c00082e10026002c9e180452095004e00380230d4a0a1434794770d16005c08681090002))) (q (ReplayFast.packedGroup 3 0x445440d80ec8003001c00582830f06001c000800b0012074c3bd8019002e06045248015001e004451b85eb2972278c98482b48003001c00580010e9a001c00d800b002a060413d80171492002400082830ce60014a10920f2b1e130ca4481b900220b2c078908720f6004c131902e8037001c05f800a8033005c0058001000a044427684eb298604cc45a4017800a28b2009cc37188a12244ec401193c60674462400b8016005c196400b800e002c02b80070022006400d8d810026002c007801d003e023c261913704f212248888c3704d2355a00fc007010a002a00ec00700220064009800b010a00146d8800f18a6) (q (ReplayFast.packedGroup 1 0x19cc165800300ee044a001c00700160a0c33982c7002a000c1954001800e002c0c08001002a0a0c33994212aba0b2c00680f3007e07c413c8567223e) (ReplayFast.packedGroup 0 0x705c20004001801b1035000e003800b0506)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39884 : (runProg 6 (evenMask 217) (s39884,get4 s39884 0) p39884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s39884 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R (R Z7152 u99 99) u101 101),(R u1 Z5 1)⟩,⟨Z1032,(R Z5148 u84 84),Z1032,Z1032⟩,⟨(R u104 Z1963 104),Z5587,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2818 126),(R Z6004 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4435,(R Z7445 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1251 57),Z5239,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2239 u99 99),(R Z5659 u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6336,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4969,Z7665,(R u76 Z581 76)⟩,⟨(R Z1495 u94 94),Z5419,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z5732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R (R Z6664 u101 101) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u94 94),Z5040,(R Z7806 u101 101),(R Z704 u94 94)⟩,⟨Z1739,(R (R Z5507 u63 63) u127 127),Z1739,Z1739⟩,⟨(R (R Z2662 u99 99) u119 119),(R (R Z5810 u63 63) u127 127),(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3608,(R Z6867 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z35,Z3835,(R (R Z7250 u28 28) u99 99),Z35⟩,⟨Z1090,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1090,Z1090⟩,⟨Z2083,(R Z5604 u117 117),Z2083,Z2083⟩,⟨(R u104 Z2920 104),(R Z6063 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4707 u63 63) u127 127),(R Z7477 u101 101),(R u1 Z392 1)⟩,⟨Z1355,Z5260,Z1355,Z1355⟩,⟨Z2269,Z5677,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6468 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4987 u117 117),(R Z7699 u101 101),(R u76 Z597 76)⟩,⟨(R Z1577 u63 63),Z5444,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z5751 u63 63) u127 127),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3428,(R Z6758 u101 101),Z3428,Z3428⟩⟩,⟨⟨(R Z779 u12 12),(R Z5062 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨Z2678,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2678,Z2678⟩,⟨Z3645,(R Z6939 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3875,Z7324,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1126 u94 94),(R (R Z5187 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z5622,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z6172,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4918 u84 84),(R (R Z7590 u28 28) u99 99),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1386,(R (R Z5276 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u76 Z2287 76),(R (R Z5697 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),Z6520,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5004,(R (R Z7742 u28 28) u101 101),(R (R Z647 u69 69) u79 79)⟩,⟨Z1637,Z5464,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z5769,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,(R Z6815 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5098 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨Z2704,Z5854,Z2704,Z2704⟩,⟨Z3712,(R Z6997 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4243,(R (R Z7361 u28 28) u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,Z5222,Z1196,Z1196⟩,⟨(R Z2187 u122 122),(R (R Z5642 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3018,(R Z6256 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),Z4935,(R Z7621 u101 101),(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5295,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2351 62),Z5714,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,(R (R Z6565 u28 28) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z675,Z5021,(R (R Z7765 u28 28) u119 119),Z675⟩,⟨(R u1 Z1666 1),(R (R Z5480 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2602 82),Z5786,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3528,(R (R Z6841 u28 28) u99 99),Z3528,Z3528⟩⟩,⟨⟨Z940,(R Z5125 u84 84),Z940,Z940⟩,⟨Z1876,(R (R Z5565 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2772,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2772,Z2772⟩,⟨Z3756,Z7059,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7178 u28 28),(R u1 Z12 1)⟩,⟨Z1049,(R Z5152 u84 84),Z1049,Z1049⟩,⟨(R Z1975 u101 101),Z5591,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2832,Z6016,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z304 7),(R Z4539 u117 117),(R (R Z7450 u28 28) u111 111),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5243 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,Z5663,Z2243,Z2243⟩,⟨Z3103,Z6408,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z585 76),Z4973,(R Z7674 u101 101),(R u76 Z585 76)⟩,⟨(R u62 Z1509 62),Z5424,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2396,(R (R Z5737 u63 63) u127 127),Z2396,Z2396⟩,⟨Z3385,(R (R Z6672 u101 101) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5046 u63 63) u127 127),(R (R Z7821 u99 99) u101 101),(R u7 Z714 7)⟩,⟨Z1744,Z5511,Z1744,Z1744⟩,⟨Z2666,(R (R Z5815 u63 63) u127 127),Z2666,Z2666⟩,⟨Z3613,(R Z6872 u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7255 u28 28),(R u1 Z40 1)⟩,⟨(R Z1099 u18 18),(R Z5175 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2095 57),Z5608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2924 104),(R Z6079 u101 101),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4729 u63 63) u127 127),(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5264 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2273,(R Z5683 u117 117),Z2273,Z2273⟩,⟨(R u62 Z3182 62),Z6480,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z605,Z4991,(R Z7719 u101 101),Z605⟩,⟨(R (R Z1602 u79 79) u127 127),Z5448,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u104 Z2497 104),Z5755,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3445,(R Z6783 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z796 76),(R Z5068 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1768,(R (R Z5531 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2682,(R Z5839 u117 117),Z2682,Z2682⟩,⟨Z3661,(R Z6968 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R Z7333 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z5626,Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z6192,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4923,(R Z7595 u28 28),(R u90 Z476 90)⟩,⟨Z1390,Z5282,Z1390,Z1390⟩,⟨Z2304,(R (R Z5701 u63 63) u127 127),Z2304,Z2304⟩,⟨(R u126 Z3303 126),(R Z6536 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z5009,(R (R Z7747 u28 28) u119 119),Z652⟩,⟨Z1642,Z5468,Z1642,Z1642⟩,⟨Z2561,(R (R Z5773 u63 63) u127 127),Z2561,Z2561⟩,⟨Z3505,Z6821,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R Z5103 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R Z2714 u84 84),(R Z5858 u117 117),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3719,(R Z7003 u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z267,Z4343,(R Z7371 u101 101),Z267⟩,⟨Z1200,Z5227,Z1200,Z1200⟩,⟨Z2196,(R Z5647 u117 117),Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z6284 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4954,(R Z7632 u119 119),(R u76 Z523 76)⟩,⟨Z1450,Z5301,Z1450,Z1450⟩,⟨(R u62 Z2360 62),Z5718,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,(R Z6577 u101 101),Z3337,Z3337⟩⟩,⟨⟨Z680,Z5026,(R Z7770 u101 101),Z680⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z5792 u117 117),Z2619,Z2619⟩,⟨Z3534,(R Z6846 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5132 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1894 u39 39),Z5570,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2781 62),(R Z5942 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z7076 u101 101),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5596,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2878,Z6032,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4587 u63 63) u127 127),Z7459,(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5247,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z5668 u117 117),Z2248,Z2248⟩,⟨(R Z3118 u122 122),(R Z6428 u101 101),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z589 76),Z4979,(R Z7688 u28 28),(R u76 Z589 76)⟩,⟨(R u62 Z1520 62),Z5432,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2423 u39 39),Z5741,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3412,(R Z6725 u101 101),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z5051 u117 117),(R Z7838 u101 101),(R u7 Z722 7)⟩,⟨Z1752,Z5515,Z1752,Z1752⟩,⟨Z2670,Z5821,Z2670,Z2670⟩,⟨Z3617,Z6892,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7261,(R u65 Z63 65)⟩,⟨(R u82 Z1103 82),(R (R Z5179 u84 84) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2117 121),Z5612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2937 57),Z6095,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4908 u84 84),Z7576,(R u65 Z428 65)⟩,⟨Z1372,Z5268,Z1372,Z1372⟩,⟨(R u76 Z2277 76),Z5687,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3192 62),(R Z6495 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z615,Z4995,(R Z7733 u28 28),Z615⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨Z2507,Z5759,Z2507,Z2507⟩,⟨Z3452,Z6791,Z3452,Z3452⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1788 u39 39),Z5535,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2686,Z5844,Z2686,Z2686⟩,⟨Z3671,Z6980,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4119 u63 63) u127 127),(R Z7347 u101 101),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),Z5211,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5632,Z2164,Z2164⟩,⟨(R u121 Z2960 121),(R Z6212 u101 101),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4927,(R Z7605 u99 99),(R u76 Z481 76)⟩,⟨(R u90 Z1421 90),Z5286,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z5705,Z2318,Z2318⟩,⟨(R Z3315 u127 127),(R (R Z6548 u28 28) u101 101),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z656,Z5013,(R (R Z7752 u28 28) u99 99),Z656⟩,⟨Z1652,(R (R Z5472 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2581,Z5777,Z2581,Z2581⟩,⟨Z3512,Z6827,Z3512,Z3512⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5113 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 Z1857 104),Z5553,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2718 u84 84),(R (R Z5862 u63 63) u127 127),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3733,(R Z7020 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z271,Z4411,(R Z7413 u28 28),Z271⟩,⟨Z1207,(R Z5231 u117 117),Z1207,Z1207⟩,⟨Z2207,(R (R Z5651 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z6308,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4958,(R Z7648 u28 28),(R u76 Z573 76)⟩,⟨Z1464,(R (R Z5306 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u62 Z2367 62),Z5723,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3352,(R Z6592 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z5032 u117 117),(R Z7780 u99 99),Z689⟩,⟨Z1717,(R (R Z5493 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2631,(R Z5798 u117 117),Z2631,Z2631⟩,⟨Z3572,Z6854,Z3572,Z3572⟩⟩,⟨⟨Z976,(R (R (R Z5137 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨Z1942,(R (R Z5576 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u62 Z2789 62),Z5968,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z7112 u101 101),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7232 u101 101),(R u65 Z31 65)⟩,⟨Z1079,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2068 104),Z5600,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2900 u64 64),Z6052,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4663,(R (R Z7468 u99 99) u101 101),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5256,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2256,Z5672,Z2256,Z2256⟩,⟨(R Z3123 u122 122),(R Z6448 u119 119),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4983,(R Z7693 u28 28),(R u76 Z593 76)⟩,⟨Z1558,Z5437,Z1558,Z1558⟩,⟨Z2461,(R Z5747 u117 117),Z2461,Z2461⟩,⟨Z3422,(R Z6742 u101 101),Z3422,Z3422⟩⟩,⟨⟨Z762,(R (R Z5056 u63 63) u127 127),Z762,Z762⟩,⟨Z1756,Z5519,Z1756,Z1756⟩,⟨Z2674,(R Z5828 u117 117),Z2674,Z2674⟩,⟨Z3627,Z6923,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3866,(R Z7297 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z5183 u84 84) u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2125 121),Z5617,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2942 57),Z6120,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R Z4913 u84 84),(R Z7585 u111 111),Z440⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨(R u76 Z2283 76),Z5693,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3197 126),(R Z6508 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,Z5000,(R (R Z7738 u28 28) u111 111),Z632⟩,⟨(R (R Z1628 u28 28) u64 64),Z5458,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5764 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z6810,Z3469,Z3469⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5093 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1820,Z5539,Z1820,Z1820⟩,⟨Z2697,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2697,Z2697⟩,⟨Z3677,(R Z6992 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7356 u28 28) u101 101),(R Z166 u12 12)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨Z2177,(R (R Z5637 u63 63) u127 127),Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u122 122),Z6236,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),Z4931,(R Z7616 u99 99),(R u90 Z485 90)⟩,⟨Z1427,(R (R Z5291 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z2345 u101 101) u111 111),Z5710,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3321,(R (R Z6560 u28 28) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z5017 u117 117),(R (R Z7757 u28 28) u101 101),Z663⟩,⟨(R Z1656 u94 94),Z5476,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2586 u18 18),(R (R Z5782 u63 63) u127 127),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3521,(R Z6833 u101 101),Z3521,Z3521⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5120 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u104 Z1861 104),(R (R Z5558 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2735,(R (R Z5867 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3739,(R (R Z7026 u101 101) u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z293,Z4425,(R Z7428 u101 101),Z293⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5235,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2225,Z5655,Z2225,Z2225⟩,⟨(R u121 Z3060 121),(R Z6324 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4965 u63 63) u127 127),(R Z7654 u101 101),(R u76 Z577 76)⟩,⟨Z1472,Z5310,Z1472,Z1472⟩,⟨(R u126 Z2382 126),(R Z5728 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R (R Z6632 u99 99) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z699 u94 94),Z5036,Z7792,(R Z699 u94 94)⟩,⟨Z1729,(R (R Z5498 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2637,(R Z5803 u117 117),Z2637,Z2637⟩,⟨Z3591,Z6861,Z3591,Z3591⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R Z5144 u84 84) u117 117),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1949,(R Z5582 u117 117),Z1949,Z1949⟩,⟨(R u126 Z2812 126),Z5984,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3782,(R (R Z7136 u28 28) u119 119),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R Z7159 u101 101),(R u1 Z6 1)⟩,⟨Z1044,(R Z5149 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5588,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2821 u117 117),(R Z6005 u101 101),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z4459,(R (R Z7446 u28 28) u99 99),(R Z298 u69 69)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5240,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2240 u99 99) u111 111),Z5660,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6340 u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4970,(R (R Z7667 u99 99) u101 101),(R u76 Z582 76)⟩,⟨(R Z1496 u94 94),Z5420,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),(R Z5734 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z6665 u101 101),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5041 u63 63) u127 127),Z7813,(R u7 Z707 7)⟩,⟨Z1740,(R (R Z5508 u63 63) u127 127),Z1740,Z1740⟩,⟨(R Z2663 u99 99),(R Z5811 u117 117),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3609,(R (R Z6868 u99 99) u119 119),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R (R Z7251 u28 28) u101 101),(R u1 Z36 1)⟩,⟨Z1092,(R Z5172 u84 84),Z1092,Z1092⟩,⟨(R u57 Z2086 57),Z5605,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2921 104),(R Z6064 u28 28),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4711 u117 117),(R (R Z7478 u101 101) u119 119),(R u1 Z398 1)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2270,Z5678,Z2270,Z2270⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6469 u101 101),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4988,Z7703,(R u76 Z598 76)⟩,⟨(R Z1579 u63 63),Z5445,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5752 u63 63) u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3430,Z6766,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u12 12),(R Z5064 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1762,(R Z5528 u117 117),Z1762,Z1762⟩,⟨Z2679,(R (R Z5836 u63 63) u127 127),Z2679,Z2679⟩,⟨Z3647,(R Z6940 u101 101),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R Z7325 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z5623,Z2141,Z2141⟩,⟨(R u57 Z2948 57),Z6176,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4919 u84 84),(R (R Z7591 u28 28) u101 101),(R u76 Z470 76)⟩,⟨Z1387,Z5278,Z1387,Z1387⟩,⟨(R u76 Z2288 76),(R Z5698 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6524 u111 111),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5005,(R Z7744 u28 28),(R (R Z649 u69 69) u79 79)⟩,⟨Z1638,Z5465,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z5770 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,Z6816,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R Z5099 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨Z2706,Z5855,Z2706,Z2706⟩,⟨Z3713,(R (R Z6998 u28 28) u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4249 u63 63) u127 127),(R Z7364 u101 101),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,Z5223,Z1197,Z1197⟩,⟨(R Z2188 u122 122),(R Z5643 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3020 57),Z6260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4936 u63 63) u127 127),(R (R Z7622 u101 101) u119 119),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5297 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z5715,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R (R Z6568 u28 28) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z676,Z5022,(R (R Z7766 u28 28) u111 111),Z676⟩,⟨(R u1 Z1668 1),Z5481,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u82 Z2605 82),(R (R Z5787 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3530,(R (R Z6842 u28 28) u101 101),Z3530,Z3530⟩⟩,⟨⟨Z942,(R (R (R Z5126 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1879,Z5566,Z1879,Z1879⟩,⟨(R u62 Z2774 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3757,(R Z7062 u101 101),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R Z7182 u101 101),(R u1 Z15 1)⟩,⟨Z1054,(R (R Z5153 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5592,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2838,(R Z6020 u111 111),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4551 u63 63) u127 127),(R Z7451 u28 28),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5244,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z5664,Z2244,Z2244⟩,⟨Z3105,(R Z6412 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z586 76),(R Z4975 u117 117),(R Z7676 u101 101),(R u76 Z586 76)⟩,⟨(R u62 Z1510 62),Z5425,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z5738,Z2402,Z2402⟩,⟨Z3386,(R (R Z6708 u111 111) u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z5048,(R Z7828 u99 99),(R u7 Z716 7)⟩,⟨Z1746,Z5512,Z1746,Z1746⟩,⟨Z2667,(R (R Z5816 u63 63) u127 127),Z2667,Z2667⟩,⟨Z3614,Z6879,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R Z7256 u28 28) u119 119),(R u1 Z42 1)⟩,⟨Z1100,(R Z5176 u84 84),Z1100,Z1100⟩,⟨(R u57 Z2100 57),Z5609,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2926 u119 119),(R Z6080 u101 101),(R Z2926 u119 119),(R Z2926 u119 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4731 u63 63) u127 127),(R Z7571 u99 99),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5265,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z5684,Z2274,Z2274⟩,⟨(R u62 Z3183 62),(R Z6484 u111 111),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z606,Z4992,(R (R Z7720 u101 101) u111 111),Z606⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5451,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u104 Z2498 104),Z5756,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3446,Z6785,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5069 u84 84) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1773,Z5532,Z1773,Z1773⟩,⟨Z2683,Z5840,Z2683,Z2683⟩,⟨Z3663,Z6969,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7337 u101 101),Z141⟩,⟨(R u7 Z1141 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R Z5628 u117 117),Z2159,Z2159⟩,⟨(R u121 Z2957 121),(R Z6196 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4924,(R (R Z7596 u28 28) u119 119),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨Z2310,(R Z5702 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3304 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,Z5010,(R (R (R Z7748 u28 28) u99 99) u101 101),Z653⟩,⟨Z1649,(R Z5469 u117 117),Z1649,Z1649⟩,⟨Z2563,Z5774,Z2563,Z2563⟩,⟨Z3506,(R Z6822 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5106 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1838,Z5549,Z1838,Z1838⟩,⟨(R Z2715 u84 84),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3725,Z7007,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z268,Z4359,(R (R Z7377 u99 99) u101 101),Z268⟩,⟨Z1201,Z5228,Z1201,Z1201⟩,⟨Z2198,(R Z5648 u117 117),Z2198,Z2198⟩,⟨(R u57 Z3033 57),(R Z6292 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4955,(R Z7633 u28 28),(R u76 Z529 76)⟩,⟨Z1455,(R (R Z5302 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u62 Z2362 62),Z5719,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,(R Z6579 u101 101),Z3339,Z3339⟩⟩,⟨⟨Z683,(R (R Z5028 u63 63) u127 127),(R (R Z7776 u99 99) u101 101),Z683⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z5794,Z2620,Z2620⟩,⟨Z3545,(R (R Z6847 u28 28) u119 119),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5133 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1897 u39 39),(R (R Z5571 u63 63) u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u62 Z2783 62),Z5956,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3761,(R Z7097 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R Z7220 u99 99),(R u65 Z21 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5158 u84 84),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5597 u63 63) u127 127),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2882,Z6040,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4619 u63 63) u127 127),(R Z7461 u99 99),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5252,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z5669,Z2250,Z2250⟩,⟨(R Z3119 u122 122),Z6436,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z590 76),Z4980,(R Z7689 u28 28),(R u76 Z590 76)⟩,⟨(R Z1521 u26 26),Z5433,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R (R Z2425 u39 39) u63 63),(R (R Z5742 u63 63) u127 127),(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,⟨Z3413,(R Z6728 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z5052 u117 117),(R Z7851 u119 119),(R u7 Z723 7)⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨Z2671,(R (R Z5822 u63 63) u127 127),Z2671,Z2671⟩,⟨Z3618,(R Z6895 u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3862,(R Z7262 u111 111),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1105,(R Z5180 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5613 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2938 57),(R Z6100 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4909 u84 84),(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨Z1373,Z5269,Z1373,Z1373⟩,⟨(R u76 Z2278 76),(R Z5689 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3193 62),(R Z6496 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z620,Z4996,(R (R Z7734 u28 28) u99 99),Z620⟩,⟨Z1608,Z5455,Z1608,Z1608⟩,⟨(R u57 Z2509 57),(R (R Z5760 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3455,Z6806,Z3455,Z3455⟩⟩,⟨⟨Z811,(R Z5089 u84 84),Z811,Z811⟩,⟨(R Z1790 u39 39),Z5536,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2693,(R (R Z5846 u63 63) u127 127),Z2693,Z2693⟩,⟨Z3672,(R Z6982 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4135 u84 84),(R Z7353 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),Z5212,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5633,Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z6220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4928,(R Z7606 u101 101),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5288 u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2319,(R (R Z5706 u63 63) u127 127),Z2319,Z2319⟩,⟨Z3317,(R Z6553 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z657,Z5014,(R (R (R Z7753 u28 28) u99 99) u119 119),Z657⟩,⟨(R Z1653 u94 94),Z5473,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2582 u18 18),(R (R Z5778 u63 63) u127 127),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3515,(R Z6828 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1858,(R Z5555 u117 117),Z1858,Z1858⟩,⟨Z2722,(R Z5863 u117 117),Z2722,Z2722⟩,⟨Z3735,(R Z7023 u101 101),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z272,(R (R Z4419 u63 63) u127 127),(R Z7416 u99 99),Z272⟩,⟨Z1223,Z5232,Z1223,Z1223⟩,⟨Z2210,(R (R Z5652 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z3048 121),(R Z6312 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4959,(R (R Z7649 u28 28) u111 111),(R u76 Z574 76)⟩,⟨Z1469,(R Z5307 u117 117),Z1469,Z1469⟩,⟨(R u62 Z2368 62),(R (R Z5724 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3353,Z6596,Z3353,Z3353⟩⟩,⟨⟨Z691,Z5033,(R Z7783 u101 101),Z691⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨Z2632,Z5799,Z2632,Z2632⟩,⟨Z3575,(R Z6856 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z977,(R Z5138 u84 84),Z977,Z977⟩,⟨Z1943,(R Z5577 u117 117),Z1943,Z1943⟩,⟨(R u62 Z2790 62),Z5972,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z7122 u101 101),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7238 u28 28),(R u65 Z32 65)⟩,⟨Z1080,(R Z5165 u84 84),Z1080,Z1080⟩,⟨(R u104 Z2070 104),Z5601,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6057,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4671 u63 63) u127 127),(R Z7470 u99 99),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5257 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2259,Z5673,Z2259,Z2259⟩,⟨Z3124,Z6452,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z594 76),Z4984,(R (R Z7694 u28 28) u111 111),(R u76 Z594 76)⟩,⟨Z1559,Z5438,Z1559,Z1559⟩,⟨Z2467,(R Z5748 u117 117),Z2467,Z2467⟩,⟨Z3424,Z6751,Z3424,Z3424⟩⟩,⟨⟨Z773,(R Z5059 u84 84),Z773,Z773⟩,⟨Z1758,(R (R Z5520 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2675,(R (R Z5831 u63 63) u127 127),Z2675,Z2675⟩,⟨Z3633,(R Z6926 u101 101),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7298,(R u65 Z68 65)⟩,⟨(R u82 Z1115 82),(R Z5184 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2126 121),Z5618,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),Z6124,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4914 u84 84),(R Z7587 u119 119),(R (R Z461 u12 12) u26 26)⟩,⟨Z1379,(R Z5273 u117 117),Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R Z5694 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),(R Z6512 u101 101),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z635,(R (R Z5001 u63 63) u127 127),(R Z7739 u28 28),Z635⟩,⟨(R (R Z1629 u28 28) u64 64),Z5459,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),Z5766,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3470,(R Z6811 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5095 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨Z2698,(R (R Z5851 u63 63) u127 127),Z2698,Z2698⟩,⟨Z3707,(R Z6993 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4201,(R Z7358 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1189,(R Z5218 u117 117),Z1189,Z1189⟩,⟨(R Z2183 u122 122),Z5638,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4932,(R (R Z7617 u99 99) u119 119),(R u90 Z486 90)⟩,⟨(R u76 Z1430 76),Z5292,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2346 u101 101),Z5711,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3322,(R Z6561 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z664,Z5018,(R (R (R Z7758 u28 28) u101 101) u119 119),Z664⟩,⟨(R Z1658 u94 94),(R Z5477 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u82 Z2590 82),(R Z5783 u117 117),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3522,Z6837,Z3522,Z3522⟩⟩,⟨⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R u104 Z1862 104),Z5559,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2740,(R (R Z5868 u63 63) u127 127),Z2740,Z2740⟩,⟨Z3741,Z7032,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4427,(R Z7434 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5236,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R (R Z2236 u99 99) u111 111),Z5656,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R Z3069 u127 127),(R Z6325 u101 101),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4966,(R Z7657 u111 111),(R u76 Z578 76)⟩,⟨Z1484,(R (R Z5311 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z5729,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R (R Z6644 u99 99) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),Z5037,(R Z7796 u119 119),(R Z701 u94 94)⟩,⟨Z1732,Z5500,Z1732,Z1732⟩,⟨Z2643,Z5804,Z2643,Z2643⟩,⟨Z3593,(R Z6862 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z5145 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1950 u40 40),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2813 126),Z5988,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3783,(R Z7139 u101 101),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7161 u101 101),(R u1 Z7 1)⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5589,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2826,(R Z6007 u101 101),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4467 u63 63) u127 127),(R (R Z7447 u28 28) u101 101),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5241,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2241 u99 99) u111 111),Z5661,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6348 u119 119),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4971,(R Z7669 u99 99),(R u76 Z583 76)⟩,⟨(R Z1498 u94 94),Z5421,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2393 126),Z5735,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,(R Z6667 u101 101),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z5043 u117 117),(R Z7817 u119 119),(R u7 Z710 7)⟩,⟨Z1741,Z5509,Z1741,Z1741⟩,⟨(R (R Z2664 u99 99) u119 119),(R Z5812 u117 117),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3610,(R Z6870 u101 101),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R Z7253 u28 28),(R u1 Z37 1)⟩,⟨(R Z1097 u18 18),(R Z5173 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2922,Z6068,Z2922,Z2922⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7484,(R u1 Z405 1)⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨Z2271,(R (R Z5679 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6471 u101 101),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z599,Z4989,(R Z7706 u101 101),Z599⟩,⟨Z1580,Z5446,Z1580,Z1580⟩,⟨(R u104 Z2491 104),Z5753,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3441,(R Z6769 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z781 u12 12),(R Z5066 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1763,Z5529,Z1763,Z1763⟩,⟨Z2680,(R (R Z5837 u63 63) u127 127),Z2680,Z2680⟩,⟨Z3649,(R Z6961 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z7326 u101 101),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,(R (R Z5624 u63 63) u127 127),Z2147,Z2147⟩,⟨(R u121 Z2954 121),Z6184,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7593 u28 28),(R u90 Z472 90)⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨Z2289,Z5699,Z2289,Z2289⟩,⟨(R u126 Z3301 126),Z6527,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z650 u69 69),Z5006,(R (R Z7745 u28 28) u111 111),(R Z650 u69 69)⟩,⟨Z1640,Z5466,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z5771,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,(R Z6817 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z5545,Z1832,Z1832⟩,⟨Z2709,(R (R Z5856 u63 63) u127 127),Z2709,Z2709⟩,⟨Z3716,(R Z6999 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4251 u63 63) u127 127),(R Z7367 u111 111),Z247⟩,⟨Z1198,Z5224,Z1198,Z1198⟩,⟨Z2189,Z5644,Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R Z6268 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4952,Z7628,Z519⟩,⟨Z1447,(R Z5299 u117 117),Z1447,Z1447⟩,⟨(R u62 Z2356 62),(R (R Z5716 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z6572,Z3333,Z3333⟩⟩,⟨⟨Z677,Z5023,(R (R (R Z7767 u28 28) u111 111) u119 119),Z677⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u122 122),(R (R Z5788 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3531,(R Z6844 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z943,(R Z5127 u84 84),Z943,Z943⟩,⟨Z1888,(R Z5568 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2777 62),Z5906,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,(R Z7072 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R Z7196 u101 101),(R u1 Z16 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5154 u84 84),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5594 u117 117),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2848 u39 39),Z6024,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u7 Z314 7),Z4567,(R (R Z7452 u28 28) u119 119),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5245,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z5665,Z2245,Z2245⟩,⟨Z3114,Z6416,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z587 76),Z4977,Z7683,(R u76 Z587 76)⟩,⟨(R u62 Z1515 62),(R (R Z5430 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2405,(R Z5739 u117 117),Z2405,Z2405⟩,⟨Z3388,(R Z6721 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z5049,(R (R Z7829 u99 99) u119 119),(R u7 Z719 7)⟩,⟨Z1749,Z5513,Z1749,Z1749⟩,⟨Z2668,Z5817,Z2668,Z2668⟩,⟨Z3615,(R Z6883 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z7258 u99 99),(R u1 Z44 1)⟩,⟨(R Z1101 u18 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2112 121),Z5610,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2935 57),Z6087,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4904 u84 84),(R Z7572 u101 101),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5266,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2275 76),Z5685,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3190 62),(R Z6492 u119 119),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z609,Z4993,(R (R Z7722 u101 101) u119 119),Z609⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5452,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u104 Z2500 104),(R Z5757 u117 117),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3447,(R Z6786 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z800,(R Z5070 u84 84),Z800,Z800⟩,⟨Z1779,Z5533,Z1779,Z1779⟩,⟨Z2684,(R (R Z5842 u63 63) u127 127),Z2684,Z2684⟩,⟨Z3665,(R Z6972 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z157,(R Z4051 u84 84),Z7341,Z157⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5630,Z2161,Z2161⟩,⟨(R u121 Z2958 121),Z6200,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4925,(R Z7599 u101 101),(R u76 Z479 76)⟩,⟨Z1392,(R (R Z5284 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2313,(R Z5703 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3305 126),(R (R Z6545 u28 28) u101 101),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,(R (R Z5011 u63 63) u127 127),(R (R Z7750 u28 28) u99 99),Z654⟩,⟨Z1650,Z5470,Z1650,Z1650⟩,⟨Z2566,(R Z5775 u117 117),Z2566,Z2566⟩,⟨Z3509,(R Z6823 u101 101),Z3509,Z3509⟩⟩,⟨⟨(R u82 Z897 82),(R Z5109 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u104 Z1855 104),(R (R Z5550 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2716 u84 84),Z5860,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3729,(R Z7010 u101 101),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4367 u63 63) u127 127),(R Z7384 u101 101),Z269⟩,⟨Z1203,Z5229,Z1203,Z1203⟩,⟨Z2200,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z6300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4956,(R Z7637 u101 101),Z535⟩,⟨Z1459,(R Z5303 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2364 62),(R Z5721 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,(R Z6580 u101 101),Z3341,Z3341⟩⟩,⟨⟨Z685,Z5029,(R Z7778 u99 99),Z685⟩,⟨(R (R Z1706 u99 99) u101 101),Z5491,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨Z2623,(R (R Z5795 u63 63) u127 127),Z2623,Z2623⟩,⟨Z3546,(R Z6849 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5135 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1924,(R Z5573 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2786 62),Z5960,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3762,(R Z7101 u101 101),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7221 u101 101),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5161 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5598,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2885,Z6043,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R Z7462 u101 101),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5254 u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2253,Z5670,Z2253,Z2253⟩,⟨(R Z3120 u122 122),(R Z6440 u111 111),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z591 76),Z4981,(R (R Z7690 u28 28) u99 99),(R u76 Z591 76)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R (R Z2427 u39 39) u63 63),(R Z5743 u117 117),(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,⟨Z3415,Z6729,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z5517 u117 117),Z1754,Z1754⟩,⟨Z2672,(R Z5824 u117 117),Z2672,Z2672⟩,⟨Z3619,(R Z6911 u101 101),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7263,(R u65 Z65 65)⟩,⟨(R u82 Z1108 82),(R Z5181 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2121 121),Z5614,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z6108,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4910 u84 84),Z7579,(R u65 Z431 65)⟩,⟨Z1374,Z5270,Z1374,Z1374⟩,⟨Z2279,Z5691,Z2279,Z2279⟩,⟨(R (R u62 Z3194 62) u64 64),Z6497,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z621,(R Z4998 u117 117),(R (R Z7735 u28 28) u101 101),Z621⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z5761,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,(R Z6808 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R Z5091 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u39 39),Z5537,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2694,(R Z5847 u117 117),Z2694,Z2694⟩,⟨Z3674,(R Z6986 u101 101),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z164,(R Z4167 u84 84),(R Z7354 u28 28),Z164⟩,⟨(R u7 Z1149 7),Z5213,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R Z5634 u117 117),Z2173,Z2173⟩,⟨(R u121 Z2962 121),(R Z6224 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4929,Z7610,(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),Z5289,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2320,(R (R Z5707 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3318,(R Z6555 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z658,Z5015,(R (R Z7755 u28 28) u101 101),Z658⟩,⟨(R Z1654 u94 94),Z5474,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2584 u18 18),(R Z5779 u117 117),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3517,(R Z6829 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u82 Z909 82),(R Z5116 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1859,Z5556,Z1859,Z1859⟩,⟨Z2726,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2726,Z2726⟩,⟨Z3737,(R (R Z7024 u101 101) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z290,Z4421,(R Z7417 u101 101),Z290⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5233,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2213,Z5653,Z2213,Z2213⟩,⟨(R u121 Z3058 121),Z6316,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4960,(R Z7650 u28 28),(R u76 Z575 76)⟩,⟨Z1470,(R Z5308 u117 117),Z1470,Z1470⟩,⟨(R u126 Z2377 126),Z5725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z6600 u119 119),Z3355,Z3355⟩⟩,⟨⟨Z693,Z5034,(R Z7785 u101 101),Z693⟩,⟨Z1724,(R Z5495 u117 117),Z1724,Z1724⟩,⟨Z2634,Z5800,Z2634,Z2634⟩,⟨Z3579,(R Z6857 u101 101),Z3579,Z3579⟩⟩,⟨⟨Z980,(R Z5141 u84 84),Z980,Z980⟩,⟨(R Z1945 u40 40),(R (R Z5580 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2792 62),Z5980,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z7128 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7242 u101 101),(R u65 Z33 65)⟩,⟨Z1084,(R Z5166 u84 84),Z1084,Z1084⟩,⟨(R u104 Z2073 104),Z5602,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6059,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4689 u63 63) u127 127),(R Z7472 u99 99),Z387⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R Z2264 u12 12),Z5674,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),Z4985,(R Z7695 u28 28),(R u76 Z595 76)⟩,⟨Z1565,(R (R Z5442 u63 63) u127 127),Z1565,Z1565⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3425,(R Z6754 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z774,(R Z5060 u84 84),Z774,Z774⟩,⟨Z1759,Z5523,Z1759,Z1759⟩,⟨Z2676,(R Z5832 u117 117),Z2676,Z2676⟩,⟨Z3642,(R Z6936 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3873,(R Z7301 u101 101),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1118,(R Z5185 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5619,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6136,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4916 u84 84),(R Z7588 u28 28),(R Z462 u12 12)⟩,⟨Z1384,Z5274,Z1384,Z1384⟩,⟨Z2285,Z5695,Z2285,Z2285⟩,⟨(R u126 Z3201 126),Z6517,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,Z5002,(R (R Z7740 u28 28) u119 119),Z644⟩,⟨(R Z1630 u64 64),Z5461,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,(R Z6812 u101 101),Z3471,Z3471⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5096 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1822,(R (R Z5541 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2700,(R (R Z5852 u63 63) u127 127),Z2700,Z2700⟩,⟨Z3708,(R (R Z6994 u28 28) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,(R (R Z7359 u28 28) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z5219,Z1193,Z1193⟩,⟨(R Z2185 u122 122),(R Z5639 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6248,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,(R Z4933 u117 117),(R Z7619 u101 101),Z493⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5293,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2347 u101 101) u111 111),Z5712,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3323,(R Z6563 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z666,Z5019,(R (R Z7763 u28 28) u111 111),Z666⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R u82 Z2596 82),(R Z5784 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3524,(R Z6839 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z926,(R Z5122 u84 84),Z926,Z926⟩,⟨(R u104 Z1863 104),Z5560,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2741,(R Z5869 u117 117),Z2741,Z2741⟩,⟨Z3752,(R Z7047 u101 101),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4429,(R Z7438 u101 101),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5657,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3071,(R Z6327 u101 101),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z579 76),Z4967,Z7658,(R u76 Z579 76)⟩,⟨Z1485,(R (R Z5312 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z5730,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,(R (R Z6652 u99 99) u119 119),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),(R Z5038 u117 117),(R Z7799 u99 99),(R Z702 u94 94)⟩,⟨Z1734,(R (R Z5502 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2660 u99 99) u119 119),(R (R Z5806 u63 63) u127 127),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3596,(R (R Z6863 u99 99) u101 101),Z3596,Z3596⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z5146 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u104 Z1961 104),(R (R Z5585 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2815 126),(R Z5992 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3784,Z7143,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3805,Z7168,(R u1 Z10 1)⟩,⟨Z1047,(R Z5151 u84 84),Z1047,Z1047⟩,⟨Z1969,Z5590,Z1969,Z1969⟩,⟨Z2829,(R Z6008 u101 101),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4511 u63 63) u127 127),(R Z7449 u28 28),(R u7 Z303 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5242,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,(R (R Z5662 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3102,Z6404,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z584 76),Z4972,(R (R Z7672 u99 99) u119 119),(R u76 Z584 76)⟩,⟨(R u62 Z1504 62),Z5422,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2394 126),Z5736,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R Z6668 u101 101),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z5044,(R (R Z7819 u99 99) u101 101),(R u7 Z713 7)⟩,⟨Z1743,Z5510,Z1743,Z1743⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3611,(R (R Z6871 u101 101) u111 111),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R (R Z7254 u28 28) u111 111),(R u1 Z39 1)⟩,⟨(R Z1098 u18 18),(R (R Z5174 u84 84) u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2091 57),(R (R Z5607 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u104 Z2923 104),(R Z6077 u101 101),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4727 u63 63) u127 127),Z7567,(R u65 Z415 65)⟩,⟨Z1361,Z5263,Z1361,Z1361⟩,⟨(R u76 Z2272 76),Z5681,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3181 62),(R Z6472 u101 101),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z602,(R (R Z4990 u63 63) u127 127),(R (R Z7712 u99 99) u101 101),Z602⟩,⟨(R (R Z1600 u79 79) u87 87),Z5447,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u104 Z2495 104),Z5754,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3443,(R Z6773 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),(R Z5067 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1764,Z5530,Z1764,Z1764⟩,⟨Z2681,Z5838,Z2681,Z2681⟩,⟨Z3651,(R Z6965 u101 101),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R Z7329 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5190 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5625,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z6188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z4922,(R (R Z7594 u28 28) u111 111),Z473⟩,⟨Z1389,(R Z5281 u117 117),Z1389,Z1389⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6532 u119 119),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5008 u117 117),(R Z7746 u28 28),(R (R Z651 u69 69) u79 79)⟩,⟨Z1641,Z5467,Z1641,Z1641⟩,⟨Z2560,Z5772,Z2560,Z2560⟩,⟨Z3503,(R Z6819 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R Z5102 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5547 u117 117),Z1833,Z1833⟩,⟨Z2713,(R Z5857 u117 117),Z2713,Z2713⟩,⟨Z3718,(R (R Z7000 u28 28) u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z262,Z4327,Z7368,Z262⟩,⟨Z1199,Z5225,Z1199,Z1199⟩,⟨Z2194,(R (R Z5646 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3022 57),(R Z6272 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4953,(R Z7630 u111 111),(R u76 Z522 76)⟩,⟨Z1449,Z5300,Z1449,Z1449⟩,⟨(R u62 Z2358 62),Z5717,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3335,(R Z6576 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z679,(R Z5025 u117 117),(R (R Z7768 u28 28) u119 119),Z679⟩,⟨Z1680,(R (R Z5487 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2613,Z5790,Z2613,Z2613⟩,⟨Z3533,(R (R Z6845 u28 28) u111 111),Z3533,Z3533⟩⟩,⟨⟨Z958,(R Z5128 u84 84),Z958,Z958⟩,⟨(R Z1893 u39 39),Z5569,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 Z2780 62),Z5918,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,Z7073,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7200,(R u1 Z17 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5155 u84 84),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5595,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2850 u39 39) u63 63),(R Z6028 u119 119),(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4575 u117 117),(R Z7455 u101 101),(R (R u7 Z317 7) u39 39)⟩,⟨(R u121 Z1277 121),(R (R Z5246 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z3117,(R Z6424 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4978 u63 63) u127 127),(R Z7687 u119 119),(R u76 Z588 76)⟩,⟨(R u62 Z1516 62),Z5431,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2408,Z5740,Z2408,Z2408⟩,⟨Z3390,Z6723,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5050 u63 63) u127 127),(R (R Z7830 u99 99) u111 111),(R u7 Z720 7)⟩,⟨Z1750,Z5514,Z1750,Z1750⟩,⟨Z2669,(R Z5819 u117 117),Z2669,Z2669⟩,⟨Z3616,(R Z6891 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7259 u101 101),(R u65 Z62 65)⟩,⟨(R Z1102 u18 18),(R Z5178 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2115 121),Z5611,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2936 57),(R Z6092 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4906 u84 84),(R Z7575 u111 111),(R u65 Z427 65)⟩,⟨Z1368,(R (R Z5267 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2276,(R (R Z5686 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u62 Z3191 62),(R Z6493 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z611,Z4994,Z7728,Z611⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5453 u63 63) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2503 u111 111),Z5758,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3451,(R Z6787 u101 101),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z803 76),(R Z5071 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1787 u39 39),Z5534,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2685,(R Z5843 u117 117),Z2685,Z2685⟩,⟨Z3670,(R Z6976 u101 101),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z4111,(R Z7343 u28 28),Z160⟩,⟨(R u7 Z1145 7),Z5209,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,(R (R Z5631 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u121 Z2959 121),(R Z6208 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4926,Z7603,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1393,Z5285,Z1393,Z1393⟩,⟨Z2316,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2316,Z2316⟩,⟨(R u126 Z3306 126),(R (R Z6547 u28 28) u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z655,Z5012,(R (R (R Z7751 u28 28) u99 99) u111 111),Z655⟩,⟨Z1651,Z5471,Z1651,Z1651⟩,⟨Z2572,Z5776,Z2572,Z2572⟩,⟨Z3510,Z6825,Z3510,Z3510⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5111 u84 84) u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u104 Z1856 104),Z5552,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2717 u84 84),(R (R Z5861 u63 63) u127 127),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3732,(R (R Z7016 u99 99) u101 101),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z270,(R Z4405 u117 117),(R Z7386 u101 101),Z270⟩,⟨Z1205,Z5230,Z1205,Z1205⟩,⟨Z2206,Z5650,Z2206,Z2206⟩,⟨(R u121 Z3046 121),Z6304,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4957,(R (R Z7646 u28 28) u101 101),(R (R Z545 u67 67) u79 79)⟩,⟨Z1461,Z5304,Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z5722,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3351,Z6588,Z3351,Z3351⟩⟩,⟨⟨Z687,Z5030,(R (R Z7779 u99 99) u111 111),Z687⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨Z2626,Z5796,Z2626,Z2626⟩,⟨Z3547,(R Z6850 u101 101),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5136 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1931,Z5575,Z1931,Z1931⟩,⟨(R u62 Z2787 62),Z5964,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3763,(R Z7104 u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z7225,(R u65 Z23 65)⟩,⟨Z1078,(R Z5162 u84 84),Z1078,Z1078⟩,⟨(R u104 Z2067 104),Z5599,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6044,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4647 u63 63) u127 127),Z7466,(R u7 Z339 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5255,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2254,(R (R Z5671 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3121 u122 122),Z6444,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4982,(R (R Z7691 u28 28) u101 101),(R u76 Z592 76)⟩,⟨Z1554,Z5436,Z1554,Z1554⟩,⟨Z2454,(R (R Z5746 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3417,(R Z6738 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z5055 u63 63) u127 127),Z758,Z758⟩,⟨Z1755,Z5518,Z1755,Z1755⟩,⟨Z2673,(R (R Z5827 u63 63) u127 127),Z2673,Z2673⟩,⟨Z3620,(R Z6922 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7288,(R u65 Z66 65)⟩,⟨(R u82 Z1109 82),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2123 121),(R (R Z5616 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z6112,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z4911 u84 84),(R Z7582 u101 101),Z436⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R u76 Z2281 76),(R (R Z5692 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3195 126),Z6500,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z631,Z4999,(R Z7737 u28 28),Z631⟩,⟨Z1620,Z5457,Z1620,Z1620⟩,⟨(R u57 Z2516 57),Z5762,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3458,Z6809,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),(R Z5092 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R Z5538 u117 117),Z1818,Z1818⟩,⟨Z2695,(R Z5848 u117 117),Z2695,Z2695⟩,⟨Z3675,(R Z6989 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z7355 u28 28) u99 99),(R Z165 u12 12)⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨Z2175,Z5635,Z2175,Z2175⟩,⟨(R u121 Z2963 121),(R Z6232 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,Z4930,(R (R Z7612 u99 99) u101 101),Z484⟩,⟨(R u76 Z1426 76),Z5290,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2342 u101 101) u111 111),Z5709,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3319,(R Z6556 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z660,Z5016,(R (R (R Z7756 u28 28) u101 101) u111 111),Z660⟩,⟨(R Z1655 u94 94),Z5475,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2585 u18 18),Z5780,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3519,Z6830,Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5117 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1860,Z5557,Z1860,Z1860⟩,⟨Z2731,Z5866,Z2731,Z2731⟩,⟨Z3738,(R Z7025 u101 101),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z291,Z4423,Z7421,Z291⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5234 u63 63) u127 127),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2219,Z5654,Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z6320,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4961,(R (R Z7651 u28 28) u119 119),(R u76 Z576 76)⟩,⟨Z1471,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1471,Z1471⟩,⟨(R u126 Z2380 126),Z5726,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R Z6608 u101 101),Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z5035 u63 63) u127 127),(R Z7791 u111 111),Z696⟩,⟨Z1726,Z5496,Z1726,Z1726⟩,⟨Z2635,(R (R Z5801 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3589,Z6859,Z3589,Z3589⟩⟩,⟨⟨Z989,(R Z5142 u84 84),Z989,Z989⟩,⟨(R Z1948 u40 40),(R Z5581 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2809 126),Z5983,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3780,(R (R Z7131 u28 28) u101 101),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3833,(R Z7249 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1086,(R (R Z5168 u84 84) u117 117),Z1086,Z1086⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5603,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u104 Z2916 104),Z6060,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4691 u63 63) u127 127),(R (R Z7476 u101 101) u111 111),(R u1 Z389 1)⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨(R Z2267 u12 12),(R Z5676 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6460,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),Z4986,(R (R Z7696 u28 28) u119 119),(R u76 Z596 76)⟩,⟨Z1574,Z5443,Z1574,Z1574⟩,⟨(R Z2477 u64 64),Z5750,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3427,(R Z6757 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z778,(R Z5061 u84 84),Z778,Z778⟩,⟨Z1760,Z5524,Z1760,Z1760⟩,⟨Z2677,(R Z5833 u117 117),Z2677,Z2677⟩,⟨Z3644,Z6937,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨(R u82 Z1121 82),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2131,(R Z5621 u117 117),Z2131,Z2131⟩,⟨(R u57 Z2946 57),(R Z6148 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4917 u84 84) u117 117),(R Z7589 u28 28),(R u76 Z467 76)⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u76 Z2286 76),Z5696,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3202 126),Z6519,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5003,(R (R Z7741 u28 28) u99 99),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5463 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z5768,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z6814,Z3472,Z3472⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5097 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1826,Z5542,Z1826,Z1826⟩,⟨Z2703,(R Z5853 u117 117),Z2703,Z2703⟩,⟨Z3710,(R (R Z6995 u28 28) u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),(R Z7360 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z5221 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z2186 u122 122),Z5640,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6252,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4934,(R (R Z7620 u101 101) u111 111),(R Z514 u12 12)⟩,⟨(R u90 Z1433 90),(R Z5294 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z5713 u117 117),Z2348,Z2348⟩,⟨Z3324,(R Z6564 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z667,(R (R Z5020 u63 63) u127 127),(R Z7764 u28 28),Z667⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2599 82),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3525,(R Z6840 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z938,(R (R Z5123 u84 84) u117 117),Z938,Z938⟩,⟨(R Z1868 u99 99),Z5564,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2744,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2744,Z2744⟩,⟨Z3754,(R Z7058 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4431,(R Z7444 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),Z5238,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2238 u111 111),Z5658,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3092 u64 64),(R Z6328 u101 101),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4968,(R Z7661 u101 101),(R u76 Z580 76)⟩,⟨Z1487,Z5418,Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R (R Z5731 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z6660 u101 101),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z7801 u99 99),(R Z703 u94 94)⟩,⟨Z1735,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨(R Z2661 u119 119),(R Z5807 u117 117),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3603,(R Z6865 u99 99),Z3603,Z3603⟩⟩,⟨⟨Z1023,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1962 104),(R (R Z5586 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2816 126),Z5996,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3786,(R Z7146 u101 101),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39884 ok39884)
