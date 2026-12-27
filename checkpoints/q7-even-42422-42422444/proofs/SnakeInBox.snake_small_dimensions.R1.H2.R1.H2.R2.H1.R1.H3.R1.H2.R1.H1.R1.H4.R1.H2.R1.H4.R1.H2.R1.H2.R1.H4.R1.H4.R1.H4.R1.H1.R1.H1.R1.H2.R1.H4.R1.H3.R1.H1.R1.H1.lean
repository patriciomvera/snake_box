import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s31625 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412724187497681911832) (lf 155653) (lf 155653)) (node (lf 4228243495) (lf 9372063002007264231514) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 101166076461092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 991349)) (node (node (lf 3288473613) (lf 136353804124246) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 101164197281800) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 936845486496284720) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 963870386419851410) (lf 139652607492186) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 56630687948871) (lf 747678908983590932) (lf 56630687948871) (lf 56630687948871)) (lf 8634112179769926238370) (lf 3260753)) (node (node (lf 1008894837821472912) (lf 8855401037858544992332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 891795196571336726) (lf 1695823) (lf 1695823)) (lf 7315693645) (lf 3473789))) (node (node (node (lf 1409392645) (lf 9371999915328597213208) (lf 1409392645) (lf 1409392645)) (node (lf 7583703057) (lf 9372026978707803340900) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 936849888703545382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130775)) (node (node (lf 14027071633) (lf 131956697071716) (lf 14027071633) (lf 14027071633)) (node (lf 105015575691422) (lf 7010429357724455305228) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202833862871) (lf 111063023157322) (lf 140202833862871) (lf 140202833862871)) (lf 3195163)) (node (node (lf 101715631349911) (lf 131957099724906) (lf 101715631349911) (lf 101715631349911)) (node (lf 14027366537) (lf 7674755343157132083220) (lf 14027366537) (lf 14027366537)) (lf 61029942616103) (lf 3490139)) (node (node (lf 12013887651) (lf 8412679184486756958292) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 84669375381530) (lf 14966972619) (lf 14966972619)) (lf 132507192090799) (lf 125354526933016))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466517) (lf 666607517547266056) (lf 1466517) (lf 1466517)) (node (lf 48934106603545) (lf 91266445148198) (lf 48934106603545) (lf 48934106603545)) (lf 16712122552)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 8781397853597086302220) (lf 13356277955) (lf 13356277955)) (node (lf 9371950412022486253726) (lf 909831585313407038) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326251)) (node (node (lf 14631026843) (lf 8412679167994082541622) (lf 14631026843) (lf 14631026843)) (node (lf 129206509478091) (lf 7453205264187376533526) (lf 129206509478091) (lf 129206509478091)) (lf 1108012517094375590) (lf 3359079)) (node (node (lf 126455515504802) (lf 9371972926716181774420) (lf 126455515504802) (lf 126455515504802)) (node (lf 132506252353743) (lf 101165807894560) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762365821102) (lf 7896026202248525037592))) (node (node (node (lf 253969) (lf 139651667968076) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 738665112659066888) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 1071957878195994672) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3318163)) (node (node (lf 10256632915856673923090) (lf 128657088397396) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11953940565911115702276) (lf 1071933684510949388) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709957996704) (lf 999907975907491910) (lf 123709957996704) (lf 123709957996704)) (lf 3260741)) (node (node (lf 12819112095) (lf 8855473083357955145782) (lf 12819112095) (lf 12819112095)) (node (lf 51132727140421) (lf 792716004769005590) (lf 51132727140421) (lf 51132727140421)) (lf 61030076604459) (lf 3391859)) (node (node (lf 1400875) (lf 8855464093750886432854) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1071944679627096096) (lf 14430150867) (lf 14430150867)) (lf 132507124760752) (lf 8412670144302153367576)))) (node (node (node (node (lf 548899) (lf 9150593950447406153752) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 9371972933313251541088) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1071946878650482724) (lf 117112149942421) (lf 117112149942421)) (lf 8523817079)) (node (node (lf 5435957257) (lf 128657491050586) (lf 5435957257) (lf 5435957257)) (node (lf 4228210715) (lf 855758702970912776) (lf 4228210715) (lf 4228210715)) (node (lf 69825364451415) (lf 1071953475720118320) (lf 69825364451415) (lf 69825364451415)) (lf 3326223)) (node (node (lf 48929945346069) (lf 131956428636256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1468229559387799623) (lf 792714905257377812) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 107598678076773038304280644) (lf 3490133)) (node (node (lf 123156108083344) (lf 9150566957436944203852) (lf 123156108083344) (lf 123156108083344)) (node (lf 7449747535) (lf 82470352125974) (lf 7449747535) (lf 7449747535)) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1671244) (lf 4630683653) (lf 4630683653)) (node (lf 131953275027600) (lf 9372063008604333998182) (lf 131953275027600) (lf 131953275027600)) (node (lf 118211661586583) (lf 1071957877524906022) (lf 118211661586583) (lf 118211661586583)) (lf 17114783927)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (node (lf 1144019320927797406) (lf 7674512144379207122956) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245099727) (lf 122058139484248) (lf 122610245099727) (lf 122610245099727)) (lf 3178785)) (node (node (lf 101715631349897) (lf 139654083887216) (lf 101715631349897) (lf 101715631349897)) (node (lf 13289160840) (lf 999880487445659668) (lf 13289160840) (lf 13289160840)) (lf 108203214782563847118798918) (lf 3277151)) (node (node (lf 15369281699) (lf 9371909876321398472788) (lf 15369281699) (lf 15369281699)) (node (lf 16040845519) (lf 828753601639006240) (lf 16040845519) (lf 16040845519)) (lf 140203907735759) (lf 136349643374616))) (node (node (node (lf 10268844169) (lf 131953610063926) (lf 10268844169) (lf 10268844169)) (node (lf 12416491669) (lf 675614717875765256) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769429) (lf 101166479114282) (lf 66526963769429) (lf 66526963769429)) (lf 2089087)) (node (node (lf 10182981044251920580612) (lf 119860458373196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 7453277316283856453644) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 999903577189843006) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 2214846491) (lf 9150548930943806783542) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 720658410730946582) (lf 129206509461699) (lf 129206509461699)) (lf 66527500755045) (lf 3359083)) (node (node (lf 3288653861) (lf 8855491114249139077204) (lf 3288653861) (lf 3288653861)) (node (lf 132506252353741) (lf 855771896036704288) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946225) (lf 8633895965198249279512))) (node (node (node (lf 647215) (lf 125358553464916) (lf 647215) (lf 647215)) (node (lf 105015642841255) (lf 7010510420318724866056) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 855780692129726512) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 10256777044239291965458) (lf 119861129461846) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 117111747289283) (lf 675621313871790100) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 999910174259609674) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 14966579355) (lf 9372062982216054931510) (lf 14966579355) (lf 14966579355)) (node (lf 51132458639373) (lf 909828289865531414) (lf 51132458639373) (lf 51132458639373)) (lf 131407411962027) (lf 3408249)) (node (node (lf 128654538793122) (lf 9371981935014948159574) (lf 128654538793122) (lf 128654538793122)) (node (lf 14698602707) (lf 828753601907441700) (lf 14698602707) (lf 14698602707)) (lf 974899) (lf 9371900836136794882072)))) (node (node (node (node (lf 1335443) (lf 8855464059666025971736) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 9150666047623862812768) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 792724799788285990) (lf 117112082825364) (lf 117112082825364)) (lf 8523800679)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (node (lf 516151) (lf 5534689831825006821388) (lf 516151) (lf 516151)) (node (lf 105785658228184424664121374) (lf 936853188446388286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326229)) (node (node (lf 18143619751945) (lf 128658162139236) (lf 18143619751945) (lf 18143619751945)) (node (lf 14430101703) (lf 101165002719252) (lf 14430101703) (lf 14430101703)) (lf 125909316706469) (lf 3178841)) (node (node (lf 2886000675) (lf 8855464088253328293964) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7010483408616565243930) (lf 6375989319) (lf 6375989319)) (lf 61030076833839) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1835104) (lf 11074084997) (lf 11074084997)) (node (lf 1499315) (lf 87968782811168) (lf 1499315) (lf 1499315)) (node (lf 1108007568553951430) (lf 855775195645329446) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372063017957162926262)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (node (lf 21475344416) (lf 8781316788803793485836) (lf 21475344416) (lf 21475344416)) (node (lf 140202699612319) (lf 882809986475393086) (lf 140202699612319) (lf 140202699612319)) (lf 3326241)) (node (node (lf 828746454143238280) (lf 7896161326730020814902) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 50033081294923) (lf 5903651740395191353366) (lf 50033081294923) (lf 50033081294923)) (lf 127008828350631) (lf 3440993)) (node (node (lf 3691372583) (lf 8412724220483030745172) (lf 3691372583) (lf 3691372583)) (node (lf 12396716465226540220432) (lf 7674611234566125731872) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 131407411994799) (lf 117657945423896))) (node (node (node (lf 1207006482650996740) (lf 117661435084876) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 34638307581975) (lf 7010483398720960593928) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498068) (lf 909820589123387434) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 1720444884563509310)) (node (node (lf 14295408787) (lf 128656551526476) (lf 14295408787) (lf 14295408787)) (node (lf 15235375299) (lf 936849886958714892) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 1071961172301643838) (lf 53332287299617) (lf 53332287299617)) (lf 3375425)) (node (node (lf 2080595991) (lf 8634085132875273601078) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576194228418) (lf 747680007421476886) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 8121032807) (lf 3285391)) (node (node (lf 7046832167) (lf 9150566962934502342742) (lf 7046832167) (lf 7046832167)) (node (lf 15101206673) (lf 891800693055733792) (lf 15101206673) (lf 15101206673)) (lf 62129454063665) (lf 7896125281440327368728))) (node (node (node (lf 1695889) (lf 136353669906516) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 828759097586614280) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 7674737344151785357360) (lf 122060489179290) (lf 122060489179290)) (lf 3227913)) (node (node (lf 118209782161559) (lf 128657222615126) (lf 118209782161559) (lf 118209782161559)) (node (lf 13758931077) (lf 828750302298767380) (lf 13758931077) (lf 13758931077)) (node (lf 15772459235) (lf 114356189331536) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 1318945) (lf 8486457149184428113996) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 101165136936982) (lf 114912724082829) (lf 114912724082829)) (lf 130857656139946) (lf 3506553)) (node (node (lf 1433647) (lf 9372026971011221946454) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 828759099465662500) (lf 14698569875) (lf 14698569875)) (lf 13651122103079349665842) (lf 8486466127796380549144)))) (node (node (node (node (lf 872488965) (lf 9150620972045170425880) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 9371981942711529554020) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 855785095410728998) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 10805715081) (lf 136354475212896) (lf 10805715081) (lf 10805715081)) (node (lf 8523341879) (lf 6124985642184786214924) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195727) (lf 1071961177267748926) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 88520954929301) (lf 128658296356966) (lf 88520954929301) (lf 88520954929301)) (node (lf 1035945575865442498) (lf 855765300040679444) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 125909249589412) (lf 3359067)) (node (node (lf 15235063971) (lf 8855473095452583051340) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 101165405372442) (lf 14027448519) (lf 14027448519)) (lf 110621361574202983892762670) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 1966192) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 6124985639985762959368) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 909818391173873702) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1693419988264583256)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 675616916899020812) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 8191246185913173721150) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309863)) (node (node (lf 1270064574955216914) (lf 8634031089679745056822) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12175328513094859710530) (lf 6493974572352735019030) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 135805189808295) (lf 3391845)) (node (node (lf 100617059360931) (lf 9371954912317672259668) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085573325) (lf 792721501253402656) (lf 123709085573325) (lf 123709085573325)) (lf 140203773452463) (lf 131951596797976))) (node (node (node (lf 9664831620) (lf 126457528238156) (lf 9664831620) (lf 9664831620)) (node (lf 11437512784544503480342) (lf 6493992579054663139336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987481624) (lf 891813893100847152) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 140204243271870)) (node (node (lf 14295408773) (lf 117661971955796) (lf 14295408773) (lf 14295408773)) (node (lf 11953940565911115702338) (lf 891789699013197836) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 12986944727638820388896) (lf 936857581124190278) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 6375596055) (lf 8634103147273783115830) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 7010555464011580047382) (lf 1679437) (lf 1679437)) (lf 8121098345) (lf 3441009)) (node (node (lf 7046733833) (lf 9150593984532266614870) (lf 7046733833) (lf 7046733833)) (node (lf 1728595) (lf 936836689329520672) (lf 1728595) (lf 1728595)) (lf 132507191877809) (lf 9150503878454858579992))) (node (node (node (lf 113261375897744) (lf 125358687682646) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076626847213796245654) (lf 792708308187611144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 909823887658270768) (lf 6241869901) (lf 6241869901)) (lf 3195149)) (node (node (lf 819742003801809042) (lf 125358956118106) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 125908377247941) (lf 7010501419716539875348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 130849266532440) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 10625756950164884619280) (lf 9371900864724097204300) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 936861435992506508) (lf 855766398478565398) (lf 936861435992506508) (lf 936861435992506508)) (lf 7315742821) (lf 3375485)) (node (node (lf 7449485359) (lf 8855464095949909688410) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 8781442902787499622436) (lf 51133264076869) (lf 51133264076869)) (lf 1859795) (lf 9371909843336049639448))))) (node (node (node (node (node (lf 548869) (lf 8486511163792654336024) (lf 548869) (lf 548869)) (node (lf 7449600047) (lf 8486529217773582450784) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 855774095059959844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958565)) (node (node (lf 5435957261) (lf 139652339056726) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297241) (lf 101164197412872) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 8781587024572645507120) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (node (lf 1468220762757849154) (lf 765693307493105684) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1876069) (lf 3342673)) (node (node (lf 123156108132504) (lf 8265123241897275113548) (lf 123156108132504) (lf 123156108132504)) (node (lf 5436465227) (lf 909809594007109654) (lf 5436465227) (lf 5436465227)) (lf 1957999) (lf 3506557))) (node (node (node (lf 2483134469) (lf 9150666008041444212760) (lf 2483134469) (lf 2483134469)) (node (lf 11879694480) (lf 8855491124144743727206) (lf 11879694480) (lf 11879694480)) (node (lf 103367511405016791359471638) (lf 101166210547750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712130743)) (node (node (lf 14027202705) (lf 136354743648356) (lf 14027202705) (lf 14027202705)) (node (lf 139650796011694) (lf 7231790286609372577804) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025162911) (lf 111063023288394) (lf 123710025162911) (lf 123710025162911)) (lf 3244315)) (node (node (lf 101715094462601) (lf 136355146301546) (lf 101715094462601) (lf 101715094462601)) (node (lf 13960265924) (lf 936830092259754004) (lf 13960265924) (lf 13960265924)) (lf 57731273252903) (lf 3162463)) (node (node (lf 15235113123) (lf 8486466160781729382484) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 738678305724858400) (lf 16040714443) (lf 16040714443)) (lf 140203907735783) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (node (lf 12013838485) (lf 666607518621007880) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769431) (lf 999890383721447462) (lf 66526963769431) (lf 66526963769431)) (lf 2039992)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 6494019602851450667020) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 936853182003937342) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 14631002258) (lf 8486466144289054965814) (lf 14631002258) (lf 14631002258)) (node (lf 120410282221763) (lf 7674566193072293806102) (lf 120410282221763) (lf 120410282221763)) (lf 1108016365720617126) (lf 3424615)) (node (node (lf 126456052375714) (lf 8855473099850629562452) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101206733) (lf 999900283084193824) (lf 15101206733) (lf 15101206733)) (lf 9372026984762097385646) (lf 8264961083723387158552))) (node (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 8781388844198808289288) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 7231979457584931782704) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3350935)) (node (node (lf 10256777031044749778962) (lf 131955623329876) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 13758931139) (lf 828744804740546580) (lf 13758931139) (lf 13758931139)) (node (lf 123709957996704) (lf 8781650087062056714310) (lf 123709957996704) (lf 123709957996704)) (lf 3342661)) (node (node (lf 14966595743) (lf 9150620988537844842550) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 8781442895090918227990) (lf 44535388872717) (lf 44535388872717)) (lf 13355938164705535475786) (lf 3473779)) (node (node (lf 1342130966160039970) (lf 9150611998930776129622) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 14698586323) (lf 999887085186564128) (lf 14698586323) (lf 14698586323)) (lf 16174940336) (lf 8486457120597125791768)))) (node (node (node (node (lf 1204357) (lf 9371954879332323426328) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 8855473106447699329120) (lf 16040468655) (lf 16040468655)) (node (lf 14295908548) (lf 828755801064947750) (lf 14295908548) (lf 14295908548)) (lf 8121147495)) (node (node (lf 3288604689) (lf 131956025983066) (lf 3288604689) (lf 3288604689)) (node (lf 172627486720042) (lf 999873890375893000) (lf 172627486720042) (lf 172627486720042)) (node (lf 69825364418639) (lf 1071953475720249392) (lf 69825364418639) (lf 69825364418639)) (lf 3178773)) (node (node (lf 18143619768329) (lf 136354475212896) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736550504854511682) (lf 855785094202769428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 107598678076773038304280612) (lf 3359063)) (node (node (lf 1335331) (lf 8486511192379956658252) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1071939182068957206) (lf 5302214727) (lf 5302214727)) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (node (lf 16107577488) (lf 9150666053121420951658) (lf 16107577488) (lf 16107577488)) (node (lf 135804653068487) (lf 7305766428382346068006) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (node (lf 1144019320927797406) (lf 666609716570521612) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 12348883032) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)) (node (node (lf 6789122479188201341064) (lf 139654620758136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13960265864) (lf 81370840498196) (lf 13960265864) (lf 13960265864)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 15369281669) (lf 8265123246295321624660) (lf 15369281669) (lf 15369281669)) (node (lf 1712209) (lf 7674593220167616217120) (lf 1712209) (lf 1712209)) (lf 140203907735727) (lf 139648178307096))) (node (node (node (lf 83572548509828) (lf 136351656640566) (lf 83572548509828) (lf 83572548509828)) (node (lf 1351829) (lf 6125039683181291503624) (lf 1351829) (lf 1351829)) (node (lf 53332287332377) (lf 855777393594843178) (lf 53332287332377) (lf 53332287332377)) (lf 69826438225983)) (node (node (lf 10182981044251920580612) (lf 123158993305676) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 792710506137124876) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 104460584681534) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 2214846487) (lf 9371909859828724056118) (lf 2214846487) (lf 2214846487)) (node (lf 129207314800843) (lf 7010501420816051503126) (lf 129207314800843) (lf 129207314800843)) (lf 7047274597) (lf 3391851)) (node (node (lf 2617548809) (lf 9150666041026793046100) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556881) (lf 855771897110446112) (lf 123709085556881) (lf 123709085556881)) (lf 62129856913489) (lf 8855256894083166552088))) (node (node (node (lf 1216014783430770704) (lf 126458065109076) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015642841239) (lf 747672310840082440) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 8191210149419573297200) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (node (lf 125908377182403) (lf 675621314945531924) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 111057654448202) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 12819095703) (lf 8043735291414593568844) (lf 12819095703) (lf 12819095703)) (node (lf 59928551661581) (lf 936849887629803542) (lf 59928551661581) (lf 59928551661581)) (lf 131407411765419) (lf 3424633)) (node (node (lf 15704899755) (lf 8855491115348650704982) (lf 15704899755) (lf 15704899755)) (node (lf 14430134467) (lf 7010510435711887654948) (lf 14430134467) (lf 14430134467)) (lf 811091) (lf 8043744270026546003992)))) (node (node (node (node (lf 1597587) (lf 9371972893730832941080) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 9372063005305799114848) (lf 12819226791) (lf 12819226791)) (node (lf 14295793812) (lf 8191147093527231856678) (lf 14295793812) (lf 14295793812)) (lf 8523800663)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (node (lf 1040447) (lf 5682263784414951669772) (lf 1040447) (lf 1040447)) (node (lf 105785658228184424395685918) (lf 104465953390654) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162391)) (node (node (lf 48930482233365) (lf 131956697071716) (lf 48930482233365) (lf 48930482233365)) (node (lf 15503843527) (lf 7231979442191768993812) (lf 15503843527) (lf 15503843527)) (lf 15369781444) (lf 3227993)) (node (node (lf 11208532131) (lf 9150611993433217990732) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 7674566195271317061658) (lf 7449731143) (lf 7449731143)) (lf 69826438291503) (lf 1245208))) (node (node (node (lf 13221568645) (lf 1867876) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 101166210785318) (lf 1466531) (lf 1466531)) (node (lf 999917328870719638) (lf 8781505954281794551846) (lf 999917328870719638) (lf 999917328870719638)) (lf 2039929)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (node (lf 175926021586976) (lf 6493929530858903093260) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202699579599) (lf 882809987549134910) (lf 140202699579599) (lf 140202699579599)) (lf 3162407)) (node (node (lf 828750302635278472) (lf 8265096208204882935862) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 58829174317131) (lf 6493947550754970746902) (lf 58829174317131) (lf 58829174317131)) (lf 135805726941383) (lf 3490145)) (node (node (lf 6912598055) (lf 8486511196778003169364) (lf 6912598055) (lf 6912598055)) (node (lf 12396716473473078771728) (lf 7010555469509138186272) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203773485263) (lf 123155503644696))) (node (node (node (lf 1207006482650996740) (lf 119860458373196) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11437260579116744491030) (lf 720650713075810312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210438565912) (lf 909820590197129258) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 140204310388959)) (node (node (lf 10268876933) (lf 131955086458956) (lf 10268876933) (lf 10268876933)) (node (lf 8338874188302428700867) (lf 101164465717260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 909835982286176326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)) (node (node (lf 4228112411) (lf 8855446061760190873654) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173398221003) (lf 747680008495218710) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66528037642341) (lf 3309935)) (node (node (lf 7046750217) (lf 8412724221582542372950) (lf 7046750217) (lf 7046750217)) (node (lf 16174948497) (lf 891800694129475616) (lf 16174948497) (lf 16174948497)) (lf 13577312605488510992464) (lf 8265060162915189489688))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 7010555456314998652936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 891809489148756016) (lf 120410617757850) (lf 120410617757850)) (lf 3260681)) (node (node (lf 100615985488019) (lf 131955757547606) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369674949) (lf 7674566191972782178324) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 1071971067906162768) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 6509830175) (lf 8634031101774372962380) (lf 6509830175) (lf 6509830175)) (node (lf 112713566560397) (lf 7305766419586253045782) (lf 112713566560397) (lf 112713566560397)) (lf 130857655943338) (lf 3539321)) (node (node (lf 3288719403) (lf 9372062999808240975958) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 7010555471708161441828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023651) (lf 8634040080386325397528)))) (node (node (node (node (lf 1409359877) (lf 9371981900930087698456) (lf 1409359877) (lf 1409359877)) (node (lf 401455) (lf 9150639028225121796196) (lf 401455) (lf 401455)) (node (lf 48934106488855) (lf 882806693175001126) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (node (lf 69823216672815) (lf 6272559594774731063308) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 107764488273988) (lf 140202833862875) (lf 140202833862875)) (lf 3293463)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027382981) (lf 7453376399873705295892) (lf 14027382981) (lf 14027382981)) (lf 15369535652) (lf 3391835)) (node (node (lf 11476983971) (lf 9150621000632472748108) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 855768597501820954) (lf 14966989007) (lf 14966989007)) (lf 132507192090855) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 2031736) (lf 11074183301) (lf 11074183301)) (node (lf 1515699) (lf 6493920521460625080328) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 8781559997477323096102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 8781325796003048243212) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194654) (lf 891817186803892286) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457321)) (node (node (lf 120407194820755) (lf 8855392018564662329398) (lf 120407194820755) (lf 120407194820755)) (node (lf 12175328519692063694914) (lf 828750302432985110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1108016365720846534) (lf 3424613)) (node (node (lf 127005875298467) (lf 8486529211176512684116) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178595533) (lf 8781442900588476366880) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762366017742) (lf 136349643374616))) (node (node (node (lf 112159850864772) (lf 128656551526476) (lf 112159850864772) (lf 112159850864772)) (node (lf 101717107957927) (lf 828752500516749320) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 936849889374634032) (lf 1794139) (lf 1794139)) (lf 140204243140798)) (node (node (lf 954846693886673028) (lf 123159530176596) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953868503918561476612) (lf 936825695286984716) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025113761) (lf 8781587036667273412678) (lf 123710025113761) (lf 123710025113761)) (lf 3178821)) (node (node (lf 6375858207) (lf 8855464076158700388406) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 7453277321781414592534) (lf 44535388921925) (lf 44535388921925)) (lf 13282196226605860044900) (lf 3457393)) (node (node (lf 7046832137) (lf 9371954913417183887446) (lf 7046832137) (lf 7046832137)) (node (lf 5839167571) (lf 8781587015776552484896) (lf 5839167571) (lf 5839167571)) (lf 16175186128) (lf 7896161310237346398232))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8781442887394336833544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 909823888732012592) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 963857191877664914) (lf 128657491050586) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 125908377182341) (lf 6494001592850987663380) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1071978764487688286) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 123705863954585) (lf 8265105227498765598796) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362968260748) (lf 8191210135125922136086) (lf 114362968260748) (lf 114362968260748)) (lf 7315742797) (lf 3391869)) (node (node (lf 3154468903) (lf 9150612001129799385178) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 855785095276511268) (lf 51133264076821) (lf 51133264076821)) (lf 1859763) (lf 8265123213309972791320))))) (node (node (node (node (node (lf 286739) (lf 8634085116382599184408) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 8855464099248444571744) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726246480931749908) (lf 855774096133701668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958549)) (node (node (lf 2214731785) (lf 123159932829786) (lf 2214731785) (lf 2214731785)) (node (lf 16711622809) (lf 855758701897170952) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 999895880608448560) (lf 69825498701915) (lf 69825498701915)) (lf 3260687)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (node (lf 1468229558850871362) (lf 7010555462912068419604) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 57731139018789) (lf 3391829)) (node (node (lf 123156108132496) (lf 8412697194487219961932) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436465223) (lf 909809595080851478) (lf 5436465223) (lf 5436465223)) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 4630618117) (lf 9372026936926361485336) (lf 4630618117) (lf 4630618117)) (node (lf 16107577518) (lf 9150639029324633423974) (lf 16107577518) (lf 16107577518)) (node (lf 122609976631495) (lf 999900283486847014) (lf 122609976631495) (lf 122609976631495)) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 139650796011678) (lf 7305577262904345001996) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202833862863) (lf 114361558040656) (lf 140202833862863) (lf 140202833862863)) (lf 3277083)) (node (node (lf 88520954912905) (lf 139653681234026) (lf 88520954912905) (lf 88520954912905)) (node (lf 114362498449544) (lf 936830093333495828) (lf 114362498449544) (lf 114362498449544)) (lf 65428391780423) (lf 3211615)) (node (node (lf 8338730055520019054755) (lf 8855401042256591503444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 738678306798600224) (lf 14966972615) (lf 14966972615)) (lf 132507192058063) (lf 128653061865496))) (node (node (node (lf 1188963496839159812) (lf 123157516910646) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1515685) (lf 828744803935240200) (lf 1515685) (lf 1515685)) (node (lf 53332287348761) (lf 8781650069469870669862) (lf 53332287348761) (lf 53332287348761)) (lf 893021)) (node (node (lf 1220629) (lf 116561923440716) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 7010555458514021908492) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 936853183077679166) (lf 53332690051161) (lf 53332690051161)) (lf 3408183)) (node (node (lf 119857371898002) (lf 8634040096878999814198) (lf 119857371898002) (lf 119857371898002)) (node (lf 129206375243971) (lf 720658409657204758) (lf 129206375243971) (lf 129206375243971)) (lf 9076870067985174806694) (lf 3457383)) (node (node (lf 126456052433063) (lf 9150621005030519259220) (lf 126456052433063) (lf 126456052433063)) (node (lf 16174948557) (lf 7305766425083811184672) (lf 16174948557) (lf 16174948557)) (lf 9372022478413690945710) (lf 8412535036313332006936))) (node (node (node (lf 647185) (lf 119860995244116) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 6494001586253917896712) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 7305766433879904206896) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 10256777044238889312274) (lf 136353669906516) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 14295802051) (lf 7010438369321756573716) (lf 14295802051) (lf 14295802051)) (node (lf 15101198496) (lf 1071965570348154950) (lf 15101198496) (lf 15101198496)) (lf 3162439)) (node (node (lf 10671579287) (lf 9371981917422762115126) (lf 10671579287) (lf 10671579287)) (node (lf 51132727140365) (lf 855785094336987158) (lf 51132727140365) (lf 51132727140365)) (lf 13355938164705535475754) (lf 3252619)) (node (node (lf 129204361715875) (lf 9371972927815693402198) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916739) (lf 1071944679627227168) (lf 14295916739) (lf 14295916739)) (lf 974947) (lf 8634031073187070640152)))) (node (node (node (node (lf 1335429) (lf 8486529178191163850776) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 9150621011627589025888) (lf 11745452199) (lf 11745452199)) (node (lf 14295908500) (lf 828759099599880230) (lf 14295908500) (lf 14295908500)) (lf 8121147479)) (node (node (lf 5436088337) (lf 136354072559706) (lf 5436088337) (lf 5436088337)) (node (lf 172627486720026) (lf 74773770731528) (lf 172627486720026) (lf 172627486720026)) (node (lf 105785658228184424664186958) (lf 882809992917844030) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195157)) (node (node (lf 48930482233367) (lf 139653010145376) (lf 48930482233367) (lf 48930482233367)) (node (lf 14430036163) (lf 936849887495585812) (lf 14430036163) (lf 14430036163)) (lf 107598678076771388835266596) (lf 3424599)) (node (node (lf 2617548835) (lf 9150593979034708475980) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 999881587628425238) (lf 6375989323) (lf 6375989323)) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9372063010803357253738) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 855775194571587622) (lf 122609976533143) (lf 122609976533143)) (lf 16577781943)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (node (lf 4228259873) (lf 8191020978444014092300) (lf 4228259873) (lf 4228259873)) (node (lf 122610245099679) (lf 130854232637528) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 720660063086346376) (lf 8486421108292781178934) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13960249480) (lf 999880488116797460) (lf 13960249480) (lf 13960249480)) (lf 131407143526599) (lf 3342687)) (node (node (lf 125355399856260) (lf 8412697198885266473044) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192781) (lf 747685504979615776) (lf 62128917192781) (lf 62128917192781)) (lf 140203773485287) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (node (lf 101167016476820) (lf 6493974564656153624584) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426865689) (lf 891806190613872682) (lf 66526426865689) (lf 66526426865689)) (lf 1720444884563640414)) (node (node (lf 10268876947) (lf 125358016593996) (lf 10268876947) (lf 10268876947)) (node (lf 15235342531) (lf 8781442889593360089100) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 1071961172301512766) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 4228128799) (lf 8412724203990356328502) (lf 4228128799) (lf 4228128799)) (node (lf 129207314768067) (lf 738672809240461334) (lf 129207314768067) (lf 129207314768067)) (lf 66528037642343) (lf 3457387)) (node (node (lf 7046750245) (lf 8412697199984778100822) (lf 7046750245) (lf 7046750245)) (node (lf 132505178579089) (lf 7453376406470775062560) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913457) (lf 9371765728147973521432))) (node (node (node (lf 1302673) (lf 128657088397396) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 8191102041038283653128) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 855780693203468336) (lf 122060489244874) (lf 122060489244874)) (lf 3178761)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295867589) (lf 7674539170375017906196) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 1071967769371279434) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 14966579351) (lf 8265096220299510841420) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114947140) (lf 101165136805910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 129207851638955) (lf 3449251)) (node (node (lf 15704875170) (lf 9371999949413457674326) (lf 15704875170) (lf 15704875170)) (node (lf 14430134419) (lf 747687704002871332) (lf 14430134419) (lf 14430134419)) (lf 811059) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597603) (lf 8634112137980363456536) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 8855473108646722584676) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 792724800862027814) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 11879456909) (lf 128657893703776) (lf 11879456909) (lf 11879456909)) (node (lf 4228309039) (lf 5903624713299868942348) (lf 4228309039) (lf 4228309039)) (node (lf 105785658223678075989245982) (lf 999903583229689918) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211543)) (node (node (lf 48929945329673) (lf 136354743648356) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503909063) (lf 7674701299961603538964) (lf 15503909063) (lf 15503909063)) (lf 15369781412) (lf 3277145)) (node (node (lf 11476967587) (lf 9371972922318135263308) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 110620845065368920025317422) (lf 100065759117336))) (node (node (node (lf 10000375941) (lf 1884262) (lf 10000375941) (lf 10000375941)) (node (lf 1466515) (lf 999903578733396030) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 7453376409769309945894) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (node (lf 21475229728) (lf 828744804203675660) (lf 21475229728) (lf 21475229728)) (node (lf 140202699579551) (lf 7674737351848366751806) (lf 140202699579551) (lf 140202699579551)) (lf 3227943)) (node (node (lf 828750302635262088) (lf 8412670160794827784246) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 58829979623499) (lf 828747003898052630) (lf 58829979623499) (lf 58829979623499)) (lf 135805726941351) (lf 3514795)) (node (node (lf 6912663591) (lf 8855446078252865290324) (lf 6912663591) (lf 6912663591)) (node (lf 12396716473473078755344) (lf 7305703374689027883040) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203773485231) (lf 125354526933016))) (node (node (node (lf 147339658526733) (lf 123158993305676) (lf 147339658526733) (lf 147339658526733)) (node (lf 11437512784544503578662) (lf 720650714149552136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900403601495457816) (lf 93465468403754) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 140203773386943)) (node (node (lf 117108257235077) (lf 136353133035596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 101164465848332) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 909835983359918150) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440961)) (node (node (lf 6375596059) (lf 9371954895824997842998) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173263995074) (lf 765694407004733462) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584161893) (lf 3342703)) (node (node (lf 3288637449) (lf 8634085150467459645526) (lf 3288637449) (lf 3288637449)) (node (lf 132506252353681) (lf 7674755349754201849888) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488510992432) (lf 8412634115505134338072))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 792708307113869320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 891809490222497840) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295801989) (lf 720657310145576980) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 1071971067906293840) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 6509830169) (lf 8855392030659290234956) (lf 6509830169) (lf 6509830169)) (node (lf 114912724033677) (lf 7453340372176197894166) (lf 114912724033677) (lf 114912724033677)) (lf 129207784521898) (lf 3187075)) (node (node (lf 3288719399) (lf 8412724223781565628506) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 792723700276658212) (lf 1744981) (lf 1744981)) (lf 2023635) (lf 8855401009271242670104)))) (node (node (node (node (lf 2483101701) (lf 8855491081263790243864) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 9371999957110039068772) (lf 7583703087) (lf 7583703087)) (node (lf 52232641372183) (lf 891813892429758502) (lf 52232641372183) (lf 52232641372183)) (lf 17114800375)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (node (lf 140200551833775) (lf 6493920523659648335884) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 108864000032838) (lf 123710025195679) (lf 123710025195679)) (lf 3326231)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277897) (lf 7674737328758622568468) (lf 13356277897) (lf 13356277897)) (lf 1892455) (lf 3440987)) (node (node (lf 12013854883) (lf 9150666036628746534988) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 891797395594592282) (lf 16040730831) (lf 16040730831)) (lf 140203907735787) (lf 119856968712216))) (node (node (node (lf 13221666949) (lf 2080894) (lf 13221666949) (lf 13221666949)) (node (lf 12416606373) (lf 828743704423596040) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348821) (lf 936839988938145830) (lf 53332287348821) (lf 53332287348821)) (lf 2040054)) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 720652912099065868) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 8781541996272953114686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162411)) (node (node (lf 10604470418) (lf 9371900852629469298742) (lf 10604470418) (lf 10604470418)) (node (lf 113813212455107) (lf 7010483406417541988374) (lf 113813212455107) (lf 113813212455107)) (lf 1108016365720846502) (lf 3457381)) (node (node (lf 127005875364007) (lf 8855464092651374805076) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206735) (lf 855785095008075808) (lf 15101206735) (lf 15101206735)) (lf 9372026984762366017710) (lf 139648178307096))) (node (node (node (lf 13691388045) (lf 131955086458956) (lf 13691388045) (lf 13691388045)) (node (lf 101717107957911) (lf 7010501413119470108680) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 101166881636400) (lf 52232909905947) (lf 52232909905947)) (lf 140203706269886)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 8781587004781436207116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101313232) (lf 108858631192646) (lf 15101313232) (lf 15101313232)) (lf 3195205)) (node (node (lf 10805829787) (lf 9371972910223507357750) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 7674638250666331865110) (lf 44535388921869) (lf 44535388921869)) (lf 1925227) (lf 3482023)) (node (node (lf 1333122667527847972) (lf 8486529212276024311894) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6107603027) (lf 999887084515426336) (lf 6107603027) (lf 6107603027)) (lf 16175186096) (lf 8043735262827291246616))) (node (node (node (lf 1140957193) (lf 128657222615126) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 855785093397463048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8781560002974881234992) (lf 6510321741) (lf 6510321741)) (lf 3260685)) (node (node (lf 963870386017198226) (lf 131956025983066) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8412670172895966150788) (lf 828753600833699860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772442819) (lf 3211601)) (node (node (lf 123705863905425) (lf 8412679180088710447180) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713499443340) (lf 855766399552307222) (lf 112713499443340) (lf 112713499443340)) (lf 7584194661) (lf 3416479)) (node (node (lf 4228243499) (lf 9371972930014716657754) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 936849888569327652) (lf 48933972254741) (lf 48933972254741)) (lf 1728691) (lf 9150566928849641881624))))) (node (node (node (node (node (lf 548883) (lf 8855446045267516456984) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 9150612004428334268512) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400518164) (lf 90166933520420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023543)) (node (node (lf 3288473609) (lf 125358956118106) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475160) (lf 8191210127429340741640) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701911) (lf 96764003287088) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 13745439023113) (lf 128657893703776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468229559387742274) (lf 7674638249566820237332) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 59930162274341) (lf 3424597)) (node (node (lf 1008894837821472912) (lf 8855419052257054507084) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 936831192845123606) (lf 6376005711) (lf 6376005711)) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1490998) (lf 2483200005) (lf 2483200005)) (node (lf 131953275027600) (lf 9150666050922397696102) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976631447) (lf 101166210678822) (lf 122609976631447) (lf 122609976631447)) (lf 17114783959)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (node (lf 139650795946142) (lf 7453151215494289850380) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862815) (lf 114361558171728) (lf 140202833862815) (lf 140202833862815)) (lf 3326235)) (node (node (lf 101715094446217) (lf 136355548954736) (lf 101715094446217) (lf 101715094446217)) (node (lf 114362498449544) (lf 8781587009179482718228) (lf 114362498449544) (lf 114362498449544)) (lf 61029808136231) (lf 3244383)) (node (node (lf 1351717) (lf 9150548947436481200212) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 6494001599448057430048) (lf 16040714439) (lf 16040714439)) (lf 132507192058031) (lf 131951596797976))) (node (node (node (lf 10268778629) (lf 125356540198966) (lf 10268778629) (lf 10268778629)) (node (lf 1515669) (lf 675614716802023432) (lf 1515669) (lf 1515669)) (node (lf 66526426882073) (lf 8781442906086034505770) (lf 66526426882073) (lf 66526426882073)) (lf 208914994790492)) (node (node (lf 1243006692703223812) (lf 117661435084876) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15235326147) (lf 7305703363693911605260) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051105) (lf 8781587032269226901566) (lf 53332690051105) (lf 53332690051105)) (lf 3424567)) (node (node (lf 1302559) (lf 8855401025763917086774) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 8191075027137100775446) (lf 129207314784459) (lf 129207314784459)) (lf 62129454243941) (lf 3228009)) (node (node (lf 1035927981531652258) (lf 9371981933915436531796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027432081) (lf 7674701306558673305632) (lf 14027432081) (lf 14027432081)) (lf 1974385) (lf 8486322012608304431128))) (node (node (node (lf 647199) (lf 123159530176596) (lf 647199) (lf 647199)) (node (lf 135802102669463) (lf 828753600028393480) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 7674701315354766327856) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 10256777044239291973655) (lf 139652204838996) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 15369543875) (lf 7674521155976508391444) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 936859780147445834) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 12819095707) (lf 9372026953419035902006) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162573) (lf 891813891356016662) (lf 59928820162573) (lf 59928820162573)) (lf 131407411962059) (lf 3375481)) (node (node (lf 11678343330) (lf 9150621006130030886998) (lf 11678343330) (lf 11678343330)) (node (lf 14295916691) (lf 6494001601647080685604) (lf 14295916691) (lf 14295916691)) (lf 974931) (lf 8855392002071987912728)))) (node (node (node (node (lf 1597573) (lf 8634103130781108699160) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 9371981940512506298464) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 7010555472807673069606) (lf 117112082825364) (lf 117112082825364)) (lf 8121147447)) (node (node (lf 5436219409) (lf 139652607492186) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1071931485487693832) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 891817192172601406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227925)) (node (node (lf 48929945346057) (lf 126459138850916) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503777987) (lf 101165002588180) (lf 15503777987) (lf 15503777987)) (lf 107598678076773038304034852) (lf 3490135)) (node (node (lf 2885984291) (lf 9371954907919625748556) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1071939182069088278) (lf 7449731147) (lf 7449731147)) (lf 69826438324327) (lf 3506559))) (node (node (node (lf 10000343173) (lf 1785946) (lf 10000343173) (lf 10000343173)) (node (lf 450611) (lf 9372063014101892137072) (lf 450611) (lf 450611)) (node (lf 135804653068439) (lf 8191210143922015158310) (lf 135804653068439) (lf 135804653068439)) (lf 16577650871)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (node (lf 21475344432) (lf 666609717644263436) (lf 21475344432) (lf 21475344432)) (node (lf 140202699612367) (lf 130854232637544) (lf 140202699612367) (lf 140202699612367)) (lf 3277089)) (node (node (lf 828750302635278484) (lf 8633995060882726027318) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1663051) (lf 1071938082557460500) (lf 1663051) (lf 1663051)) (lf 131407143526567) (lf 3408225)) (node (node (lf 3691307043) (lf 9150566961834990714964) (lf 3691307043) (lf 3691307043)) (node (lf 12396644407632502292496) (lf 747685506053357600) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 131407411994831) (lf 116558433779736))) (node (node (node (lf 147335631970308) (lf 116561923440716) (lf 147335631970308) (lf 147335631970308)) (node (lf 1499191) (lf 828750301493461000) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 891806191687614506) (lf 66526963769369) (lf 66526963769369)) (lf 1720444884563640382)) (node (node (lf 117108257235091) (lf 126457528238156) (lf 117108257235091) (lf 117108257235091)) (node (lf 14161633475) (lf 855785093665898508) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 999903577860980798) (lf 53332555800609) (lf 53332555800609)) (lf 3350935)) (node (node (lf 6375612447) (lf 8486511180285328752694) (lf 6375612447) (lf 6375612447)) (node (lf 981897982156300482) (lf 828753600967917590) (lf 981897982156300482) (lf 981897982156300482)) (lf 7584161895) (lf 3162479)) (node (node (lf 3288653833) (lf 8855419057754612645974) (lf 3288653833) (lf 3288653833)) (node (lf 16175079633) (lf 7674737335355692335136) (lf 16175079633) (lf 16175079633)) (lf 62129856716849) (lf 7822338305145354944536))) (node (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 747672311913824264) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 8781505959779352690736) (lf 122060489244826) (lf 122060489244826)) (lf 3211529)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369609413) (lf 693635713455046676) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 1071967769371410506) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 14966841503) (lf 8412670172889455689804) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082885) (lf 999900282413105174) (lf 114912724082885) (lf 114912724082885)) (lf 130857656139978) (lf 3473785)) (node (node (lf 128654538793122) (lf 9150666042126304673878) (lf 128654538793122) (lf 128654538793122)) (node (lf 14698569923) (lf 747687705076613156) (lf 14698569923) (lf 14698569923)) (lf 679987) (lf 8412679151501408124952)))) (node (node (node (node (lf 106663500726404) (lf 8855473066865280729112) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 8781442903887011250214) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 6051198665889813790732) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195735) (lf 104465953521726) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 48930482233353) (lf 139653278580836) (lf 48930482233353) (lf 48930482233353)) (node (lf 127008023044291) (lf 855765298966937620) (lf 127008023044291) (lf 127008023044291)) (lf 125909249589412) (lf 3342681)) (node (node (lf 12013838499) (lf 8634112166567665778764) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 101165405241370) (lf 14027448523) (lf 14027448523)) (lf 110621361578709332299202606) (lf 112160387203096))) (node (node (node (lf 11074117765) (lf 1917034) (lf 11074117765) (lf 11074117765)) (node (lf 12282388643) (lf 5460866824533992112136) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 8191246172719034187814) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693419988264583272)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 7010438364923710062604) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 891817185730150462) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260711)) (node (node (lf 1269787) (lf 8486457137089800208438) (lf 1269787) (lf 1269787)) (node (lf 12175256455500821782594) (lf 7010456384819777716246) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407143297191) (lf 3375461)) (node (node (lf 10847144912193109418018) (lf 9150593983432754987092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027448525) (lf 7674638256163890004000) (lf 14027448525) (lf 14027448525)) (lf 140203773452495) (lf 126454038577176))) (node (node (node (lf 112709673787525) (lf 125358016593996) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578646) (lf 6125057697579801018376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498008) (lf 855785096081817648) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 140204243271902)) (node (node (lf 14295441557) (lf 139651667968076) (lf 14295441557) (lf 14295441557)) (node (lf 55531042086981) (lf 855760900920426508) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 8781560015069509140550) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522881)) (node (node (lf 4228112407) (lf 8486529194683838267446) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173398212802) (lf 828759098526138390) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121032805) (lf 3408241)) (node (node (lf 7046832165) (lf 8855446079352376918102) (lf 7046832165) (lf 7046832165)) (node (lf 8855446076609906966672) (lf 909815091565248544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13577312604388730732592) (lf 8633995044390051610648))) (node (node (node (lf 1695919) (lf 123159664394326) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 8191147077034557440008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 8781541988576371720240) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369543813) (lf 720657311219318804) (lf 15369543813) (lf 15369543813)) (node (lf 15772475619) (lf 122052770775128) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 6509830161) (lf 9150539935839179931724) (lf 6509830161) (lf 6509830161)) (node (lf 114362968260804) (lf 7674701301061115166742) (lf 114362968260804) (lf 114362968260804)) (lf 7584194667) (lf 3219847)) (node (node (lf 4228259887) (lf 9150593986731289870426) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 792723701350400036) (lf 51132995625029) (lf 51132995625029)) (lf 2023603) (lf 9150548914451132366872)))) (node (node (node (node (lf 4630585349) (lf 9150638986443679940632) (lf 4630585349) (lf 4630585349)) (node (lf 925745) (lf 9150666049822886068324) (lf 925745) (lf 925745)) (node (lf 103367511432038939215151174) (lf 909828290939273254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791)) (node (node (lf 11879587985) (lf 128658162139236) (lf 11879587985) (lf 11879587985)) (node (lf 140200551833759) (lf 828743704692031500) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025162959) (lf 1071965575314260038) (lf 123710025162959) (lf 123710025162959)) (lf 3162395)) (node (node (lf 88520954929289) (lf 139653412798566) (lf 88520954929289) (lf 88520954929289)) (node (lf 14027382921) (lf 891794097059708948) (lf 14027382921) (lf 14027382921)) (lf 61029942616135) (lf 3473755)) (node (node (lf 15235080355) (lf 8265105231896812109908) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 999883785980543002) (lf 13893198023) (lf 13893198023)) (lf 132507192090831) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 112162400469046) (lf 13221798021) (lf 13221798021)) (node (lf 1466533) (lf 7010429355525432049672) (lf 1466533) (lf 1466533)) (node (lf 66526426882133) (lf 8781587019075087368230) (lf 66526426882133) (lf 66526426882133)) (lf 16712122552)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (node (lf 5570617411) (lf 828753600296828940) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918370892693662) (lf 909831584239665214) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260715)) (node (node (lf 119857371898002) (lf 8265105215404137693238) (lf 119857371898002) (lf 119857371898002)) (node (lf 120410416455883) (lf 7305631311597431685142) (lf 120410416455883) (lf 120410416455883)) (lf 1071983720075411622) (lf 3506533)) (node (node (lf 100067236438178) (lf 9150611997831264501844) (lf 100067236438178) (lf 100067236438178)) (node (lf 16174948559) (lf 936849888300892192) (lf 16174948559) (lf 16174948559)) (lf 8855513644349823500462) (lf 7822239225953552613400))) (node (node (node (lf 13691363460) (lf 136353133035596) (lf 13691363460) (lf 13691363460)) (node (lf 105015777091751) (lf 738665111585325064) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 101166881767472) (lf 52232909840411) (lf 52232909840411)) (lf 1148553160883421374)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940565910645915652) (lf 76972793987084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101313184) (lf 1071965570348023878) (lf 15101313184) (lf 15101313184)) (lf 3227973)) (node (node (lf 10805829783) (lf 8634112154473037873206) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 8191147084731138834454) (lf 42336231399437) (lf 42336231399437)) (lf 59930565173291) (lf 3359091)) (node (node (lf 1333122667527831560) (lf 8634103164865969160278) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6107619411) (lf 87967910264864) (lf 6107619411) (lf 6107619411)) (lf 132507124760752) (lf 8265096191712208519192))) (node (node (node (lf 2214731789) (lf 131955757547606) (lf 2214731789) (lf 2214731789)) (node (lf 12416639129) (lf 936849886690279432) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 936845485422542896) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 963870386419859607) (lf 136354072559706) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1630279) (lf 7010510426915794632724) (lf 1630279) (lf 1630279)) (lf 15772442787) (lf 3244369)) (node (node (lf 88521290481808) (lf 8634040108973627719756) (lf 88521290481808) (lf 88521290481808)) (node (lf 114362968211596) (lf 891795195497594902) (lf 114362968211596) (lf 114362968211596)) (lf 7584194637) (lf 3441021)) (node (node (lf 7449468971) (lf 8855473103149164445786) (lf 7449468971) (lf 7449468971)) (node (lf 51132995510293) (lf 101166076330020) (lf 51132995510293) (lf 51132995510293)) (lf 135255098540210) (lf 9371927857734559154200))))))
set_option maxRecDepth 524288 in
private def p31625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c7054753870a0c12286c6030a19101e3028406880b181420244038c0a100a31bc6010c6d18ee300863a88031814200450f8c06143a284c6030a11142e301850a8e871db43a1470d8eda1c32363c76d0d8d1cee3b6873a8e9f1df43bd47478eca1d1a389c7650e251a3e3b2868e8e6b1dd470046f18eea1d3a36cc7750de11b5e36c86d68e671cd439947218e6a1c82387c7350e1d1c2639a87088e9b1d743a647458eba1d1237cc75d0df11cf63ae873c8ea31e243af47498f121d223a0c7890e811b3e36787548e5b1b3c39647178d9e1c5a381c6cf0e051b8e36786e28e571cac3a947298ea21ca238ac7510e291abe3a886ae8dbb1ddc36e46478f0a191a3c0c7830c8d1dee3bd86468ef31de4323477f8f02191a3b1c77f0c8d17c63b185f08ebf1d7c2f84d99815a3662729c091005a012a6e0c1611b813946310863e9c9f187c31e4e4d842e371a725c11702f139260af81190d6d391e27e80169c8b057c0bf4e438c4218f2712c15f023e389269ec4db1a79390601b8e3f8126016271ec16309811afe2ce865c8d4b1afc35248e9890e23a237bc6cf0ded38ee0188d508d2f00bc34b4e39878a0dda34fc7750d3d38de054810501c138d600982fc9c6705a47144e3182be01e2717c19303591a1618a843680d71a140354e2d806234d2715c0a3073201e2714c0a31c4f0e6c03c4e2581f2002c6e546978236012a341c06b0d061d9434b8e0701c1388e2e783b09c431b943364e1f857a382270ec6e70de71ddc3794da1840a01e224ac64b09291ba60358da101c51a0603586810d061dd43b2866d0dd2386e02280030605386613782aa9c2f081c03c4e1582a602b4709c2511b79384600c80529c1f1bec1d846898d1201aa706c24904ed382e08580e29c13158419d4e07849e06fa702c4cd1a55380e33886fe9c031a0403547618efa1d842f84dff84fe09da6fec01f008937ee26683b29bf3368c3514df78416171236fc7650dbd1bbe36786ee9a5701ac1d98d2b0d0137d610585da9be7006c0428df1808a37be34680c69b3b064c6ce4ded80fa013c0228deb8ce219ea6f4c483141107766eb81dd0d761dba6ebc6011bad379e14982ae8d9b1df43664de59b461ab235fc7510d7d378e38186cf0cfd36d604a8db48dab1dac36a4de1840e06fa6efc6371bbb191c3b4877d0ef51aee3ae86ba9bb701b46d34dd9840e36126ebc6090c6d1c6e3be871a9bab087c157476b8eda1daa343c68700d51c1638787350f1d1b2e3be87048cd70abc33586ca9ba7184c24386509ba3152468b4dcf845e0a641464dcd8126362a3c3c7890f0e35e2346c68d0eee19ba6e5c099023e012a6e4c8ff091223d26e3c39d00f137160488db29b8705ac13080f89b8304a46dfc09902fd1af63ba86bc8d6b1d9435a46718eca19c26dec06b1b4203a26ddc7890d9519e63bb86789b7334743284db78c0235e468ec6471a3a1e1a6dac03700b136ce01680588cc71bbc03586630d1136c6341806a9b5f01ac18286831b5b1d943744dab874213026d4c2bd083a0c2a6d3c02f009536961cb80789b3f367c0354da38eca1a5a6d0c6970eca1a0a6cfc6851a920382349c7750d2536360358d8d0cd93676109825f037d366e3a886a49b33054407046b38eea1aca350c7770d4107be0ca81ee8dcb1dd437246a98d5205e26cbc06d04451ade05880f88d331a643a886b69b2b1a4c3ba866c9b271aac35cc7770d19198633086b88e971df43a54d91841e07aa6c7c0b9028936363ba86809b1700d402c4d8980da01bc1554d87842636160c981be9b07084c6c0c19303811d6e2ea86678cce1d6a688c3a509810a963048d1085470a9403982a29aff168c32c46c985da102a334c6690d9135f60ce819f0bfd35ee07882789af318243284d679ace1b2a332c76b0cca1b541574d6d80ee12fa26bc64709ae35b43bd4d778c460a0431f4d75832e005a335c66b0da135ce10f89129ae318543284d6f8da21b0e3c486c29adb1df439746398c0218e26b5c0df04ad1c1e3b687068e331e2438c4d698e32359e3c487669acb027c1114d638cca1b1c12b470b8f121c2a6b0c011002614026afc20f03cd357610681e89ab70be41bb4d59868e0dda398c4d30ed61db43984d578c2a0a5c12a4d55832a079a6a9c42d084a030a6a8c09b009510e616484389a9f0e7c16483569a9b0e940b6842d0971352e3758d498ea21a626a3c6470e761db43bf4197832e06642ff4d4587420d5a6a1c3a900f1350605b83f29a7f17cc2fc84349a7b0e6c69dc163097134e630f86409a6f02640af811f030134d604c812900951c8e3ba87228313046405880da8307062403681829a67187431f4d3180e60612697c3af1a5b1b94695c7750df534a610585c288730e7c1a74433887217d42194d25863610ca25dc2c31a4912de25d8075096d349e1cd84bc9a4b0dbc691c397069d1b4e32382af0ef61df43694d21835606a400b4d1f88c2191c38c8d1d8f121de268dc21103d534660cd81e69a2f180431b850b1a2b1da439cc77d0e71344e1de83d100f1344631b8d0f8c9e34363b38d0b8f121e1a141c2830c7d04fe060813e9a1317e42fa85410a76341e10a81be9a0b34144da843f13ad341622184491349340e300860f0c7134061f283e7002d33fe1178291051533f623a848307be118231ac6010c69) (ReplayFast.packedGroup 6 0x407e6058c1f0ac230a26bfc6251afd40767d884d4a0370f0c27250198e12100280bc33519f940562c1864ea027166c2ee46858c561a12808c72b0d0d403e30082990549402e300900aa01b13ac285500b9bba3d6a79cc47b0c0211243c087630e123ce2804c33508c135ae30d8d6aa00f0f6c2208402a00b1dfc33385d28eb71d6c3bf50038efe400639e85089a3b34743274fff8c1e3ffa6b1cd630f193ffe12b86391ffb19a43b94ffb8942137a7fcc0191d793cfe79f87629edf3dbc2004f178c023c5a7fbc20d033607027facdfd1b2a03827f9c2071b013fc60d081a30bfd1cbe38d872f09a93fbe0f9868686170e3c15e852706153fb629383089fd702b43744fe99f060d5a7f3c38d0e693f960ed8c269fc710a416583189fc3043c0734fdf8992124a7eec6110c9d3f6e04f8fd982c201e27ebc09f1fab058c03c4fd3840a35527d0c1611f413f460098f991a02036a7e7c0991cd13f3656a802116213f2e2be8f8c8f0f1e1c3b34fc98aa6143c7e3cd150c6d0c3618680169f8b13ac2864fc38baa3f06333876e9f7f13a427689589dfb3bf41814fbd9556043c54845e988ae1c5c33a42598142024c554425384a617a412c4fbb80323ee61ae80509f6f117c19b46c18d9e1b027dac537038d3ece10982a09f631ccc3c04faf81120e0c3744e75805239d27d6c20f00f13eae25d8aa69f53084c0df4fa787fa114a346c3fd0d1a01127d2c0bf028a12ac1514fa3815202b45494fa184120a82346c68d01913e7e0b082a09f3b01bc1504f9b807e005a7ccc4f91f2f18b42ff418f83e6063c0f14f958726147c1824f9382ce083c1504f91840e089a115c09500b50896115806f04493e3e2c4854f0ba93e36274850a9f170f6c21e84028e8314ac3a087369f13121c6e984d51f0f1ccc3c74f8582222a127c1c3e908dd3e0617684129eff0bcc20585f90a253df61f186c89ef70f8c2054f79842235527bbc09700b53dd631e8f738be614527b8c2450a293dbe38487809edb0a1431f4f6b890a11d426a4f6987c610322f5c6cb0e7214242f584009ecf0f8c2084f578c1213c41a3846d1eae15ba7b2c3e305f210427b1c62f08753d8631782769ebf0bcc1f0840e9ebb0bcc2094f5b8ab218da7acc3cf09c93d5e2c184810c993d561f0840c9ea70be42094f51846209327a7c2f90a313d36059813c9e970f242724f498c5e03c413b4f4789e215ba7a2c34708d93d0e3848f418ee218e279fc70708053cf630486389e771b7437e4f398ed6100c2f386389e6f13d427980169e6b0f8c2364f3382ce04f2798c5ab00f13cbe36a82b09e5b0f2426e4f2b879e1372794c3ab1e4f05c42704f25842e16fa791c43f1e43377431c4f1f85aa0dda78ec1671dd93c6e18d840a9e3313c428a4f179bba18d237cc6f90e3d1c7638e8f158ed618e2789c3a30b7d3c46313865e9e1f024c03c45f18a561d142f84f0d8072016a1a9c35306ae0b0c1bf4e638142398a785c6790dcd3c260ad815916b131ae635815716bd3c1e0ae813e9e0b058c0508e268ecb10743b28d4b01d13c0e010807f009e1d7434986769e0313dc2b74eff803e0c1477ece2100893bee016805a895312a41f4846c9df30594233c0b9027904fe233813e9d1b013c74681789def02fc09e4ef582ae09440704ef387d2125c2364ef181663bbe0ae813c9ddb04f40a080c108d93bae0a580a90836038c22a87170d393ba60af81869db701cc76d4e4789fe391a773c20b1db13b9600980b5016e0c64299c52d0a6617fa771c5010bfd3b860818edf813e05fa76ec07302fd3b6e0518ed98bb208a276bc6290cad3b5604f817f00e6088a12ec25d04ce3b4e16682cb0bfd3b461f0840a9d9f16a432b4d9780e6365a766c09b04453b2e1d283189d930e1c39a4ec782d601e2762c01900893b0e26d81869d83189c250865a9d7f00641b18ebd808a37ae6f580509d771c0c1d94eb982da03e275bcd6f055d3ad62d986569d67026c7394eb18016012a757c4f10a2539c60b582091ce13ab62ce85729ce700bc7394eab824638ea754c20b04453a9e1048d649d4b07fc6d84ea3803a0112750c16f05413a7e104816f1c513a760b78d429d370f843644e9989a20eba74bc2b906053a562cf80789d2708241114e9181620402726c16b1c993a3e0bc80511d1b19e43554e8b88fe191a004c009060939de1d48e769d1309ac2ff4d43842e350a743c4f10ae93a16347867a9cef195473b4e838c4e0c542d685429d030d8c0284e7f89a205e273ec197035939ee265841902f237940714e79883a03a2354c7350d51383e39a8e0e9cef085c2e14e7587fa0322739c127009537e60718df9027139c613082a09ccf399c1504e6f8caa0a8a736c2c1063139ae20a851d063139a6018804a9ccf085c32b4e6585720c12731c4db030939861cc83189cbf189c32b4e5d879e178a6f9c0991be5396e1d380789cb30f142f14e578df60eba6f6c0191bd9395633880449c6f0084711c04f0cf61a3c0634e15812e0dd402d4e0b8c8e380636b82b0858f0b1c16285fe9bf7055439a4df382c205fa6d4c6270942195a3c4c0990f0b04946d347838216366213dc09700b109ce13985f704f51df6049817e8ef7023c711477781120eba3bac3871bf512561ca84948edb080470a4765871a36a23afc0ab1be51d760a58e368eab)) (q (ReplayFast.packedGroup 6 0x1c24203513d826e3e0a89dc3970746178289cc39706a144de2c0903ca26b18ac29d513385920e7c1a85131864600cc195512f89d615e4896cd470a152b7656e8acd0ba22b82895c36f072e102c1f283e306ad44a631385fea21701bc038910aa24f01c41ab45458c56151280ec48320393e1e30984891b71134e7c384d29ad30d5c1cb837e88c735a423149cd890e273278ac6091e2943e614890f8a24b0a5c87c50eb8c1a43aa891c167054d44462be9110878f0f1c03c512187d6005a88fc0f10865447630a82970c9d446e384873ea2330e8c108910aa22f0b441618512a21707a400a83568e3b1824224871d221544362a6910d21ef43dc3c651158bf217cc218511385de40aa6c7c1651b1d136639984d8a223154c887c74f0ed218ea30fc4ef0c3d10163848404a21b18442c4864c8c3f187c29d510b87ba409a884cd410bfd441e1f685fea20b0fb407a8f62a207121483f5101811e383a86ad0d502651e1e3c38638a1ff0f0c26e50fd85de146287dc3c705e20dfa87ccf2f1a0543de3b58dd69fbb16247ee50f582ba01e2879c74f0ed2375a68bc6091a2d43c630e865a8fb7110c3ed50ef8aee15e44de50ed84221702875c4431e413a3603f8e8c9dd7044c7754e7b829e39ea86ec089217d3fa61d18fe88e83151c3a0503d8a9240f270dc0891c351bd615d86f49c9702147254fdf870e3f7a7d2c16f1f491d960ac87649dcb0e9c772477b87121dea866c09f030942362bc90cca0cb02ac84640538046014a7f6c20720c93f6e1c98fec9d03020c7404f0984123f6a635cf0918d53afe0418ebe8eeb02343ba4e09871e382270fc38b1c3d12560ad84948ebf04443af42a58c020a920cec19d21b942be1c190aea15705a4855454382d2150a848c0212121412e0af904a9f8b15e47e24f1b8c4e3c6a70cc16b1c313e4604d8f909f97151c7e54fb5842a3ed2874c2971ae13e2e23d8f8a9cc7058c7314e1180fa3842873c20f1aa904fe0b4813e9a33083468c50e580ee0d42871c3a921c3084403c50df840e071286ec25b0385436e0c981c2a1b317ec2a050d78bfa09e2183c2b9060d435607f8e910269434e04b805ca1a30ea40b786550979411e0c89046a19f12ac7c150cb88ee432a866c2d71f89432e23f8852a193185c30686131451431e051809f09c5431631684ef0a75430e04d8228a183271416b899a9a2310946884d438122350a85fc4d107653bee0488efaa17b00bc058811b01b542ee414883305ae20aa85cc195035942de1f1846ea16b05a47a650b38bfe0b1c858c4fb002d42be15d835b066d3fa62b58fe89abb066c6ae50ad8056141416e4ed7854e3b5c15050ab874211a425e50a989fa0d142b745bd8a7e14ec138862b020116ee2dd80770b791d062748fcb0b121d02853c207038142960fb90a3811e174469550a18072016279dc363004a020c1c282b91e763a5c3738dad0dba1bfc16d844b075d3cee1b180250106110422282db1e760eba4dbc441088a111c4db509f8b02142281ec60b09d240f431b40cb81c61a5435c80caa13b11dc1ee84009a1b19346868638a137199431d4fb19f62136284cc59b0a7d425e1f985fea12b17d42fe827ca12705647a0c41d01c51c3e306841f0e1e3d02848c07f00a1423e317827ca11b0084064508b8bea1032742c02100fe3a12844c5f90821421e315843a9e4f120479350858ede18ea841c48f0e5a1a72840c60d0c7141fe3c38dd6a0fb187431e507b89d615e4285507989de145283bc5f90be610da526ca4d14dd41d627785188a8711a40a2453f8a8617cc29f50738c121932838c3470add41be1498d78a0db0af419b4feb82a23faa742c0511d0a0322835c65504f93c2e78580509dff0f6c2004cfb85723bfa671c1c9039629d2622ca81021a2912621c10514892bc6578810b02222b8a578caf1020e2cea61bcce3188630dc28f8c4499c733ec670852119c533ee291852719f52e9e1578a798dae1e42526c1c914f1292e5d38a4b03a229325d3c1d303b62e9a51dcb091476074c57d5069839e072c5f8506789de1502832c04b20c700340df4e1b8ce61bac70d456d8ad615b429d4d6f9ade0ac2830c5f90bfa069282fc8790886224282ec00f002a416e680840e8deb0e0c1ad833705b61b7c37a50598b5e13dc29d4e198426386282bc2c3069d41560558138a0a718a432c50519afa06fa827c151015a03a2826c2d10bfd412e08c80faa08f07ec0db5041817a10a40804e8982ae03a247ecf2f0c7522b668984dc8e9b182c45390411b521d342d688ac8e9b183c45f90411b52182c3a685b712351d3630390411d8212846d48217208e157414f85bf1d1218048258583209a23f43a688d2a09b41341e58078a09b1384787837a9d130d5c6a784f907d63a2421d504ba082181c78d9043208f410430383e90942411c7c150498746159c1688350a08f1284822cef908693c6e25084dd07c23c6c2185043911611dc437474d8bca0cd42bd877f0e9a158a820c60d11e51c7e3a6871ea07f0cbc2b1503d8ed21ce4284503b8b4640e63128656a06f182c31a503587c240ce31785fe9cc30ca4730832ca06313ac284502f8c1218d27bcc4f11d0e3de42b7502d868e0df2815c4ef0a2540a63178430a04f11d42428460a04b0b9c17b80169c6b002c71a5023852e0ac2810c03900bd) (ReplayFast.packedGroup 6 0x15c2934c4f120f2166c7e98570a4cf08140f35265850e324a931c16501f5498601f8512a4bf49147494ea98b8a3aa292ec07104453a060128e80a4b706540f64af582ca02e407c4ae9859e0fca523c2c3002d29065238af51482042c5744a538152038a523ca53148e04445a24a53820a041c5295259859e0d3a901c27904ea05ac07d51dda406490c8ee52578766031c35c86fc931301b44c452558b0615c222ec6cd0ec211741464f6181e235ec7b0925384260702928c41d1fd525a61488968a21f1804887524f85260ac2926c4f11e8e15d40ca9240a40708c4819517981da04b24d7d20322f226ba925c62d247a17fa834d23f0bfd29c65388a5b20d22fa2924c279248f02f42ff524580de01b415352438c5e441a920c5750b42079a91fc233046a005a790c601237e3c8291ec2372479385601c8e14a46f05b409945c580de01c42e24a71a46e29c291ec239002d304e2e285de94ef31b454481cf186129b653b8c1303b629b253bc1d103a629da91dc2150381343e3048d0ea47331546658289174134363048d0c977b32442688bbc93a3121c4e8497988f611f44bc523783aa072453352359506317c0e78c26a11f18bc1f682390bfd12f686884bd096e05b48474d7b8c5e35ea919c5fd04e947b66498c5d055a2f023fdd1ed0ff612243f647ff8ffe120c3fc4a71981a41a4538523181ee3d8a917c0b5016e17fa916c163097d48ae0b082a6a453488460681d314e1489e0da8d56a44b02ec21b522388f23e1a4f4c60b13d148860e881db14cd43de87b9072a43f0fbc1a8521d8416089a1fcc6090c063f1c1fc90f2a4370e941955219888e1f9a19ec37b06a60cf46a2518ba316104a90bc587201d236646c843f089a1ec246cc8d9088e1eba90ac62b0a79484e47288f508821eea908c4371d7210c2907c32b2262012a852c15721494836304860d13e1259e304860f12cd482e2fa840aa4131e24192456389d6158a4e7c3dd07b6273a903c297055d444630191108c9b0b5481e44218c261084326520594f2193a4c4c071098125de4c4847708f225da4c4c9af08fe2622901c3dd07be269a1dcc3cb077201e2900c801088e274a8ffc443089e1fba8fec443134143ae30090eaa3f718ac8cac5ff216313e48584e3985da38e268ad195002d1c1630980df21d2108638284208f0f18243c3450b9a2a142a78acdd31e2a1e328fcc4430892236237cc5790df147de01f8e7ca3eb040c14351f3862a0c8a842c579124540362d1903b0bba3a7c2ed4d158e7a421237cc6351a2a40321b6c6f906d9459e14b858722cd47c60358729091d47be18a853e99fb1cec7e5472f88ea11143978cfc922324442bb8579122547b624284870fd515962758564a3d7351c81851e9836a14aa19fc4af067e11c2188c4b3062210ca8f3c3a1097147961d1904d06ad0f1e1db83c68e3f1c7c2b15149802a0fca8a3d1472291478e7698318a25f180c89751e1842a41428efc071097d343e6878638a3bb0fac69051db8c4a19627e0c3eb2251175e7e085d6a3b3041426a51d787d617fa78fc32f1e3d475635c86e6a3a7409428951d18b0e44728e7c1930a8147361d08350a39713bc79151c98b520efc2ed51c7862a0caa791c3152269260e3068f2292d7260c4b549ab8c1e3d0c84e47318e6218e24b6c8c50af623824b5c96d08fa11d44b5496d92da11e44d54f9789de3e5a38ec3350e3945be240916ea38b241c2bd88caa38723842bb88e2a383183c3058936a37f1824307860b12c946f63008f20a3771eec22288f4a3730f8489451b780e212e28dac7f3066a1f426b4cd6906f946ce306860f127d364e0648d9302f146c61618350a35f24942bd88d6a35b24942bb8928924324842bd857711a546ae4918577124d46a6491857b11a9469e5d3864ea34b15dc48451a39f86375a8d0d11d052e2e9a8cfc2150b8146766e28326a3330b4428950b38c4a42ca490d1991241466e1618354a33315fc4684911924215f4488519788ea22224e6c485139926368cb847908ea26328cbc9f708fa26228cac62d232713ec2ff5191891212144ec518f913211d4446518d8912274a8c5c2d51f8d462668a8634941f182c50751878c5617fa8c2c5791065449642f847d1131133e14b9125099e13141588a791ae1449614b8d03224a1d9c2638d0b1ae1460e448847d10ad460631690b2a2ff226c23e8860a2fb0f8c01f803b08214066432847510cd199633286369f8f15e47e390308e7f40c480c873ea2f70f748bcc3db13a145de23b847f130945d639586eca2e7160416b8f6ea2e311dc23d8884a2df163c308864c8bd70b5c2f5498388ee11fc23d8982a2db230c47b80df0f7945ae1e785de9fdb026c7f64407880e1cfa8b4c4870c991d1623d88448a531d142944dd189d2182c6e851558b0645526facdf50bc5459e5d3911c9bef37dc2f1516587d240a27b7c6051edd458e04a85dea2c30f24270515f8792176a8aec62b062a10c28adc3c50bb5456630e8656a28b45141a85157806e017a8aac2190bbd4136167904ca2a741e429f85df218a37628a8c43f0892274a8a3c579228d451603b80712289453e2ed85dd040e45360518222a2970f3c2ed51499222160446851478af623328a2c2232275450e8a1884f08fa219a8a1c47f08f621528a0c03700b544fe14b8e0a880f))) (q (q (ReplayFast.packedGroup 6 0x20c6d753a39b5a0c129d0c6ef26714d5631284f726a94e7e1e282ef06fe146c6da8e58a1130be48448f4ea32718948c9539d80260fbc98ec473263a11b28c4d18920614e6e438847b11314e6623d8868a32f465c44a4e5f8956397a902c293240a493a3adc6010a9a1d6a9cbc2d720614e5610b8570a72702a40724fc98afa3f229c8c6e50e214e3e8ba83089c43388496a538d870a34bc96a537586520cac9ba83751e193c2e04192d506ba3c2a9c5c15714a54e260448dfca70f05ec25184dea3d715e48f54f2f8c1e3cba259c4b31d9d0f561ea92cca70b26cc22787e2a70711242268802a70311242268806a6ff26f42a489c2a6fb0e9c195537ba53a176a9bcc44d0fdd4dde1e985e2a6eb025c048832aa6e70f44966c17d09c91ffe01492cc8ff71fec3ff880aa6e318b413e536f89ee15c28f4c61923d14db698090df0bb94dae27b93698b5a15c29b3c0b30a854d960b784b8a6c70a443695361853e03ea9afc2cf08ca0d5a9aed22f002d4d6e13a827902d6492481a80faa6b30f8c206935788e642d423653558b5a14ea9a9c03500bd4d4617c840aa5234a4400b529d87524a7225ac627096a196a95dc2990c1e15445f78ffd1bad305631285ad0a792fde1f4925897df06d495d4a4d97de29345304bef97de073c0e58bf697df2fbc0ea8c14971b05440aa8b8ca69f0f849a6c62f01e210da9a5c48520e5364e054814b1b2526ae22489aaa6933d5401e840aa68f0a649a2c22f051540261ef9008a687183c7ad534187524cd293ac4f724e94cfe05980b708dd4cf61e48376a677166c78052338bea48ca7d4c19304de3ea28b8c41b22e14ce60a6808d0d1133be2dd85bf0752196a61dc619036a4ad2335ccff052219aa5f8cbf11802317c0e48c2697e32fc40eb81cd18192fc65f881d117d129e653c90229873137405084de986b30d461c8cd50a4e33ba61ad339186a147c61d53398a46148466b5337a66e28562a885570ab2285299bd337143e153c50b53378a9615545135335842e1702622cc45022e042c5b65333838a07041328d7ca6630064027532f815a038a7f8cff103cd4cb61d0846920ad4cae1d09056a6532cb420e8b1ea64f3fc46af4b37829a2cda992c41b08a54c8e15e838b06094c8605e8100a63f0e5c8d8428d845e0a3298ec16902794c6e0b680fea6330c8427246e38dc619fa3d1c89302ea1e8a693c16d1a4d39fe0468e7e8337066c10681bea62f02c46ed80f8a62b3614018806f0095498e05c9262a62702640c349bb940626ec2248a16a6230e7c1648318974f3f7410f8ba6a61f05d43cd530d913605d43d5530ba5de11cc237851726130b0c8e65175a2ea1652983c3950b314c161a38472a607126c237411d823a02c407e5301842a071297fc0f102654bf61c183b09e2b110c78a4f718c7a190c2f98f70a5f713bc8ee9078a5f313e418b8540a4f709fc118927b1ec14bde2a9857d25eb180c78b85e522594bce06b840ea5e318248de52ef8bf211bc23982d123994bae1d0834e8f5f4bac3d984490f5d4bb6472890b08961eea975c44f089a236a909c8d924251c9624781390d421c9289dc4f70a79167e89d859f0add4ba61a6846ca5cf0fb421b51a38b0e087c8d152e5807e291a7b0c27f1ec14ace21f92b31e794b8e22f8b94a5c3149c2908c9c9ac718546b18d70a5bf35f40e15289803602ac042813925120112856c35b215906760ce831923c6005413281c2a5bb056420c8a52a5b70e4474b52d9870a106c74b4e27813a05bc71352d78132139296ac38b057a0c0a969c0ab029204e275ec35f1d79068e0f581e7034615ba968c4cb029e392a967c0b90a851a3600d868c9cf3056473c52cd85724b2e1fe82daa59313c42b852c78b3a1772962c59d0ae14b0e3098d631ba54b0623e874ea57f0cbc2b752bd8ad60d4295dc22f04a9107e1ed841ea5730bcc28952b79a8e427a52ac107020a295295ac22f05220952959c76925631b2c77f52afa1121462956c2f320554aae1088ff103d14aa629b923a8e8318443a04e1b870a386a8b8c1052551158e2bc85628acb15e42b25019a2e2406288cc56b223140c62bc90309a8705bc6a140538102014a825c0b120950a0e31182829fa300547e84e5582123952013c027057214141fe82dea553052c5294efd8216386c6a48755000e000477e52a7806235d2952c4790ec543c630e8657042e43c22dcc6250b7219622ebc5d71eb54a8e10f86d29edb18747b652a18142371a94fc1611ccd3e7e32b865b042e3e7a797cf2f0c6d3cc62d48f30a53b082c7eb4df79bee176a94dcb0f1502041c5b6529980e601d42e04bff98ba2ffc0e48c22a52f03d483b529581ea09e2949c38d08be41b2948d23d24854a3e0758278a51b17d42fb80c2a51717ec2f98276a5131a8433752878a6a17fa942c48109bd4a0e0b782a6a50318b42a0519188fa43aa4fbc15d028927468c889d113ed49fe60c81cb14f9475e27a8514a19318bc8eb49e9a19227a293ecc07151a072c620527b832635ea93cc2311f3149de2d0926b0bc1310e24b8f8295e32bc45278c4314794176175905ca4eb166c2b85255a4ba177a883c62b220d26e60f09254931f17142ef497992f226e423f898ea4e70a4c1465271a47a40ca937c39b097d49b610281eaa0670fa4819525d80ee4972935c2050416) (ReplayFast.packedGroup 6 0x3b6455781d7153a2aac20d8edb155202341c28309246a1bac0fe8d491542038c0b38fa29db32a9403981bf00da1a0c2cb8a9503362a6c0c9819f038a14740a38ab128ce0e4c0ff8aa1155e14ec89a86251556106c91a8309011a1bac5548d490642038c9d490751f463b644f2547380da51caa3ac10d155551ce55792a9153a075c54f8a97006209fc0254683955e28dc03981d903b62a5c54f8a9d1b0a098c12f8a910d06359454a54718d3a1bbca2c546f882e4b6c249946d8e521baaa35caab1f7a045c0af8a94a8b310741844fab84522a7276cc64b28d51a0e51b80851542051c0398683156251a40ec8a97153e064c6c28ff328b2099412d824f0a3a14bc55285ff1db22ab40b48a931f461e0c7fa869d1a922a8c37786731f3601141f880030ea60c14554838b1f5551a6a348a36a8d705a45564683946e1a0ca34c1db15391a0e51b80850d062a4c0b48aad072a51ac550814700e6076454b8a9f0326361476c8ff304ca096c55285310bfe03047cd8aa31b1a37f2a2cc0730a6e360276cc085028e01b4039841d07221a0477e820303ee2aa45588ed915391a0ea358a3728b22a941c994690d05516651b9469015a51ac51b868307122aa4a2c814700e628dc6c2824f1fea0c6c5514683815a051c0398682a8d728dc0ff81f915362a747e99458a8d3064ca2c54678326084c55782232849519655480a303aa2a72a31c57126bd5186a0d8a90a8bf0e9c18c545d82d60402a2cc1d9152d50760fb8203153a2ac4051839d1c2d50660ab943aa82b02349ed90bf0e061a72954c09b14ad3fb604f8e309f2309b42ff82c7017a34041f94f0587060aec19c4e25857a0c122cbca9f1c4a2a447c88aa5282e165c5508aaf013204a47168d35282a2a5c9d4800d03ae506454e8aa9040e3fb47738f05038209945588aab08662ab432f90c50836192c4f24f91a82e2abc54f8e2d1a6a2a5c006831f03ae4aa454e85db1f213896a0b940f1c49505e54c8aaf283a2a74a0b8e3b039a2a5a831c31f1551165e54f821304be418c69a420d8a3a1b3c554820d1536081c54e8215156207c47f7872b28b2165c2e68aaea8b70c24552545980ee01cc324864b155a12fc26d82ad15291b3e1068a9b040e2a7410a8ab103e201dc039808f0712173c34486cf0b2a165c2b086490c962a9c55684c108d20a24549545782ae09446d88dbd0d6a00140db545583e2081c1048a991542064412881b70d32413a880c5cf2201514e0a5814d152209bc5505451955e01c4036806f28a228dca209422a8a3076455754338176491a820c09b146e028c554806d07060e141c38389154e2a945568ab1085a4c44a199040a89f10b45564e05870e3812a26ca372897076c557544988e61302a23c09b153a2abc0e881d71532511654f8d9d152d510e39a86faa883026c03c543d827a2a4aa1dc1fd1b610486a1e943b02422a7aa1ec11f287950fe0e78a98a87b4fe4a1dca37026a098ca1cca99286f074c5575435839e2a72a19c1cb153e098c54c4f9b858e3e6aa18ca9f04c62a42a17c1570cc54bf604786ff25fa1744557542d82da03eaa15c417155550a604c81d5146d509e1c48ab0a84b2a5ca11c1d71539508604d8a9d283f075c5574e278722389c556541d953e38b40e48a96a837106c555541983b228dc17f83ab282a0c8aa0bc129153d50560198d35153d504e04785d1076550462b58d5ca81f098c54f540d83a6076454c8d85152d1b060ff81e30d821652a05c3a126bd50260778276a80f097c54f531f86de4c7a713c3851c4e2aa2a02c4691a9d3cce05c8f32a807074455750418202410405d8532a8034b3c54953ff9fee2a6a9fec1d5152d4fee55781cd152e3aac54f53f982462a7a798c0791e623b3c1cd85e0a7ef1e643cf84490f514fd62c088d6a7e7113422789b0a7e30a444b2495d852225729f7c2930522230a9f6c425085635f29f4c29127d14fae5a184c9168d4fa614987cc949f2f04527810f167525a61498968a7cf24ac486844911cd4bb63d792eca7cb18bc21a53e3a7c62c841af8aa8a7c70d8c1ad8aa6a7c3042c07353df81060d741c18de39bc6013a9eec2b91f2943061d392a90a6e005418c4a17a182285a9edc14b0836039a85fc385217d4f660548d9ea7af129476753d5807e0bf27fcc07d1ff14f4e1ad92fd0ac24f4637e86f306714bf61ad92fca79f02241d98e030089378e6f183b0a277166c89d52358dd2198c5f3c0070605296e52d8c01184e072c5414a5b97ce074c0e68a5a97cf2fa40ec8a6695f705ec2714a6582f6137a52cd2292469295e10382229477058c0c34a39947628e452181cf160128e657d81d1147129365268a6517ce295c5268a6517ce296249ec29112794f36148894a94cb29340eb81d9039a299252bc1d114ad4f2e93593c98b4217729e3c2451e311b4e14986d2a76713bc2d18625276614ea8c3c3e1230d4f1618d8512a7870bbc28d53c1834e4efe13f8f509acf0f6c21f84029a07340c6b38cfea77b0c6419153bb85e63b429dcc0d71eb94ede06b8f54a76b16fc32b471f866a15ec38f8460a76740ac18d85daa76307f46cf4afb83a6076c57d53af8b46452a9d6c5f70bf614ea5f3c1d303b607645f353ab857a36ba60bcc170a4631da86cc5f721b14ea654b850515454e9e1428642a74b020c1ae83b09b5f)) (q (ReplayFast.packedGroup 6 0x2a945568aa708be50ac18541e98aba07a454d430b861651b424a418d956202e4549815305562a640e385991aa601ac6d887291b5a063420a8eab1fb62a92755c41501722a4c0a98005085a2ab4555864b092a3f7c22d845f15522a9c1e38438831b02e454981c702a60aac54c8d530d0e1cac0c68aad1d5614845574eab8c96071c983855d28d106366a980131d962a9454f82ab1532149c05c8a93038e054c6d886711b5a063498d810302463aac51b418d85562a6429380b91526071c0a986870cc2093c82381b715360634a018a971fa62a726a9c0bb01720e541c9838f155a2a945538d532621166655880b9000a51c4315862528d216641c0839507122ab45548d13097d16662ae851d15622a4c0a981c70d0e1cac1498598a8d302e4549801128d151c605c8a93017a02ec00885ff09ee51a60f492ab85122a6a155d40f055514e629885390bfd071e0f880112906071c0df4e199552028c04e9468838f4aac5588e19154a071ca418069014e00141278239290e147429785ad0b5e4a1c92180bd07e22a442608aad28e239e2a43d48303e2521600881c0a557520c0f88011037e080c9558aa0a7ff004c0088fb50a6e159c11c93fe9c33520c70c8edb0472071ca418013040607f45588a9b0a6e15a49ffd24328bd4aaea0394829c33520c0f882ab802206fa0e3d48303e200440df9483038e2ac41018eda84e3386407441c7a90607c40538011290a0e9c1d483a3154a2ab455382ab038e093c1388a91083a39e470ccd4b25a909c6008948303e20aac0e380bd04e209bc55092ab27fd0aaea4285b70a3a0e8c55383a9155a0e9c552948303e2029c008800503d22a6c0fe8aa105563864127876515215216a4181f10022001403c81e9153607f45509451a8a25112943c52f250d520e54c8201154207ec54d80111abd4f8e32b85f30add34a651b84c9289a2a745578fe91a523a8c54b81d31fe62a62694c39f070e3fa433686750e461c0c1d983af0b8e172c1ac8ab1087234a422d864909194f461c483ab154e4f8ca33856105764f42a40c14f1c0951fe31681bb0a7951e61c48393155238ac552544ba8962a729ffc1fd15351d4e0ab8fe9021651e4a3d866d0ce21b9434993e101c21054003946b1562430455283850ea650ec28e93fea8f73fa4022547982ae3fa40018001003a038454b869d1b463fcc377851d0ea62a9429b8ab128d70e241018db09cef1bbc5518fe908562a941c290bf05723a5c2e385cf060a105c558851d155a39dc1568aa0885713442158aad070e507ea098aae88570b242688fe907562abc19685d128260ed41c483591562412421c941f08ca2a5c018842b28be48fc299442b88564a9c11a85fea8cf3fa41d58aa727c60e0c1d75417874e0014856c20b2881371e1058dc69f47500c54e4f41810a39ee08b80449a570e24695475b800a07c40fc875a9a57052c7f484d10b9634aa3add44115391a0e3309046860f37f4551400595561a0c54c8307155200141c38aad02de2a840b68a9102c62a540b48fa30eb62a941c18aa705920e245588fe909a2043477a869d282e1c0c2e383b506b244cc21c859b095a517a002c30715523fa48568a95000a2a840b5816702de2a447d18aad28ea39ec5554005860e2aa47f48f41215a2a543418a99028e08040028a9102da2ab470285c7282f01b403982ad1f5500163418a99060e2aa47f48147040236c435a8251036e0014a3a8d9ea753106455550ad860e2aa47f486831532051ca0b815f02ba058451b8a911f462a84100825128d6367a7f4c089011a4ea27a0c51d0eb62a941838aa90d062a64a3c8a370b2e2a5418e8aaf15462aac29084d115621d6c55283071552051c7a09311082a3fa403587350e521bec1d783590872116c256848f15593fa63ad8aa505921a0c54c820103f62a8454d816702de3fa27a0c30715521a0c54c814700e62a9c9f182bb075e1bfc37e86fb0dbe1bcc39a90ad067207ec54b855d03de2a6a755c04500060c123adc30715520e143ad8a91028e1a0c54c815f152a02340b58aa1040201ac3948db11b5a05b4556807500e638142e38aab082e3f7c1848fdb0c9214742e18ab08eb72aac1838aa9070a1a0c54c841b0eb62a54a0b815d02c228dc5498aa101121db23adc41b060e2aa41c286831532051c04684d1021a3d0434e8da30dde1c0c38b83091fb60ebc85f845308ae15fc23f8db103ea1d6a183c683153251e451b8597152a2abca3f8a9d039a2a7c54b8eab15560c7c1838a91154a1bac6a48f41821a1a0c54c93db1e82519a183caaf28f228dc3418a99063e0c845558aa51546148c1838417083651ec556547f955e1a0ca3ec1d1153151ee0b68a90a8f32abc341947783a62a62a39c4f70ad614f2a33c25115415166045808727532a542cb8a369e83051c0b5816702de2a447d18f4115593b6ea038aa09d770e44a2c468380da01cc75d8a9127521a0c76d81bf001a4fe69fc804aa7533aec548806d00e6040ca358a3700960034a0781be9d773aec76dd473146e51ac3414ed98d3a1bbc1844ebb80da01cc0df800d1d76040c025946b146d3aee0cd8a9b00e606fc0e2806d0d06165c54a8ed90a6e0c7ca338aaf15622aac5548aa103fe0e242e5808d09a23aec99c4ed980e606fc3418597152a066c54d8193152e071428e8147154a) (q (ReplayFast.packedGroup 6 0x81c54e9459038e084c55081571b6236b4043945a885706345488087154a506c1858207153a51640c68a9104262a840ab81c7014e0044738430b8556021c552818d1522029c00894850a3a0c243758d49037e093c7448eda8557021c552818d28c10aa6002807b1fd201e41cd8aa8841b00441548a99041a084c70382a915320834109818d152205640438aa5083a071c0538dbd00220c2a106c2a915320044550820d0556516454e820706171b3c28e81c085572a840438aa5014e0634548820d02b210740e38dbc841b0aa454c8eab153a5164127818d15220564043848100122a4c0608011038606fc843820c8553063454882ab04a20aa455042aba8062a740438aa506162ac42938495031a2a440ac841d038e029c3678dbc85530aac54a9403153a021c552830b1562149c24a8481031a2a440e380a7000a093c54f82a922b210ac03d8fe9010a01e45548a370d0f0efc861442b82b210748fa86e88557500c54e8087154a0c2c5588527092a0634548800508560aac3674495810e2a940c68a91014e08141048a9b1542094434c8e788857021c5529403153a06345488159083a071c05380051dc21ba2185d403153a06345488159010e2a9420e81c7014e0014105830b1b7a0aae1278d2a801312540048ab105562a640c68a9102a2021c55281c7014e0014105830b0d0e01e4a20809f014628dc54a8aa902160e149288d9f155a093c215468780122ac40c68a9102a2021c55281c707020e8c1d48689154e2ab437782bd083a0c0a24ac18d15220aac54c849504a22a8412786871b29125654e868705562a640438aa50eda2a846f08e270929378654e94591bc11db6343945905562a640c68a91010e2a94735941b0ed939ae0438aa5000a0e041c280791552027424a468780122ac410b821125562a82004c2ab15323e8c0048087154a0aac54c8527031a2a441028a9b28365152004c087154a0aac54c8527031a2a4400280090d0e1b3c695c25105422a82343c18d15220aac54c868704a22a840048d948d0f021c6958aa48013021c552839305562a64293818d152205440e3824f0d9e1a1c34486610dde00240db46cf810e2a940c68a91014e001403d8fe900f22aa41cd8397155a1d9455342ab80221b3c1559459214e2a72155c6cf1cd600441558de09cd7021c552800507020e4c1c8838515622ab455482151c5201e404e8eca8d9f00443678213280e06fa70cc65513111b3e3678aae9a570e4c6954de1810e2a94695c18d1522054405381c7283636f2367caa1026e021c552818d000a1b3c10a8d2b07020e1470c80789a57063404381370d9e0854185851d1522054455281c70d121bbc18282bd154e0a24a088a9a8d9f4a349d6853b0bf2030a043c18d152239ac3678a9904a22a840438a37049e001469582a09b2b00141504d2b841250d2367c087146e39ac12780111bc2512a043c0870a3a39ac127818d152200442cb8a95029634ac5508251153206fc18a86ce9a57021c0028313288e2abc03c8209042651f454e46cf8d9e418a215c2511cde2a82183c18d1522001477a4087831a2a4405380131cee0c6420a842b15520c7c51b8fbd010e019c03280e31b2a0c1a043ce7708562aa418f8a37031a2abc54880051a562ab40ac8f0700f6021c03c8faf953a081ca3b4d2b88562aa473b8e6b031a2a440028d2b153a3bd674f80a31542385c1288a989a5710ac554831f289910ae73b818d152210ac695814b02ae2a545508f091d97513454e4d2b802639dc18c818d085628dc7de8fe9082a2a440e380a71e0e3ebc5538ecb287110ae0098e7706322aac20a818d1522071c0538597063a3bd454a8aaf1546052c2688d2b01c62ac434e94170e062a7421594669e0f004c73b8319082a063454881c7014e1ba40c68f069cef063454881c7014e0e041d28399155a2aa40ac8fe91cee1ba4783cfdb152139de0c68a91074a4ea45564e6b831a2a440e380a71cd60e041d28399155a2aa40ac8fe9275236f2735ce77146e3c1c54c8e6b28950c1e18d83069d9706340088389070e2ac45568fb527fe08e4a02935f018539ae00880051cd6081c7654f0783d239de783869d0e06165c18f831d152a2aa45518aab09a2519c73b8a9d1cd6505ca1343079f7a0c1a783c18d15224c1c5508fdf00ce052c7358a95153a165c51b943f04263c1a7efc18d1522029c7ef5307831a2a4405381571fbf03847edcef51f7a28da77ac59728ea2a52735c18d1522071c05380131fb6082c1038209040a2ac454c8aa11536055c7358db11fd22aa45578521208e198418f869b146e3ef477a46998d32411a7edc18d1522071c053800500f2510403d809f146e2a54085814b1b3d3c1e0c68a91002205640a58151155a2a545498f07017e14e40e04ecba8f22ac429b81c09d57081c0088e069cd7368c35a80e91cd6411a738cdbd0557093c0e1418d831a0aac54e820715324fec0f442aba89a0634037800b27f106360c68aa105562a64a018a9f1ce22a720f4d437146d063605c8a93038e00440a9818d06163aac1c083a707520e8c3448aa5155a2a9c37b845f057a0a240f4833a9d570aac6a9ca99155e166600281d103a62a74a208a36892b073c51b430b800a01ec7f48079073a2aa20c6c0b915260aac54c80051562063403d8fe900f22aa41cc839b072e) (ReplayFast.packedGroup 6 0x376454b801d036e03e4548809f152a042c0518aa902ae01ec0cd8a9b287619c4a3d4087833a28dca1f808700132a840f48a99049e03e45488157036e01ec0ce8a371b62368c00481212895002607c8a91036e067451b8009000a096454a8783287906c60c98f9a824306dc0ce8a37013e0aa207cc1b7033a28dc07c809f152a048408b8aaa82430b2c54c81b102420c1c0db80f9013e2a5403d8a9f04c22a840a682010e6904860db80f901462aa40908385070e513c5524381899a124a165d40f036303e409081b7033a28dc0d88a99092a18ac1c041b1836e03e404f8a9502420b2c552842d155a053c0518aa9070e2aac26890c7060e01ec2158315129e06c439a442b836e03e404f8a9501462aa409082cb154a2aac2168aad060e105403d819d0a3a34a455381b304190b2e18386e5036e03e40518aa9024210541c282cb06110e0618386e5036e03e4090841500de067451b84951bb2147454b905108522a948208308860f2aac09081b7033a28dc07c81e915321254315866d013e2a5403d8009022e0c1c6fe8a97154637640c9826d1f3503e60ce8a37153a50fc00480050702503c07c4381824203c454e8087836e01bc0ce8087146d0b2e2918aae83d306740f441218012001407d8121020106de0db819d289906de54e81b7155d0aa61858a94836f0aa428e81b6856f082c72d42a9833a28dc004800503a607640db8a99152e2a7c70b8dd903260994131838104b60aa47cd8aa306262a9467d81030d063b7c54a423d9afa07020dbc19d146e074c0ec8a991fe62a5a0cec005033a2ac416582b7036e2a7410585bd0b4a01e20dbc2b7033a2ac45578005047a2aa41ce81b6847b0adc165851d047a2a940ce8ab1000a0e14215821500f20e8c34d8aa70dfe165e15e93a2856f0b2c28e823d154a06745588aaf001201bc04d809d153a2aa41c28597153214d40eb8a97153e00c46c2819304b6005c9438f9b056e0b3c5518305154e36b497e45978b322aba165caaf05962a642cb859980de01c42cc4597847a2a9455782cb1532148c0ce8ab10b2e2a54002866108562a740e3820b0eda2aa403c8aa7070a0ea415e8aad060a34b43ba4661955e0b2c54c85c70b7a074454e45bd833a487455842cd8066012a165c19d15622abc2cb8a95000a08549808ff71b02514c54d8a97284201e41ce8aa90596171c2e88faa8597165c54a819d15620e7455483a9155a3fa470281f324ba2a7211ecaaf033a2ac4a0b8a9d0b7a0b2c557819d1562505c54e823d00de3604a3e42cb955e06745589417153a14dca3e423d833a2ac4a0b8a9d074e2abc00281b780f20854a3e419d955e00240ce851d0a42147c54c8aa51fee2a6c18f8aa91fd20e242e581b7152e00c40c98017056e0b041648aa327a62a9a0dbd421155e067428e851f154a0c7c554852115323fdc54d8597152a001418e8aa3155613449e8839f1c2e508a0cec1b715520674552839306422a8c15c83050dda19841658a99047a02740029403153a4fec5488251154208243438078847b02745578005208e074454d8a9d1b42081411e42cb859a06745528393036e2aa41908aa305720c14377809d0b2e2a540028ff7153607fc35a94530d1251641658a9c8d6b2abc86f90db284916f60eb8a96859b06745528393036e2aa41908aa305720c146d685830b2e2a5400480050a7e0b340188193002e13e429d85bd0c5a2a446ec819b1b0e052c54e8a9b15425164a1d42cd8b06067429f8aaf036e2aa404e8005284a0b2e70b8207047b0efc11341b7955606745528aaf0b963fa41c98597152a42fc37f87031b5a0c1418482bd082e106c5538aad15221d4c1d0875b0d1106760ce8313033a2abc1cc8aa90b96165c54a83a5155a13340db84e3141506de2c1819d0732176a0cecaaf001206dc54e81d103ae2a6454b8a9f0062064c00b82cb059a08f429c85ff038618bc0ce41b78eb6165c54a800501363684a208e171536082454c819127f62a84548814d063e094455481b71fd21ad4a354a93870a052c086841b24691db61d190ac8ea72a540a7814928022ab2367c3851cc91a6e2cb8a95070a0ea455684cd283d1a6600283a52896081c24a80788d07042ca184495a1be027c54a80a315520c2e54f824f04c6097c548875315410c1e00e8f41152a075404f8a9c855713c428c42a9a8b22a747f48aa9000a010c1558e2b154a2a44a0d8fbd1522010c155806105521bac6a480e7049e5032155ca3728b23eba154c00500f63fa45549459153a371c5588e2b00f22a941cb8f95057a2a9a106c14f1fcd071e0518dc6831b0014765820b1c51021e6c293fc8013004c0438aa500122a4c05f80c1031a0e041c9839107160e145588aad154e2aa42348357069e159c2ff8653078642aa0c6c20d155a0c1c15482ab00122a4c0438aa5031a2a440e380a700160c2c54e8e331552125454a814b1dfa28dc04d804b02061ba224ac307041a2ab41858a9d24ba3f5a185c30b0857500c54c430785560c2c54c8087154a063454881c7060e10ac558852728ae2a841048fa2860f01dc155830b153208345568087154a063454880a700c23fa4a2c8aa9153a0c1c105820501d22ac454d869b0a4e1a0a215c2ab06162a640c68a91038e029c10b8aa102ae384a185c087154a0634548941b085614740c68a910616))))) (q (q (q (ReplayFast.packedGroup 6 0x3aba982d23d002e13fc81a52fd8c16154431b42b185260ac24bac9c90af625d297cc5590aa2225c8068892a5bb075c6f352db8aae229253cc4dd09ca120453c529f87460d3a7fdc6270942196c94f8ffa94f305c453c46d5843e22c2158c2b10daa375a955c5fb0bf203d4061529b813a012a8eed1dd0d594a2621c9259086d494624982131fcd493e22f838d23e147766d18ff4a19f30e40bf84de9ec705c49424e5f88fa225a517c293145d2f6e148828c97772bdc52a8b48976f2eec5db85cd17b52eee2e885cb177532666488c570b9e32624b9c9730aee25d22b3c5fb0472474a168c62f07d212ac72f90cf0cb6477414e829f08da0e8c77c82d12092159c09e8f63002214b4280939f0b7d492624b8f2ca08b0fa425590cf0c4e411240ec53904f1080610088110af22072100c57d0aee203a0fec20103fa302a7eacfd51129490e2fb8436a43b412423651e9a48a06128f3c31b20ed1e1e1498786a3bb0fa425590cf0c4e196c894917d82ce3bda4aec29312b945a62ce8e5ea2a702eca2e494b8c1e18244a5436d875a0db2500c9d11401033e06780d5002d40560a490148bd716042f54edd81423b72696c1491a5912562278494952702345495121821a4f6a87dc14b27c142fe04690bea1e7184c8b4434386864e72804c47920113b0e0b18ec2a01b40346bf4fe5839e3f92836c38b20d93c161ad8f048e5f0f443974ae3870a3a5a137c26f15c543860188e2e9dcf028c77350d78caa4d0260ac4f718293b1603e8ec4a18f046c98b50ad8c564be2854c10925b9427e20b92da93d318cc4f444b38c4e12ca843c3e126910fe62bc83f8930718144c150838472492225ec3a90979418e30086468e7f15e439f49e98c1227a202bc05721f541068418a52874f15bc2ba83a721c140b60498f0ca053024c02d45bd88d216f26bac03b1ae9405603f81789feb05449974fe9842215ac0f74fe78bea435a7efc3bf0b4a0c4c8a94fdb87863f6617783769fab05d43d24fc385223eba7dec6c704a93ede0e08ff323ad12be2578ece9f6b0cb4736832a9e9313bc833853b042a3d227d9c1bb03493ebe1178d6a9e7f181479f4faba6423a442064fa385ca102a7cecfc30c6d3d261d485c08bd711fc2f54f07862a18ac1f084309dfb18048794ef58dae481a776cf7b263e3cd2770c4e923d13b761ce81208e571cac2ca4a7994f243a276dc3e322fa39f2765c4e5064204b2516ca2d144e163c5154a2d8b0e16245124a29945228bc2c28a2c9d9318ac21b4eab9dda11c274ac5ad1e013a26314827526c209e273cc34726ae0fc406d803d006a40b23fcc9a9089a1fe273bc5750ade08442e14e71a6f6178a737c07100de4a1c2e14bbd977a324a735c43701624842733c27704f2084c11e4e6597522d3c0858a669cb7302c1448c189c67087c62f4e2b846247723b0c22f0ec1389e2558e1787d23d12709c74323d1381e01282db0dc71b8c0284e0589ce179480a85709bfb07a42fc9304898f0a4c9788f3d0f0e1dcc26386d7249d37868a685da9ba705b425f4dc7887a0aa26dec2931ba536560a581789af7044c73f4d53822639d2696c111251108de2fd8239046e474a695c625094a16dc32b430da7ca40a407a830c9a53003400880da9a2b01bc76e4cfb8722132c20b83032722114a622ce670cb50196373866f060601940224ae382d63eca346c0ab0d192ac61c68fb6955f05847ce8184955b145499b4aab816e4482554c23124f234524fbc0b313ed2a9e0498aa5806a016a551c3f107de3482550d30d03062f0254fc59d0c4e196247cc58111f1284e4e88a12953b00540f381ed042242a254dc3471d592a662248f16952f004400581ac952b12dc0b78d7e9523167432c4a4fa67649d421c856c948b168474a4a3d85ae427a51bc23104fe034c12649d9846209fc7a449b7846209fc7a49387054d269e01d80310261267e118827f1af522b612d81bb24863e6a3edc31520cd1e0e9228ec68eb7091c7aa475386fe0dec16183568e5f05f427146f79d820a7c25088ac8ddb249c48583ad11a91a0e4db8683089a113c4cf46b5a7064e1234dc3a11fa91a66241872e8d0726dc34189d88d0f0f0c1bf4683936e112c4d3467d96d62c340838a7e8cc302147fa45bd82d2479a2ccd29b0b322b8c08a8a448b33043c0848a3c892b11243ed44938bea17f413b442ba47615c21b6c4790af60cd41b6900887ab4f5c1ea807886fb3114527434187c24d42185c58325910c1e34780c885973c6498542a987b60b5c23f840084f70c8471d85e284c3155c504425982de12fa0f4c3470ae906de1bb827b06f906762fd85f304e906361c3815b0e69048610b8fd881f302cc0a24087870e020c1ae845f02721a9c6cd86f70cfa0cdc001805080d30234764401d8b76170c1d1857480130d047804005836e01c40378d5301f22a540048069033a28dc0028087154207dca0e8a9d15520c2c00e40f9836e027c54e800903ee2a840fa8a9928525112004c009036e01c40378d53036e067451b80f9152e51940908aa5033a28dc1c38389155a2ac429b8698824306741c2839307222aa4558818d155903e60c981b700de067451b81c1289606dc0378005014651e45548ab1070a14dc552400983d22a640048087a8a206da004c19d146e50e40438a9d00122a8400ec19d146e) (ReplayFast.packedGroup 6 0x2c2418e824b01d22b6c0c98031037e01bc5a48be500b2317c56a8ca31f9a173c9ef4b49a1b614740c981bf03e2361c1c28e2d24122d245c28b7d164b4e847124b09832600c45778b09033606fc03b8e2f16070b0c5814b098586064c01893871fee070403b81ad16070bbc964835095df0b0c0188193148e08546c2923d257a0bbc7174adb9702482464e4ad98712173c1d940e984960c74190819301d22b640cd8dd9037e4c546c390db042a040c56d8bd31c5a327256dc51d164a0e145778b8d08360c246d68b9d16062c2456d8b18973b4e2c5e58e2d192d2e365ef8e2d19552bbe1c2869d1b461bbc577841b06112c965928cf1198a33d420d938b15ef0e4c76c4ad984960c7419080310326093c56c8b2519e23364084841b272606b434e82e705de1bbc96a8ce7148e159c6ae92bd218a4b2487281c095b3093c18e819300622b648538ff70382494c91d806f00ee012c08181ad05ce0bbc964902506a2029c57b8ce518ea313c65d8389011e2c7e0ab93b095ef2bdc07280e10836055c6654af7870a1a746d186ef15de106c96a8c5318f62b6c6604aef990e31546658adb811e506256cc0e90a3a06f456c838515b61a743778c811d760c2420d8bdf19ee026434d4adba70e14bc12780e9049600c40c98adb15ee3f3c08181ad15de4e4c20d8f0317412bbe7818aee95ef2bdc5ef80a90212106c0724adb9b32413c081841b1f9e2f7a56cd3870a5e06f428e824f01d2092c18e803103262f4c66e8b1f013238b408481ad05ce0bbc5c68f03173a33840a88d990d3a1c0c3778cd5070615d40548cdd02122b6c20c8ad899c30e8c1a7856726b92b6e0548cdd021215d466a8adb15b333841d48d4302c63c3c675808315b1350e6a190d715b2171c9d24adb82122b6a781c2e7204a03049254b8d85de0b9c084862d01ba4a742b390252496335413b80c107063a745ce8b8d19c2106456dc45f09924102074c24b063a0c84018814b15b63c0c12780e91fee14749c3852f26521d7434e8da30dde1ab49ca8d7b19b94e5628e838519023aec18482c30ad6106c925940b19ed4ca65958b1f070a4484132c41b1db103a6190831d15b63c0c127817101ba092c0c9803104ca360428e938701d238ec08181ad025e0b9c1778d9d2186171c2d2926906a24ca45959415163d4ca6046814b01524e7a074c2651b020c8418e8adb1e064e1c297862d0a3a093c0a5824b0326438417782311f36029c95e8575272a178c86b80e90d3a368c37786ad190233746bd8b1e81d3052c3ae932901d14e56046814b272a04149cfc75d1a9633aa8cdc27f025d33ae6408c4f197633541c193b099030e149e8426586420c7456d8f03049e02340a5817101ba092c018806f03e2084c103804b273e4e540818265190202a46758cdd18aa332c1c593b09e07064c6ec81bf1b0e07c49cf8c81055a332a640ca93055a32ea56dc14b04960c741908193164a33c466c81050152106c56d8dd9037e32040f8821501161ba41c98cf495b70c8418e8cd919e2106c1258b2522e21a7437792d519ce05c406e8031049e09947298f0315b509960c98a47047206b4097851105de09946ae92bd0bfe4b241f8919aa7a30c24712841b19d54ea68128e2ea73f4e7c63a53a3823602c46ed80faa73f32045498c86a70f4e1c870539d883609c29cacb1916562c9458f8b0903ee2a4a9c3d0c5063a40aa5f2cbe51b3a32ba5f2ccd1195e38b45f2939504fe38ec9c353959bb24e1e1568c8aa413048c13193149dbb13940b184dc972310246a0471f88f213b42c2871e967b3d641e792089423196c26f8edd09b907ee03a834e83c7341450889ef087a272a0c8c19103f6078a59bcb3702a2052c0ab8b90966f2cdc0a4815316792cde59b8b30a70b34646c88274a43310fc90c4e5f9cbe21726efc6011bbd4d7600b81c1037e0fc47cb52bd874648ec82b83f1250d4a761d192bc9abb066c7fb862d0ada35728c6c3f10185440620c8ff49f430e0c046820d1cad37ce8c68a089be300bc9ae4dc180660bf2679c1371b8237cc08f8cf3042637c47d085f90bf617cc981827905453e8609b8cf31c6f083c9ca4e2390e211fc42f4df1813236fe0b0818499e702640b081850132058403c8499869612625fec3e307e2036a5dfc38922012b4667985cd18fd126624c84708cfb0084040867c94ff10b4192467d8156388a063c67d18b6031c5df8e411b8a2ff40ea8a7e8cfb031c5df8db5049a3d442fb8fa119224fbc32c929d0cb5031e5df80c71ea219f462d882705223e84648467d961a2b445df80c71ea22dac71b88270cfa0a440b08c90818f2efc0638c5b013e08946fa8222818f2b440638bbe8cfb040c6df867c818f0204586802116d602a4027867b0d1e031c0818fcf0cf92efe5868b6b01522efc0828df115a2008403f8e229be32efc6e28a7f010a2c3453f801b1be14e0e6a58ff49be329fc5868b6b0cfa02a46f84e378152020471b4a2d83e636c2514ca2d145138768368e1d25a94dee1e485e306f60254850440788fe0b5c2038a3ca6c3105c20c8b72a6bf17dc2fd853ca1430dec8508376a69324542c088d4a10b421448a53418b0220a2997c3cf1eb239c426e53218c52126c32d5317868e3c027a7d3510bf23d3a75bc2911d6e30ea8f5c60323d54c360b48140a617166c8ad530785de)) (q (ReplayFast.packedGroup 6 0x93c7e7853b0bfe423c57783e707e2099413b83210062012c70c84e31a72147471d831d04e2198c6398c790eca3212331c68327ed09c669c85830642138c138889910ce1e7c22692f91a1e2a82138c32109c6174469c8e3b0bc621fc44581e3090632a2132c0b91f9e4c54018804b00de08c46c0862d063a06c407285970a76423c57785ff07ce030406180dd014e093c6ce8b3704e2393c71d9315049e00c4025806f1b0214746ce80dd1f9e2cdc1328e5324262f245cd8ad7162e041433e426598d231941328b048b2f4c54018804b00de360431681b10adb48bc2adc4ef1c5d0996084826484e30e0c1c28b1b19a62f346bd8de50eb9039605c93150062012c147806f1b0218b411880dd018f091413b40b981d20c7419080310326040c05c8271214e436c7fb81c124a648ec2ef824f050601cc03b81f1266e2c0c28882e705de0bcc812908f247a029c2ad8e2d0f1209dc063928d0dd240a407285cb0ba22b746238b6318de020c58f40e58dd2029c08180e516da165c0ab856d1b3e020c56545978dd2165c63440e58dd2029c2ef810303c6130c0a0845b0cc61cac03083b30dfe1bf46d686f301ca2da45b382bd20da3e541ae8aba81cb03940ab841b191d1cae07086e916d22d9c85182bd16c62acc28f8dae8cc71ba434a869d0de61c0ca0983b301062b245618acd1c3e2b1a2adc19301d209c486d8283064248ec85385df266e409405c855a8c3f1964260455b819a466a138c0b900920c741908193006209c4316853521c20b9c812923d0ab5159e427885f10a2432c4c1426584ca03822adc27f019a09dc0978e9d09ba36fa29ad0c51c5d09c613890e0892b14d44ae4271863a02e40c98d091d9206fc10a81f100ee01cc6c38dd90336147407480310a220bbc8128b030a76189424a86e904e2156c2e585671c5a40a462e859796da324c2b6c157011e383c569835d1941156e3748ccd1716337c6768597191109c618e8b030dd2144429d86252592187c17982ef0a060c842ef8ec90a3a09c42b68efb0f36130c331855b18fa31bc3958acc8ab717442ad46638986172c331855ba8261bfc3a3855b115b10fc4374663898622b43318b38915b38b462c841b16ad1e6e37485df097e078c2e885cb18fa31ac56e93ab18ed15b63128ec90a3a1ba42ef8efb0ada17442e58c7d18de2b74395cc7716c60af40ab8dae8adb27c44f58981134a251c2bd860508fe44fa138c31d1606144429d86250c3e0bcc19085df1d9205c413881e30ada02cc76546e9870a0e241c18cd68cc7106c5e290a51769159e2b38be117ae2f245dc8bd1168a0e242cbce25011e50ba2b3c5670712165c5c18b79164a2dfa2cbc389011a052c2cb8c7319a631347f785610e55165e0a5808d0cc631a465f8c4b0b2e28b2331c663164a3142331c14b011a50eca4093391b5a1c0c71283b319d2130c25f4567811a333466f8ced029a0e143318e24892b02e406680c7818e4a32138c5d10b962d8c5498c76817303a418e8321032600c46e58fa9241202e41388495033637640df90db1a1201cc03b82150bbe38bc28882f3160644d429d91ed0c4a15b42b381e28adb51242714567976e32641568c5b0b96318224ac1ad01d64092138cd390506436a061c0c7063a0c840188fcf1c764c54025824f0c5a1ba44e48a2f018609c408282890f36125466182ad18fd12562b3841b055a31c2144c62d1d9241dc456849284e32cdc0548b9317b22f3c5e3810908360a243cd827117623b241f48bd50ada442a061c31d018e1ba401883211f9e38ec4e48a2f0152012c03d93150c5a093c6ce82691a7206c406185f907ce0fb429d8aef092a2e4c5ec8bcf17aa295e0a8939c892b052c3ae81051b461ab465287a9092a05e2517cb5d16860ab45bb8d9d16d5272601893150c5a09b40d880bd1f2e38ba374cfcf262a093c190819300622bb457986e915ce482458646e982922c7459180dd015a106c08682710f362c8476483ed148d031e074831d064202e40638ae716462c7420d86e90a3a27247e7931515e6093c890869d0dde4b541848b2107262bbc59349c9864203a406380b915ce0c7458e8b2308361ba40188193020627246ec81bf1b0e2c1c0f88215162a2c9c0ab8393246a022c5798e2d161927260d685111e051ba60c9803121b60704929923b049e01bc58a8b270096055c28f839302063b64073456796ee106c65a40c78ace43844e480b906421ba413f80c68dd3064c8709025018200c4173851101720c846c390db20d218943748e2d018d1ba69f78bc68acf02e418e8321032605c48709025014e272408180492336295c0df8d8721b607c410a851d0ace0ab437449c98326409406082e70a2200c498a804b00de492c6c046e996ba31fc6388c8322e2106c57b456796ee319c65a8cc71986052c045839308361ba229ac5550aae28ba05cc193006202e2074c32101d214d42b38b86817302e49d44567864248246534535806238bc4e482151b0a064c91d852f0a3a14d49548b09063a092c0748adb070a00c417382ef0ace4094847935d1f222bac5c28b611c4a023c373867916923bec55c4b4980423ee24e4d2a9161203a419080310326177c5a493871fee0704037804b035a0a0c28882f32592409484780eb17122e145b08b8f16aa15842e78a2b13d610fc4e44b49a552) (ReplayFast.packedGroup 6 0x451c8a191bc999b2a5c1f94cc99a8229043fd4cc7a28e46f207bcc4d01ee330e1df85a50bb510ee300843b0ed23cf496d4ca99ca60c9a21dc96b228e1d3a07bcca9189a18b418a843b198614bc0dd81bd01ed330e18a81bd226a17e491880790f0f0f4c2ed443b8bfa09b421d40f7862a10cc07b80c30f0e01e2654c315222a4a023c3c3d322611d9662687650f0e168c2d28cc3198e43046544cc7998608c462687870b4e16942d187650c5a4a0c13e816d01f602f42998ca8998731343b287870462330a662c00f1fa1330e2d385a5079e30e42718cc31c620484860937099531d941e78c8306560c8c8988dc11c6a0b0c02582c500da32a2661c3cf1872483a660c60919811e1e8a58c4c8e1f1c3c3c38cbe9983183465fc55713c91d961e7831506560c8c8988c831b8238d400a90ad07d61d9413691fa997b14ec65cc5f909f231cc2064cb784fe08c4316827504f205ac1534c7381b231ca65ac4fb196911ce0b48472996b17e427c80cf081932a698e84c09943121c47644258bf2109429d4c99854e09f21e0c3c124a93216952886499070f247968e711e9512f625184ad09791fe63fc843f088e1fa2640c5a5062614fa63fc685223e41dc1f4853b21a22762626c557189931f67178c4698f702cc0a149d78752082c03c480798f6275c223880698f7113c22187f498f303d43b24c778942284263ac49722c9127e0788685062a17e488f92810946127c0de80791a2601248e342e385c60dda639c0d1002d2e762538d13173931c627284df093a344a637c447087e1f82635c5f90a79108e31683d90bf217f4940827d05fe03742114c5d88ee221a62dc9890e5d316627b92ee98ab08e49474c5185263142629c1bb2501314679e87730dae343c2e682ae989f09945544c4d8ab2244a625c0eb0261311e841920298670c549a74bef9e2a21e25f2cc1517c334649b54bd9a73222425ebd11d22aa481a5eac3eb23f52f4e05980da97a304146c94bcf9c162f367b18db8979344f46e74bc5a50a36da14cc0df045e0a645e28d6a851b0a646858dbb051a35c25e3c0df25852f163628d630d9a0a36240828d026e42da5dbc5af0b6201e25dac5af20b20e7c7804bb18c06400a598c4b91889129e2538a648d330cd434c474995222cc432b473799de19622b2c7370e9215925ced2cd00f12e6e06b93c09423284432b4b938c4a46525c7c0d7277d2e360378d30971719740b08ed69713057c07f4b8780e201d40bf4b85894e196a2dcc29d0b712e0e14881751ade3eba5c0cd1b1b22197a5bfcb1d04f92dee3068dde96ef025402e4b7589fa3f025b9c49b2606487c2384a9b8b3a0d1c54d9071034617cc5b7c20f15212dae3148b3496d3167435f86570bea17cc314846f1f264b125b3c6f50ba52d8e7b785e723792a6623d8a9896c306549624b5f8bee17ec1198a911abe4b125add0a116b601625aec3c91e5a139419e80931c7e42845adc00f1a892d5e3078dde96632cc410781a3167e4c9a598cead16624b125aad2c7168e176a5a4c59d0bb64b1c9f1856f1d3e17cc5484b478c52414c74f8656968700448a44b41a6aa10e474a4b3f8bea49644a58eb4967716d40f34b3984ca4ba400b4b379c8e17fa59ac49b14222cce24d8656855328f488d82a8966313f49754b278b5a40e2592c49b09bd2c8e255843496430ba42054b1f816203ea58ed43301f52c6e15c82da962b0f6c79f4b0d8bfa490a584d08b0c792c1e0568af295ef0e141814ae78a9a2b9a579c45b02712bbe2fe841095db3344619852319792b9e30585770b0a3e7205cc0b916f52b7616a8f7a80c301840224adb8b0213a495b4ad389d24002566c41b18452b2e10f8c5695930eac2bb85850ba52b1e83885f91e892b0e0ea8a6a957702e45bc4ab981ae3da255bc3e305da1042559cab3228d2ad62fd85f70bfa15048f093ac956715bc2ba82111fe12a8627a81930a2912d614f84b4945f0a445f78ffd25f928b68fc88eb087e236a4e4c88510ee122444d49bf8b96174464449838a2606b24a5c4650742496243fc4cd1f41219e2ac8e328f370e4c18447658c5e10dc83b85fd01851d763018605137d1cae306894a8187432494840b98172107420c8cb6817332e420d8cc8810f021c01880c30e5602e40c9803121b603ac0d687479e6e144a395c0c30e56436c0c99253010e00c40d6827f2516144a395c087006202e2374c62d05bd165e1fe8cfa8adb494c2add23b20a514d6067840e85bf08c46ff42cf87fa00a416f42898bfe09961f883ef002d03961679278818700c4025806f1b02021c05cd02b1c5d021e01880b9262a012c0378d810c5a08c40d8856d01ca02e498a8031009601bc6c0862d032608c418e81b1014e0b1c7298fcf018627241328e2f04ee14448628f0326ba423c5778e1916762cd45b48ab516de05240434265806202e4025806f1b02272406180e5262a18b4118831d1c7606c403d807100da394c7e783211b3a0a2458482650a6a4a1c1f884e5097109966ce826516f62b945b98b7916ea2adc9b0827180423c2a132cd9d014e14d494380c1166e09941568ab316be2d6c0438b3284cb2ce459f8b4516822d1c59881f727d6105c92740e99a021032072c0b90062012c0378d810ab600c405c804b00de360418e80e9262a08c431685970186039406e81b1014e))) (q (q (ReplayFast.packedGroup 6 0x4bc65a8b8d198126ce2a889b2934715444d14cc1825e48ac1394c1380e6365c6094c4d993603ac79b47ab8c5a18cc077898f046e13bc81582f720f206a41448a4f05ce34846608cbd255a3134331871d830613bc3168f97245e02f452087ab0f2e1e943cc879f0e3a1e72660c0ef09de32fc81582e720f218b413f8d21019a03ac097922b05bd32fe31685a7037a14f265ec31d010e419a65cd1c5089225b24c7c2ef1d5e0f149e1911303560dfc02c8db5131d32de0d58a36996b07040438b8d0255326e2fd8c9a995b48ec8a74c9b8be631ba640cd2109e638aa637c27918de09da63fc3cd077601e2637caa124a531660388075030931362778e2a972f35849174b858c520a7c5c24a95a2be2a549bd4b6d98de4de44d04b5596aa268c22387e296ab113421f87f090b311fc42c4b0f810e0ca24b8c47b08fa25c254ac583207d2a062ce8b5494db017c0524a4b900211243f04a398b024b021d3d311074d28667b490b7267e3be4777813281df03bc2ab89f58aa2243a4d8c551137525e600a800f03591c2e2ab870a8f0f37cc4fa4783a16e0e84207470b8aa228622d2c5510d69103e1f19356878311e4432426d80da477a079c5a50a7503be3168c4d01de08c407980d704fe4efc54b900d196a10342098f9b036251fc64082751fce169c3c140f3846203bc3168c4d01e609b406c80d12162096438583c1081e0c541f08ec9079e349a385c0d901a242c411885a31fa251fc639440f8462036406890b10c5a09641e0870b23e509b6079823101de3134136840f1afe108e14f829d0a59103e316842304b2103a211c5f908220c6c17a8f6921624a5c1e0426d81e608c4077862d189a09b412c840f0b46176a207cf55078312dc7ac8e3d0b4a0f02136c0ef0bf21032079c23101de18b462680f308460f4c20780d900961e1c783832904da430472687af848e09e23c3c0d901a242c4172831b18a631ca207c42301de103c20947658aae460a207c2310c5a0c6c17a840f0bfe4a040dd8d008e1718b411880d901a242c4330c4090bfd108e626903b01e6497c2f140f78b36176a079c62d01de08c40798f07084631342ff80f71a0206ec13e8b1d1b2e178a211c0ef081f13ec65c425987c617fa079cc4d04b2169c296823101de18b407985ff07ca103c63981bb048e4d6a207c62d01de08c462683bf04b2166c77685a70a5a03cc81d8f070bb2160c1e783d30cc200340dd804b04fa108c718840f14951986077862d0462313412c85a70a5a03cc2ff8d0105ea104a207ca3914da044c3fd40f3846218b42fc84fb09f214bc639827d081e03cc17a91808a6331cc20842598c5a03bc12c81bb197a09b6316825903760c3c18d8c730825096629e853f0bf213ec27c8c7304b109862ab889084b30c6c20740f785ea0cb4017841281df313407b825901de09840b7826d0b460a7421dc52d0bb509b6130816f08761694136443b84c205bc21d914f190110ee8a584be84c309fc118862d1afe0b7c13a816d037a09842d2914e84db169c130c4bf098201e40be8c7084b709fc21d93be81df313407b825904b640ec66080ef051e198479586390ed21b2c3858531229e160c6878cbf04da098423d8f8b1dfe031416a93bf0e1f021c193470b989a03dc81d86610bb6169c65b4661989a03dc12c80ef051e096c81d8cc1079e0f141e98661229e160c687859b0e15198613f82310c5a09e462a816b1c9a061429e853f21620c7c069813481df09fc118862d05be09d407781bd0a5a14c4195808702364efa298d0c1229d14b61df83d300f112f6958878a8877021c095425b9e56096a1bec275024609f2153c32b061e18b413e853301d60fca136c5571381096e12d855704d347f44d8425b8aae454212cc62d062a03c424f8c7e81ef313466180f70eca18b46268633049e09641538663087617ec136825b04d22db46bf84bf00da058c0b48b97015a12f4652920f04b62f040468269192609b45b68157049e0c3c860923d195a0e241018d9f06fa04140178b0e897b324c5b68157097a14ec2ec91ec897b2f045b6831f06362a041be8661193510ee3b282a704b206ec07b862d189a10ec298852d0b46430425b9131051110ee3b28633054e198c12c81bd01ee12043168c4d078a0f4c4bc80791afe2a540b48cc1087612f42c1859b1a1a1c2a25ecc590a7510ee17f853907b21c3a153c23104b20a9c21d8315037644c4061443b854e0964626852f0bb50a9e12c81bd01ee1d943168c4d078a0f4c03c84b5095a293c3d7843a84b303dc3b28c4d054e12f412c89790b461e1a25ec231097925e612c816f053a01e225ec62d1afe374c13e42a7989a0c5429f928121b2168c2d384bd00f20f4c153928326e10a9e18a80f5226242c207bc62d189a03dc1df85a506263204298853a81ef03dc626862d19a208c415381bb0a6214b42cd90c106560c8c8988e5305120b1c3a98dc08a5b176c62642a7989a40ec07b87650c66198c66a85a70b0633442968423051e343c1538d97189a40ec316913b198218cc3318e590e1725e466344238462330431685ff0c721d9c3858423197e33761498d0e8a5b14b4195913119af012c04d85e299ab313466885da8a6314c4297832b226235442ef4cd18c5a31346688cd3a4ea346489d4cd1989a0f14626903b01ee33043b286330cc6) (ReplayFast.packedGroup 6 0x13c478c8eaf0bfe06a417382ef1f362a8c21580bd04fa1f766af875fa5923a1c374c5b3069d096e07782a70c5208c437b825b0dd21d7c2ff81ab03521d1c05e87cf848a31ba3afc1ab09e614443908e610096027403893bc8e4309fc3af46e986fa089437b80ef04b6262c2708cb503062e8c0eb8bb884b708c4153862901de3e5c12d8e951e323abc5da80e515460bbc1a7425b81de08c47cb8b9f04b625ac55190788b8348bc06d425b81de08c41538f970dee41e45518c4b051e06ac0d4837d173e24841ec84e10c521804815874705aa0b9c65e8b91017a1e047b7872117ba05c412d8a410b821ecc3f287cf202e1f7212dc25b0dd1312e0778231054e3e5c83c81ab035218a43a380bd018d2e7e88980ee968f432c5a34975817a09da4b9c9730afe25d25aac55116a92d8e5ce84a514212d1e2ac886e8b53432c5b1437d8dee0a9c077900d0b562ca42d48231189631348068629165216a48f185ab0cb62e7c1be816d00f214b45a3937698970a9c59485a90b56403437b8c4b189b0a7c2118c130bc5312e07782a71652145480684f5195a08c42d485ab0dee18a432d827d02da01e42969377182751047da437d8c52144411b85ff165216a42d5900d0cb62e7c05e816d01f606c4296837d1f692e7e6c0827c968f51041934b298bb62d1c2ee46f781de1bdc5948a2385e6146a3f3c5510fcd1bde07786f71446320407a8e2b048a326a3f3c7e712351bde077871d05ee1bdc07a89cf9e6e145237bc2a71446273c0778f190dee262c38793c30a2e2e7c1478cb517bb38048314b9f854e288c4e780ef1e321c7417b82e7247a26d63148737136a19624e7ca23054e03bc25a85ab0a5a178c7db8b9f139e0a9c2d584b50a5a178c259807901360cb25cfc5ab096a14b42ed82370c52145466185f901ea09f432a93e494470a9c31480ef09de0c548479067037640947159074939f144471543a78d6a15341d349b5842a09f237bcec1053a1bda28bc5510a2e288c2bd89988b570a742d59052932f15fc4674987864e4c448f1837900e201624bdcef3226631d23f3c5771231145e2bb857f132d0e9e9c089b5089e1f9a153c0ef1efe0e9c55e855901de0e9c1539079035606a43a3851709de144c316911304620a2416a8bdd11c60e9c90689cf173e3d0c84e840108fe261a28bc97b0a2d2f7607784ef0a2a06ac0d4827f0c5a144c3a38cbd019a312a5d6cd4f0645145e31683150a2e431483383bd233d2e7e21f844d0b812ca67af80d11901089e039806d044d06762f985fb0bf2399c05880fb00e605ac0ce42a7854e0e9c55ec5590aa2246a507c22514b1270e07a8c808ebf3134289471d8a3603ba387c5590aa2270c23d8a0a854f03bc95682a68b8315643fa42a78c5a0e9c0778a8b05ee0a9c387804b063a32f40378071218a3c642e0470f81de0e9c3af8517054e2a2c17b82e7247a13bc316832b06261c3c29e8c47278e18b494c9335163a4dc2387c62d01de13bc54582f705ce48f40dd8289074e1d7c28b82a70656430488984391e8e138400b91130e390a9e0778a8b09de18b41538cbd0a2913862ac8d04854f03bc54582f705ce48f41d3875f0c5a138415386e984fe315469042a78c5a419c277853d0a660c4c28b8f1921da4cd48308289054d138631680ef09de2a2c17b82e70376005c075922f141e1384374816104b5145e277862d062a419c0dd8517204a25ec7a491048a2f1c3c28b4a8ba05603ba507d07901dd1d7e07783a70c66444c277862d20f2144c95693c5197a0bdc17390c520ce48f41ce81bb037a17041eb8747051225ec03680a104da39bc7c884e1245e198c66480c1173e2f74594875f1515138669080eb04fe033416f91e9025513665c384e0874f03bc50784d9229639741e78df504461714278809b1b2e3c6471583a6941f03bc26c8e5d079e37d4111809b1aca08dc815862d20f213bc17b81a90512471c4c484e09367479c2ef497b89e2423a4b8c449087e25ea26cc0ef1efe13623d5d25d1bed136607787ab1366136478c84f103523abc81285a5046e060c4b880bd0bfe099c65a8bc092e325c407784d91e321eac4d984f1035210ac71585a51e324934988832b1c76060c2a887a3175a07445dc4971941e03bc3d589b30306136478c84f11c5627a475782d50b4a263c4b88321148218e43b486cb0aa21f8c77f87f0941f03bc26c8f190f5626cc27881a9085638ac1248273141e2af21d3cfb5065601c41d34abd9e3249349229311241d283e07787ab09b213c478c81a9085609cc757832124be2962215cff7085513660778a0f0356263c02f87ab1366060c26c89e90b4a25c465a8abd2379136607787ab0c5e08dc50781ab03521d1c07a89b30b4a263c4b88cb509b20eac64c8075182532d62a887a2941f03bc3d589b3141e27a428d82f703060b544c785a512e2017c8de91c5235e25b4959930f157b2af426c83671051283e07787ab1986475c07a85150a36479c2f98237193201d466049b384fe262c0d581a9189a144c81280eb019a32d24c5c27f0a2a28dc6264747a04a1d1a4b8c98b0aa225c24c5c9b308fe15444c544d98c0213648d78fb1141d136679e92f10ee213648e24c999bee01dc0e08c989987146c8eb9024941f283c8de4cc18a36145478c82f71e6e37dc07a91e6833b13d40e0819c996b)) (q (ReplayFast.packedGroup 6 0x3a6c7688765125e4eec16a895f226e2562326cd510f2a3544698844d10823dfc698844f088e354407988430c9a3b4416a8f1b0eca46fc7e388469087111c421464d929a24fc2bc87651da219344a74d518f2634c40798d508fab15e42bd87d49aa3183c31b87670d8608bc1488257021a3cba6a2d10723f50bae175923e9a8717d432d4d3181e618cc1438caa972f2e5c06d4d2b88f2218242ac22f07ed214e42a885298ef1e847e188788e4b05d444b462b80fa1c92212c62b08492b663138c76811f023c56c4a2f8c1628ba693c07d26610e061c383809a1b0e84a314ceb811a33aa673c57719cd342627d947e9723059c0a042c5858a2e42050c0a11d851d76300875c9a0f09ac8a94d058c061d8a67bc38327a52efe0fc8bbe8e4b009475e415582aa1c92677c01b1ca91a3608a868c80d3053c0344381829e0e02676c39128dd33ae1c28e9899d308c47b04ce78aa2468a670cfd50af2337e3d081751121337642281750f293356079910e8f07103c1a880751e9a1e0a4b5c0f312d6443a668c2c7199300f417e48899112145a663c2f508151d469f782ae87ef18042758fc707ee1d42661c4f91f81226e4478475113533062728662911303cc3f28cb5242e14ca42dc88908f2216a64cd10f1bbe183430791b3089e1f0217ac2f505ca31cc0744c6b8c021d8c6ef873b0bca1834307850912812b4694d8322937f26fc5684c4da3fe4802502c2ff083d26f63128288928f1f6c68391ca854f0f9469040f38ab2251c0798f7f054e2af226cc4a118d6313426c48ad8aae2782387c3c305da3df466183228b53004c1a842a78ab20294079870f137a0a9c88985a90a2e24848de88ad11e526f62ac894781e63302387c559137a0294153870e837f085455081be8e1f029407989471a0a26f4889870f01e624848de49bd8ab21c3c0798c990c1e26f466391bc937b28142248557137928162ab8a04998f03cc4884cc39a9e0dda5d6c3e9092e45724d2d219134a11343fa49538c4a2cd2499c953175a24ca4a9c449088624c249dc953089224ea660c55711411c3e07991430e1e31bc889855317b131361de8c4d18d5215623a885490b321644354cb590da11fc42d43c1a1960f042b345178a2e21ba64cc0a50aae256a625c557189531be437847b112d31ae7608f251b5131361e883151d8212846d48e4d0865312e4de843f13c1251e306860f128d26064c0857b13d530e640982970f890f561ea8bdd90d2154c43743d58a2e154c1ea4bc59a0a154c1344bb585da0dfa4e6c53f0a7a0c6c90540cf881a3e8c0674787939a1e1a5d6c43f127d2e8e14993f0973f15243f74b5583521d1a4d6d17712de11e44d64b47a37a2a2e2f3860f0c164704545892c84d345441344ab59b2e5102545d17312ad1c76305871c8f6f1edc227890494db0f3c2f18ea92295292e4e0844d102526c64e3844d1035268e988919c926f253c224893681e703cc2a8883493174fcc52549878aae18cc4d8496787d23e0c2368ef9226610ca3e7c2f505ca48fa3b2c62b062a0f847358f548b4f14fc89985a68e8b05bc0b584328b4f11b42fa8c6a8a6721cc23f886084c31d1442040f384c2169c95685330eca0f3c7ac80f30b4635fc75385de81e73d640798e5c8a670f141768e3906fe3714193830f1a9e0f8c7b380d9247e016429991628b4f09842d391130e9b4cbc8a145a784c2169c37bc5570981169e13085570f9d130643483d588fe215a130c261222640341ea91af014a0a9c7ef92ad0b4e0f3c72e8df51b2e130411145a78e5618cc9f391bc87ab098437b80a5201a0a9c7ef92ad07aa160c2d3874d00f23974260c09f187231c426043d584c2029481583d520f11bde05282a720f206a495680731b2e06fc72e86f70b061d365168cdc8def13bc29f93c50bbd0986806860110ba1d3496d829725e2382c37b8171178a09824a1c03b002d03ce0798d6501ae345242ed185106d20fe8e78d088fcf20fc23e884481e73da41e78f5909ba3b742068f551c7a34442fa85f901e51f96420847f107d1f6e31587da8f9f1c846418bd88e9b02942ab88ba8e430f141768e391efa2eb238ec60d0c1e250a12dc5f304b51bde3bc8d0b21d20a5c2658e0a8b531d344b34531910e11e442b451788fe2172153d079035240ac01f84ef0c560a9c2ff83ed1f350f562ee8dd90bb60c6c29f4317a16214f2153cab5062e48fa077c0b12859029607782a7014a288c1798629046206a40d58d010bfe13cc298437d8b5618a45c283d484b717e424d921d1665031e14f9408814b0a9c31480ef046202943f2825b014a0a9c5c282310dee18a407780c70a2e0df42888b1d0f9d0df605282a701de096c06385170dee06ac11886290a261c742fc85a9054e1bdc05280ef06fa031c28b8b550fce2d1c8de860d0c1623ba38ec3c30d0e394c4c345a9846218a498192630f9d145e0d482310c5209fc28b85111f36491c637451783561c82063c0a506fa03bc9e18517054e1bdc4c58b5504b6180438e82d516d62d1c3b1876b0b5242044d140a584b60a9c31480ef1a56029474a85ad1d5e2ccc1779056814b03bc15386290dee41e45458cbd04b62e142dc8d1306fa08946958079222606ac02f80a502e208c47cb8aa3168e13bc5368b1d018e0a3c4908bdc818f08c431480c694db01240be8a6c8fcb) (q (ReplayFast.packedGroup 6 0x2e0c47a4dfd8b3637e627b8f229be7078409b8dfc930b05d444c48f991f226126f4ce4704b137961e28bb49ba724ac6e986031229374e4b48a49123a1d3c3c58fdd124d373e83f82a50902160c56388590b12145a6e4c4810b062b1a1d3c639074e18da6dfc03d064d36ee63183fd160936e623b888e9b6f201c626855319312db61728c72934b2db42a989a498ef13dc68c92870ae12bae63b88469493249c2be891494872bac5248a4295a73e6c12645218efe2b4c2904daf8b3649d493385dc9b5715f44844da987a213926cfcedd02fe13926cec0d9198d366658788389b2711dc43a4c2ba46e435217dc57d0f690bae17d82ea953b15f441c453b9da6005a290d1eb144913e6290851f18550b4e27c82d30a75280627e8a9d1401255614889548b8701bc03885c29b0f13f46ad4d8585264f3230ac6150c9e3ef43c648c591ba16044624b23964621c249ec293127932c62f98d5a978b15d4108856e95af24cc5e28b56919b300c56b8cb106d6141c46648b593a212dc51a8881116a3e1c4464d018c0618143f0479988f61e62663cd01198d35c60868b649adf01bc02c4d6b815e1eea6b1c6032259356e920856e9a2341ec7e58a2499f345ec79f49998a1e3e3416b899897b316cc32e434d869a103a587c57d1065289e515912f143d157e2af8f1693fb37a44fe401d83ce0072509c34d263928061a285748a830c3c1638b0f0a811be669184390645101e4ce8a1f144e101c4e5455f97b21be42af49f393e615fc2be88cc93e7244c2c088d293a327445098a01090627ca678c2431da52eee72f8f1695d72eec088810b15d52f5627b910717aa005a52ad0571ced032e05480ca833b13bc0ce4a4994aa2922537c4f50a310946524825114dd338e6e4892a85a717d41694cb99846043c5a74c9f997214842918c9e9973307428f8c2897eb13fc0d64beda1722b0a00ec01d0ae1084610881e69587391c2b84a5f9586338c52f81cf17e92b0e6088ac317d9170601e85c0995f18c48344c858e3a3c5a62ec013001e036a5b9c0770c3d2d6e00d8019000920fe2fc85f5107d2cce4df8cf9190e173c6784b2388ee2232577cc9f1852148c65745478a8e101e2748406910b0f3c7ac8edd1dbd025e04b908886af11f423c8884812f0be482e8d69006e0164038809706ae356a3becf2d07924cf476e8daa867b3d2c1e4833d1dba1df254cc41308160f3c7958b3d1dba3442409c9e5088e204a4b7c97d087e25ba545c82908f220ba4b3cb850c52126c5998eab07460d445b98013027925363148b32912b1ce43a590311e3e158a444cc5d10d10cf61e4833d1e592156314865a905b126c87f43cb9b9a01641e584e4815f02bc413472f95163c5a326caef0499157e436847b112902be057883687ef18dc3b58d0486830fa43138b2284af0bcc95740af8c1e03cc39786370ece342c057888923a22b6441e40af8e5e20b412b8341015e183c079882b107215dc2af4257815e183c07986370ece342c397891107ee19345ab8ffb10aa095a444c0af107119361fb872f0c9a02bc9db80f315b222221fbc64d0e5e02bc9db89110c1e03cc1fb855f953220c21fbc3f70abd222630786370ece342c65c455fa1de2d5a12bc8a123a22292057c0f3105a1cbc20a864d020625341a08889105620c430786370ece1b0c3b4844915321b341488bdb21f20524366860f045e2f6c2af8257015e0f746fc494d905a1cbc307864d01e622249db83f7230a377a1fbc60f0c6e1d9c1fb8bd891133d2c1e492491e5a05f45ad833c905b1cbc416894d1112358a4a6c82d0e5e19349db860f01e618044a689670c6e1dac642860f01e618dc3b986d70ece342c5ab91af223a481c6a8c58304321772642d0cb15f72bec4624967892e259a57dc57b1909222632693b71ff622224a6c4a1129a0f3c57d494d8c4e1284622482d8e5e183c32680f3276e450c6a888290af611fc5ab472f81e620b4326872f129a406c0b882911e5d32e643791d110e5268e473843f11ed257e06b8f52929b28b4420c0d71f011cbe416864d12be4ee4397857b12da10fc463472f8c9a21044af93b90e5e2532420c82d01e6210465c914316ad2106420895f905a183c07986370ed219344d1882b0e72257a4d1c0f301ae462c4d1495f887e257c4284d5d938210fc4f24a958c8a0f024afd39710f120b64168a9512a635746b58645105a257c4a64d6b81e635745ab85771071358e30780f31242377a6aec82d0e5e19326a8c0f312da377a54ac60f01e618dc3b38a9512222d5c6a88855106535464af882a952b20b430780f30c6e1da43a58d510c8a357441984eb152935764af8d510c1e03cc26090bb23113546079918516ad20b64af80f3105a34c6415847b106120b630786370ed2377c415882d07b6157a1fbc22f07ee20aa2afc60f0c02157a4dec4ef1379157e681855f0ec12b267c9865c93472ae429880f3228e377a4c4c2f9035206ac82d495f8c9a4ee432680d701e620cc30786370ed21804275918905aa10441ec8760929b183c07986370ede199c3198b570a2e0f044a6888892a7444c1778fdb0786268c343494d8936254c26e8ac910b11cbe1e78e5d1bea365c92e9441044635947da872f18e24ebc4c44843a6220c92420d3b90c991e562bc8dde8c9b34c43268d510f92111c22689451272) (ReplayFast.packedGroup 6 0x463c8d5892704ae239430288a9115e16142a78e6a8e1307ec38449d5900a39aa38cc22514bd137e4a98f19015e3d744728605164646ac71e877902e21c6446a84df0902223445790091101262654b8bec8ca70a1c1268653141a3da433190db0306308c5e08cdd036a1e8a150c2a1259123ae1e98322900b23542bf89268fbb1ecc22388ea8f3f275422388048ca70a1c126865313121e7c5c183498b3a0d2454b897916c20f141ddc5e11b6a3f4c1bf803f15850d262ce81a909e24b241dd83491c011e7e5ec81a715d61f743cf4aeba032198c6cc883b266e2baa3eeca0103523de43ee8eae8f3f20ec3cf8d9f9ef235ac1618eae9ad71d7c97590e7223219724c4c9891b3e2e0e0578b831ad53796179905a9b3f28ac2ce8b611bca0f146da85e096c31a941e485f316c1262651589891b3e2f62515d05d12f126260d38989266e28c417d918f1455367e86d82871b3e2a5c5078dab8062391c85c86e89b3f06a40d58f790ebe416c87387088ca70a1c126865319530054009897909e6474a329c65317b302bc41d4653850e093432984f109fe2b4e0d68031007e3982329cad3050e09343298ca9035a2a5c01f803707e617fc3438bd899530a1c1268ad30ca632a21ddc3c907764b1493b8d5499533de498887dd19520c9496b8d9e99530f0c69147dd85de1f743844653801a00440ca83f30dd215d42b885ff2622194c6d58687078632a26d5c4bb09b92b4e143824d1b5617e42f984f109fe104454b8ad29b570a1c1268dab1eba06b46e3c03f082536ae143824d001a00440ca83cb0dd134460b8901a956f0f8c55b919318e533f66d58902944f0ee41bd473ba10a1d8c513873b1a222452063c629018d32c662e8d291c4d2dbe9cd8b6e98e3358c28c4b8b8eba28ae5248a2a970f1d745248b6f8ec61c1c43888811f162262598c75d14922c8c515c8b1114622a467e876287973e0417683cb0d0d28967378b6f11fd285e5c38d150b7e2e2a506cb3509362c942fa90cf02ba11ba4e2d21b1f69266e9b98c70931b4d5c1a891cd00ea3d3423749778be617d471b8cb08a43180c29048ff8b3a38e4548482393ce27144cd8dc7141914363ae91470efe1cf448a850d142e3f2c515899d211a272a38fcc590e3d207e4f389c5087a283240cc5750ade16d46aa47fd8f06413420742778c5209dca16865a8d331eec8d4898d130a1a6430188fe8f0301b40388b30880b27cc4bb875d1146239442f878122f60b5c20246e995861ba42ba450d8a1a3f142748a248e3f34ec7cf43df90461f6440c87f70ffa202440f83df09061c7a485c985110222644468445203923fe47a88ff121646ec80e4dff918237fc48545a98b523bba5c1c84b11022e0c44c4a318306180c66f8a308d33264c4fd89e314361a6450346eda3521bb47d8890a9cdf346c6c886588a8f235448e88e50a8e2452735c6ed200939560f38d5f00e601dc2da861f0cbd38f6705829111812f6600785f317b2370c9f1857103f619726e1c00f001a16d42d981e7069e15d2564c3ed084e370c32d4aab8282059c0b4865a85432b2423741fb9abe083c150801503f510d600b8aab016210d21a4c3490b6615ba71ccea10cad2bee3008f170c6a32d4865876b15f538ce545910e85d70bac8dc4d63858e425a5ecc65325d615ba384c34f26562f622afd1472286157c2f2860d0c16358c4ee44038c021e0478b87090bce182c2014e278a024422712ca450ae1361ea2f93111b0d387e9fa89169963448c941846e8793167465886a50bc217cc93392c4877716741e483bb1c024b142f98a9126ca195a700cd551abe01cc6f9c4b90d7d32c63528d231961377639e8a8b0efd0d361a68c729b73139426e8325074a38f2638c07902f631c25edc231019a2f6c1264d038c522cd433184ab19ff0fa418644a1970a128486743a7a0321ad46cc89ab0c160e9a626c629166a0b443314bdb81d6315404381309677391c59d85ff002a350259dce47002e41342b78b3b0ae92d5e0ba883085d30ba482681b695d74bd478b860d0c162772505c5e51ac524de49b863a8a5713a429549ff875239da201d019080621aa4d5c6011bb924ee6dc8872912b174c1d58894926f383c6ee492d8c7618cc30089f307823772421d321170a126c4a6829d1e263aaa1bbc84306ed23763008b570ec6377c39d85e50c16470428482d7125921de2fa8ef12605201e4f991430e9d152605788771c4e406449b85490aa71534481844911b915362be8dab0892238a2a4c807203218cc6ef85491376153445045498aa615249bf893b141627fc4d583fd1e7124de7008d99237921de38e8a2d04c3180431c87690ece1b0c0c890191b321d3a0c8c6cd015e180422d81910e9e2a7445d8bdb1be633fa0c8c0af0aba064413048078c16183c49b479f8c66198c70f42fb8e3a1e7c17d8aea8f3f313438e88070afa154c31b87670d861e7a17dc71d0c721d9c36182fb0f3f1c746db879f08ea20ba3cfc877108a3f0c3cf4aeb8c721d9c3618aea8e93167431391690e911a962ce87488323183c87c822f1a060a445ed92b51ffe052405681390d4a0642707c82b08ee20ba17dc2fb0afa36ac0ba8e0e9c3f450c4f98b469c1f43e445f4e018c16183c4ab860b0c1e44444b042fb85f61ee26dbcdb723790a6614c888092ab0a4c4aa4dff8f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c45f860f0695129e41393430ee61b5c5b042eb87c213c417591290556090c7aa434b86962af431b443b911a11e442f43499ef62db47b442fb8b4645aa150c5f915461462094c12917b10a461d08e9482532f94094412b909604ac454860509da1d843628c3a84d302bc0958871135e181419e88a9109608bc134854f116109a60da84ed0be21614458423f8a960b5c56d423b8f9e4bca0f1c71d03c6211c117823b047e110c51789dc847f18e43b386c304aa06d444e423b945e280a0f1c291108d04ae09589490c2e258a095c6190c36279a094cbd9025217dc5af85fd25be08ec11f84e8812f3d9404b412985420d2409480c502560bec0f1883b015e2a6c8a1871d08762d1c134898711b910ee462840f04d216044b8440f8c721da43658d6711da231c2ab85ea83c70d24150812b025203140f1939b170d078e1a482a1025615240f143bd9542070a1a6cddf09c246f21a5c7670d860ef2150c12b0252035c6ff8129054204ac17d834b01b20344057859d16d20d3472392c50962079421d435381b2034479b92b88697035c1a593371bfe035c112840f015e0d1c4f9835287932fc40cd930115850d4e64c8c5f043e397a1a5c0d717060d340d482f305550bee0958a0d05f50cf605788ae85f704ac09480c505f60cf499b875d069615245248b6e86971d7480c89f316de2b5c642433d85f604ac09480c5067a03341a58353015e46ac1e44353940234841a9434b85f604ac09480c5069620141e4cb6f0c0a21c21a5c129067a033406982fb015e2cec5aa8f72867b04ac6ff812905f634a462e871f17b21d7c0f380770b6a0d3c7a342fb825604a406b833d05f620ea19ec12905e60d2c5ec412b825204ac5928877166904ae094833d019a034c1e483cf1eb213743c484a502562d745ce8e4724ed04ae0958bd8879304a419e80d706920f2480d83c30f12271426e43c9907627cc99b8898867b04a412582a10252129c69481c309d20f2419e83cf0b3a22142f043c98542129c0948d29038613a462e83c917b113a61128bf0894f04a406c83cb0252129c5ec86a50b3a208c2fa85f31b3a15c420580150e11129e09480d9025a129c988832909760caa253c2a1044a2f64253857503362fc2253c5f90be64b7c5f8434986922f621dec91b187622fa01ac03506fd0d4e17782aa8697092c15543498252092c78c42a1848e04a212dc7dd089e110c3d841fb9882301c93e81c91d66321a0c8cba5169a042c530412d8f1236a4025412b8b3a208c7238571262207ec35f83cf26560c92094c6530252093409681910542096c5ec8a970b3a0d245b48989096200c4080812b171a398c6b285e084b7069c12d854927362e2a12dd3370eba069c4f9914306961dfc39e825b1396266450f434ba28627cc38e8dde85430a847c08ab909d10a867c09337034e2ae415080af122a4494301873a854308944bc8a9721b636ac52c42618e3a2c3a0c8c5a903221c7c41d4191825a194c0c88ab92286078c1de425b843e20148a1878083c72af438e825b04c2078c5dd4261a286402a12dc839132e15fc51788b683232f640948d9f049904b63298129049a04b40c8882d03222a5c1e1901b26e6129c26e8e4121420404252869b134e0d4c2da8988832325e40c8849b1ed24f5412d84a709ba44e4755425b84b620641a58979133639842da8031131106465ec897911024f544bc8e610df200c45fa8818825b4cbc094824d0ca6254c0968f5d015e388c8d58260825b06ac0d48f79025a254c7bc8d6b00261d1a096c49b15460d2c15085b5133504a6096819102522a6c5ec412997b2194c096812903222ae45b484810e62137e51684de8e6320ec2ce91430e3a20c439883ab0bb524ce5bb90d30bc1208e2ce8ead0ade17cc51245a98b5220ea383ce631ce116a6057854d8b3a13c496493cb1aaa475c0f341918ca604b409485a9107615347b493370e3a18dc3b986d70ece1b0c3b4819103c62d84499454d93e6257c8928ab90eba201c3b189150d8a1c1c2a6882292bf4cdc38e86370ed2180455c88068b53194c0968129278e02bc8d585a912be4e6c13045a9815e46ac8928ab904c10ef640282618daa1e02094c49b04c243fc7b4849b166a2c9425385f502523aac98193111dde38d41944261a78e254c24d8b35164a129c26e85f51d560ef42d49302825b04b41308a0d89d22f642b3c59d078a159c2f046698b3a4b1c2b3c5db24ba365c0518e931be513a65ec859d0d4a17cc962856f03f61afc1d092eb0972005403981e684c304b41e785e31bea47246cb8c12825b04b413084e9231e292448a86030c8e19a4454854d9876212a274c261025a194c2a684e916461d745248d111c7913a63298261025a15343ae8a951146292499b877f0e7a239445484e9147a159a2a6c40d0bea104c2538c451f56129476581291cc63ed2130c12d266e1c745068b0f1f0240641308ddf0a9a09a25b0c2911ba92c3e4f98aeb9516377a506c71d025a4cdc5068f8115d6410c6cc8dde95d72c3c7078dde941b194c057812d266e27cc44088998e3a2a546ef4881881a17e459f856f0b6a16cc5ce478190e2212c30293628e3f4c1c05744df913221c421e8880825b091432984df1e32283417785190be613cc3c0871f1ad201646e2800b025a0404a2e80730e6d283626f8f19015e) (ReplayFast.packedGroup 6 0x168c14f8b1d05ea1be40c191430cc61c643c08087034e29043d487a10f4a03cc89747198b4614f237cc1291afe0a7c2d1903b0b561c7c8b546c585ea1b1433191430a02068c17d83df26d60f6485d8833107220ac41b85550e7d1b160d183df26d604a417a85010a83484c40242f585f614042fc81290c5208c420982f5048a00fc63e42f5882604a417d85f903460f7c1188fb305e914061ef93b307be0bec83c8aa307be14043628129044a41e48ab82fb0cc6060c2fc8629046215041f980c1118e19f2362c2fb07ce0f9469082568a030f7c9d78f5d242620ec0d183df26d604a45b580f30df10f7e38c83df0a02450c33182fb0bf2068c42392c5228e335441d465381e6194a280c71904b604a41ef82fb0bf2068c28092c5228e0f8c38c86c5014a206689287bb122a180c48546c58ca620ea33ecc8716562e845ef8adf16ae19f2280c3df05f60f9c1f183e50e3217e40d183d104b614021efc2fb07be2a8c36282fa87bf0bec2fc81290c5208c41ef85ab0a2a3604398c245188d0f7e0d182fb111a3d7438c8921044a198c0c1896b07be1b544c28bb88e3304a45c290cf0e621c623eec97919991c6638c889902522dac3ee4719825218a417d85f9170a2c740d1823107ce433c4a58575136a20640948b85219e18a417d85f9163a08c40d1894b0aea26d432a84131ea21e04312c7190c49226609482250c520bec2fc8b85163a2dac0d182311eba22344da829d242623cc68980a5113222c432a89be91e7248454a88eba21e20ea44cca1709c5223659f8e868df3248437c48199b062062442c1a9048a17e41188c4724a20702402c4a712ce201449688a309d622ba329d1471c6514068a393370ca628c4892890b07bd0f462b88dc30dd10bee09483d1110a08c48c982fb035a00fc122850085f704a4118888523260bec206888d11321afc46ec5a322b51afe33182250d7e231e052883a913304a41188885232622347a88f990c5217fc27b82fb16d62d741128a4d1ca61c646b4488d825208c439d8780910b0f440948629110a065c446450b8a164e6a446c97915a5221617d83d10252103440385e10cc6217c2d588851d9a396442f4885825208c431485ff07a20bec20688070bc2198c42f88771ac2060c4408d9701f629043c948818cc6297a43bca9b0acd217e99b82250d7d17860948b6b170a433c42f85ab16ba1c7c2f0485fa66e089440ed2130d7d201e09486291afa1bb691d87808a0308c48c981ad00622a5c744850104de09da280c2310c52091440e832885f704a411885010c5217fc1e8840d05f6403437647b18f4e088c79846eda286198c3ae84f7228e201c3b487b10dda03cc31d46ed930a1bb23d8c7b30f7643ac3d842fb8252103411886290bfe140427b83d109ce2e142dc90cf0e3e0bec5b592131009206612292028a0304a411886290bfe0f44206885f10ee2064280800f1da62b44194481990be04a431482310bfe0f4420688771032211c0068015239239848f188eb009521de16382fd001a140242fc12907a220642068a81108f450c3319337044a27cc643882da21e1b5240cc3d1025218a42068819032e208e4bc81ad27aa00c47304819881a04a45c28b6b07a208c431485ff1ea2433c3ee85ab0d4a1c7c6b080fb22d64ccc83547dda4261f72402c805094f02942534805a28e2a543ae892d1146351c85d85088fbb4cdc496883a8f4f01b48db478182523d4412f90528e774a1c91d43d1825208c431485ff1f2e13d42b68129046218a42ff84f31f2e0f4428881ab0c3739840258071013a1cea1e8c3d10a35161648e858513a90f4609482310c5217fc20683d109e23e5c3c0861b00660c8466b461b825208c47cb86290bfe13c41e8840d0f0204a42d58a4d1b2e497430d47818cc6089452f80330642012c9e1806f00e224842df8b331212234c4799191124d1d861128a5f00660c84025806f00e220e42df8b3287a304a411886290bfe13d47cb83d10ebf48ec38ed2530cb10f460948629046213cc38e851103563984025807107a21cee8f183228e3b04a45c290cf0e3a1cc62d58e5d0e3f3b7c71484e48e3b04a47a882250a36293438cc0331a6a4c62384d2130e311be654a910e86db0db450d46698f521e8497b87a68347068c09486291cdd068e68c81290c5208c42da85f9034606546aa8d5f00e62dfa0d1c1290b6a346437c866907c631340d1822508ca4cdc35fcc87188207246034465964e119474a41a38b562a6c5b4859d1296068a334c1290c521afc334859d22be1a9235fcd19025208c42da85f90c52395400a801107e630540f28f81167e068c38486bf04b7096c41d47098c522e145088b1d20d51be609485b50d8b17e428a46bfa66e28c44f98653231e242c3dd465393e638ca2dac629264e3fc42da905284a309445444639a546249a312c225149917862ce852d0bc1186e2968fb48c3323d458a88e48be3033406980168b5b4c442d6436d93c627ec503848306d915962b2907a86db264c4f18a1f13f60db450345eb809201e22d6d45f0ae516a60cb8ee2869716d42d98078845700dc11542918c4a16b4593865905224d92094c129208a2f641a581290c4e23fc54f859d0b5208241e285e08b53189c3524549a6aa03cc253c8b10aaa228a1a5c83b069604a405784f70b5a2f8490a434b9076)) (q (ReplayFast.packedGroup 6 0x128401a4291806a04a4168829103390bee80c834111f9067601a81a3096604a42d584b5006e41140ce84a105d20bec72c8c7f00f202543a9434199c2443a17dc1a3150204a2174c0350e924bb4174883a85eb152c45442e9a28e25aa0cec129006a411411891d70a3614540ce9024834704a401b80350346069c174933705a2128414fd2ed053d0ba60d18129006a0ba44e1834085d3068c094829100690a7e6cc8b312032443a148c2311902067471541a3825200dc01a9045034609de99b84a11b3220ec80c83a7221d068e01a80370a2a13c426c851b09e24bb43b0419d8c524aac07a8141053e09f207dcde10bb900de7aa8035806e092c09480fb0b5600dc13b8d29006a40340e04035806e04a407d8629046200d46bf829f052100d61bc803704ee04a407d8629033a0f149e18877172e00f401a419d825208c4314803704ee34a40d1837901f606741748a91258a0a7c2fc8247163e399a174c03718ba332409485ab0c5208c45cb8cb1005e12bc44091e30446028c192419d806e04a4314823105d2067462342e9848e00da13bc12901f616ac01b86290462034406c82f5048e0ba474482771a320a7c13782fb077240ec55b87b0877304a4118862901b20ba412385ab1cce21dc1f184091ad231fc1bbcdc506ed0bee09482310c520ba400b819f04b24b145ae42f5806e04a411882f5198a0ee40dd8c7285eb00dc09482310c5203ec17a87fd0b560ee40e08d7d081229bc1e3825b05f50f1e314823127ae478c59e43b9825208c4314803701a2091c90142fba28e194c40c42f581b203446f486a481f700dc12580fa83630f1c19540fb825218a401b80fb03620bec1ef8231094a03141dc86630306089417a8c6f043e1e4c5ab8bb885eb198c48882f487730fc417d81b1006e03ec62e812904622e147a683b91a820f2c29c83c319821e2419543b9970a06f46948c5d0c5225349818bfd0a5e14dc6f883b91b7d0f2e01b812905f608c431480fb036212941ef891107e231746a0928723b60a3c1e544a598ba13dc73c910887e304a41188629006e03ec0d882fb182a08941bc866311024e8c13e9113051e1d7448883f127361e4c0798b5711f90fc666a863886f304a41bc803687971d741e58b230c710f2e079893685f70f2c0d880fb006e031468c936b12420bec094823103620f2c68c936b006e03ec62e89671a823e5c29c8cc9065204b6017812c87bf13bc2e08518879704a40d8803701f634a406286290462068c9b5892107960bee33182fa879731744b38d411f2e15020d1c1e71abe068a0d8c037049606c20fdd33703f506c6094803701f634a42b68129036200dc07d83790cc64f0c42f43798c5208c45c28291963e1eba0d1c1a304f907ae27885c1055506c6094803701f634a42b68037025203ec69480c50c5207ac0058291124206c459a8d0305f7450c17accd50c3106c6490921303610a460948629006e07ac917822501f613c499b881c83d700dc07d80db005e1c220d8ca9519aa33e443841a380e62c7a07dc129046200dc0d18cc501f618a40d885f907c60a440f58c7303763ecc1248c4683d7346c0f58d91170201cc5b941b1834604a401b80d901a208c45c941a3834604a407d803701b20344118933705ea1b240d842f581b204a4314823107ca102430d41b184b606c20d1c03701a2068c153d351054e3d3a0d1c03701b2034409486290462068c0f4cde90ff9068e01b80d1025218a411881a30bfe0f946908037025208c431481a30bfe0b1428c41a3806e03640688f3681f700dc06c83cb025208c401b80fb198a2dac31481a30bf22d04737824b1f6631ca0d1c0d901a242cc20540fb806e03640968129170a433c25280d101f62dac314823123c6068c16283288347068c09441b193e618a40d887fd1c661a620d8c629166d068e3148231048e399a09fd12f115d00de17a803711ba0bd401b81290b5604fc8e48ab51cb104fe094803705ea18a411891c9078a478c195403785ea0bec09486290462089428081e906f23e041ef83f1034600dc2538ef9027e04f414f865f04fa14dc04381b1065100de0d181a70a0204a431482fb05ea17e41bc8f810cc6060c6e2803700b212c40368b1d1481129e3318183094e19f2258c7b30f3219a20d1c3df0a0204a431481a305f60bd40f485f91f0208c47a88fb30d7e1e0412f81bd0a6e196c2588265078e44c21efc2fb05ea0de47c087dd0a0204a431481a305ea07a41bc8f810cc63d4435f878104be14dc555854924710de60f4911305e907a62808183044a0bd417d85f903460f7c3318379266e2f7c6438cdf0b7207a44888fd509d617840d3850b225d178609482311ea2217c131825f136916e63318d99203220b21bcc2f505f617e487e8aa305f617e417a90fd035614041ef81290c5216e41bc80130bc2016403780710f4e4ed22f0c2ef1ad10de62fc90fd035606a4094862904620fcc6b1853b209a178458e89b5053a0f1c8ce83788bc318a4039829f0e6d16e617d85f905ea43f40d481290c5208c421587308a030bd417d85f9034604a45c290cf094a14049b485b928160ee45138f0f09c914060948b6b05ea0bec1ef85010fba0bec0948b6b16860bd437685e08a0304a431485f9170a2c7444290fc87bf3e0417ac1a305f60f7c9b585f9025218a428086c51afe) (ReplayFast.packedGroup 6 0x3b3c8f18329025218a41188037006a09fc06385ab01ca4efc0ce82790232046c7ac87b11d9e478c06b82c703623322072c129006e0394314803504fe16ac6c08c5503562d52072c037025200d42d581eb02524efc06680d7146e09fc314823101ca15349c28f37034a0a22072c1290c5208c479b8c70806f04a401b803501ca03c44ec8685062a17e488f8655226903960728129006a09fc31481ad010e04f471780d3007e04c4194826f2182196209ec0e5035a04a401b81bb027a08c40d589bc835b03940948231006a09fc063862918aa00dc13a829d044a296401883170b6e17aa09ec0e5049604f209fd04310ce10ea09ec0e5027a021c01b8129006a08c40d6928703721f7409e8037025208c401a80e50c5209fc0dc8bdb027d06e67ae8dc71c5d06b613f905304de04c209ec13d0496039209ec129046200dc01a827f0c52315409e80e5027e25e41f98225254e296209fc4ef027e144a09ec129006a09fc11880e5006e18a413a829d18aa0894063813d25020c4c12f8078827b17e427d8f9b0821039601b8129006a4efc51b80cd01ca04f40dd8c4e827b04a401a827f277e033451b8629046209d409e823121622aa40d28264827b364423285b481cb04a4118803504fe00dc51b93bf01ae03340638629027a06ec0de90b10be2358c0728ed305a616dc0dc413d825200d413f84e881d737146e692fe806f04a401a827f006e4edc93d899f0c5208c40788e6707d233a40cf8aad13b20a3c5508ad9195640643ae9251018e0c4403c804925fe05c47058553149100de094803701d6360c0c9855a81d700dc0948231006a09fc0638629277e3d340ce80eb06860cfc09e82d081d704a401a8037033a2dac13f80eb277e035c3ae8231018e3d3499b8629228607ec97785ff07b206b4516829083f703ac01a8129277e18a411880d719a200dc13f80cd146e3fdc0638ac3042a43042d981b98bd60ca20d6c0c5266e27cc8a181ad135640dc79f88de835b151c203419da77e035c314819d04de196491d8b431af9067613f823105be399c5a1925281d700dc0948231006a09fc0638629033a360c0d48d8103560b7c91d807701d6197c6908f370c3e0fbc2ff419d825200d40a0d3bf146e03344e7413d837217c201bc1290c5208c401a827f04f200dc08d8a0e806f04a4118803504fe031c3148c55027a09d414e93bf006e05040d681fb033a09dc19f82d1a3c601e414fc049036109de99b81a722861434516855e833b04a401a827f277e08940ce8141006a04a49df827f0462031c11289890696097e0248a5883f70a744218499133506b601a8129277e05044bc803704fe08943148c5507e639f40cec03114b10506094803504fe08c49df862918aa06a40d5814103333cdc1444141825208c4314803504fe31549df8037027e4efc0d581a91e6e260a09fc5111ac500de01a8129277e18a4118803704b23b6c2888f66806f04a401a93bf1b8e3d7499b8129006a09fc11893bf044a18a413a829d1aaa069c0638c55027a06b473e8199006e244409f819d0cae34343d384b900b206141cd8140833b04a401a827f0462031c3148275053a4efc7ae8037027e244499b8225034e315409e91e50b7e01c462c839d00b2050685084130cfa0b540a091250a420db20a0c9110c023774287905e827f18a45b14037806a04a49df8f5d035a0664314827f046228ac13a829d1aaa31547c086e8806b04fc806803502520b4401b834125da067401bc129028200dc09f81bb006a08c46618c72806f00d409482d1068200dc9768037033b06741a08035027e050468c936b062a15240fd419d825204fc01a823125f5050609f80350282168c8f74141806a04a41688035027e0504741819d06820c542a492ed03f7406448888ea83473714526419d825200d409f8231206a13ec6618c73006d050609f87db006904fe01a81290c5204fc0ce81a3034e064c6c08d83247601cc2d58ec11e2212ac0a081fb266e0a7a0fdc231190238ac07a8e0d2555068e094819d027e3fdc01a8231034607ec25a85ab096607040cf8d2920664b147a8825f1d8221549f682e918fe1d4c6e2937483f7068c0ce813f006a4cdc0fd80c51a52494c91d8ec11e2212ac80c8d9925da100c41d41fb83464cdc094819d027e3fdc01a8629100e3d441f4825f15563b049769238834704a409f81a30b5607ae8eb81c0834704a40ce813f006a18a40d18d290ebd068e7fb81290c52201c3c08f510bf20fa41f583ed042a097c87e83d10e6d067609f8035025218a4118903507c2067c39d871c827f04fc1258129033a00d425985ab096a04fc12381a32882296a0d1c1290c5208c412382750846178a0cec13f049600d40ce84d9208a07ac0d180351d3604fc0ce803509b241140f581fb266e28c44888a8b04ee0a464938585124509de6ef860b0f6d07ee99b81fb195507ae0ce8277006a13649e192ed03d509de9dd8034833b04a401a82d1025200d409f823116ea0674148827683474bb40d1429181a2036498241eb924225ac41d41a3a66e40646cc88ea833b00d4094862905d607aa09fc037025200d43148231034606740d382d1052225e41a083790b520e9c14782fb11460bd480c813e85f703cc97682fa874f18a49198ac904f90de60948035152e12d42d587490b3a31fc1dd43418252))) (q (q (ReplayFast.packedGroup 6 0x1dc06680af019e38d40028daf054627cc11280d927de145c1ea821f105636ec84d4005806e033c01a80d1000a450c29987e5079e29e2002c035006e01dc00780cd019e38d4005805f05464fbc395860101a6001457c8b1302f60662069c035006e033c06893ef0e564cbc0698ddf130e3c82069ce1f118a04f41fe8f3d1a1e1dcc2c186d70bba086415740d1815e27cc06c812b1529033e78c80ae80ef00dc007800b002200d40578f191c6a03dc0628287038604fc025809907a6026c6608bfe808f0a1c1264037801e004406883e7049a033c143400f9076011c01b800f0a3a00d4395819d01a602bc2ae9079033e01dc32293ef0fca13041e085570c6e0a9483f87690ee612041ca86cd0dae2ce4157818b043e1b049a24077815e00d483c807713e61cac6ef91bd2016312a0cfc5331c3e1cac4d191bc833b036c694803d01ef00d405782ab1b5e031614382a313e6089406280f727de2b2c28b40f79dfa269497840c58e5614cc3fc91bc808f00dc01a80d7008e031449587a90532212a062c0c5001e01dc05740c5801e00dc02383e301ae0a1c11280af18ee2fc2023c00f006e035c07e804701ae00d441d80af00ee1cac3008287054627cc9f78b65151645b45e78db6808f00dc7b98046806f003c01a803720f220ec05780c500ee1cac06c93ef228614cc3f2851707aa41fc797821f0bae120479440d98e564fbc3ae834d237a2f3c4d140c5815e27cc03bc59b09ee17749e5914d01ed01069648f4703ce01dc82b4037849a0a1c0078ab9006a00dc21d90792692245430187791a1623044958ce321d100de01a9079151602bc3958601081a17d452789f31bbe402c24a855713f222b44c892231441003e02080350c6200dc06c800f107600d439582a30c6233443ae9353018a4fbc1238c8d17f62b3c0bd819910b228bc3f241998c8e377c36b92dd0e1505ee32288c50a0e0dac4b7840e827f070c14382a327de49fc5fd40eb90b214cc28b8ce71969003e01a8631006e010478c91d70332003c01e82a11319036606c81e880832f6441d8035006e093402080eb025605ec09f805f1b8a434c499800d1b0e0c9209fc037049a010401a80eb02561cac9979143033a04fc6ef419d806a093401b804101d60a8c09593ef02f64cbc51688cc82f70b549979143027a31ac09fc987168d04f670f88c525664d04476412b8256388c6e9412b93e64cdc3ae872b0c6e1da49f7874f1b9e14ca075cf1917b1010655c8286806f04f401b80eb0082031401a8631054604fc095819d01a64fbc3319264806f03ac02080c5006a18c40238037025712dc15180af235225a44e88a3516dd03ae0758041006a18c409e813f02f6034c095819d9c8e07020bdc03501b60f3c017803d1b7104fe02080c5006a18c4112826919a204fc0698e470bfe2d0c29d83c9024e0ca209fc9f3044a4cdc1438405027e2364397413d8082035c06c80350c622f6472385ff07ca0b1430d40eb808200d43188047006e29b413440e5888e27c2023c0d91e6e198428c4041806a18c4126828701ca03ac09e817b08262f640d28e4709fa011c2d6804121a60c9209ec0350c623d7401b8bd881d703941268287006a18c4075813d02f6104c5ec81c11c8e011c7238569126601020bdc2a305aa05ec8c7934912d222d20bdc1e326822a2c2ab8c6a827b4cdc13081b081d700d431882570339039612680eb01ca067c09e817b025702bc47289af02560cf20bdc035050e18c40d284fd18b63d641e7817b09ba29149758572834b17fc5748574827b03ac072819f049a0a1c20684130bf204f40808ecb02fa38945ec419f806a06940e19301033e15c405781b18876374a075c0350c62066c07281a5036203ac0dc81c18bfe0fcc5a1904d1ab506e60d884ff0ad2499c8b540eb849a0a1c20684130bf203aa0d8cd1b24da45aa075c13d02023b2c0be80eb148a08148b541a5806a4cdc4f981a5152a374c0d6c72b1bbd069612686250825067601b91d703d9039699780e4827b05ec532816d1d9503ae0808ecb1aca05f42cf807881cb00d43188f5d006e09a2063c1d3182100de2788c70806b00dc80680350252039401b84b301e2267c13f85ab0462031c3148ce924f63fdc03c8e67033e4efc1f492c5027a0f340758752827b04a401a827f006e03949db899f19d249ec11880f10c52399c9df8ff7033e4b141f48ad923ae406406283d9027a067448a88d50eba247411f88e4833b406407991470eba1dfc6ef873d0c1626ec46f8919272e233a09ed147203204f479f88e4827b4064079840281cb00dc8068129006e16ac118803504fe031c314813d095e03946c0827500f2108c0248fb481cb04a43148231006e04f425791e30b5600d413f80c700f2039402483d3064903960948629033a00dc2d581c1002a04f42578231006a09fc0638079277e039406b91e3053e33220cec129006a09fc3148231006e04f49df84af23c609e408d8329006a04a49df8629046209fc13c811b006e04f407280d7095e0b1c66483c51f6904f60728037025200d43148231027a2a5c4bc819d034a0fcc0cb85a90ace208a0d2c035006e06740948629046209fc2d580c701ae1ec432b8ecf00f2012409a8d652542178a0cec37d025104f609480370b5608c401a827f018e18a49df819d04f2046408d8f590f62) (ReplayFast.packedGroup 6 0x447c1f4849321a210920f5c57d0b0e225209fc9ff0add04a62ab8633025204fc11a81eb0c1e08ea0f5c13f0c6604a4426413f815e04fc27b81eb1bae1dcc36b8235041e3754424413f8c6604a409f8235237e08ee31b87730dae230c5b088b2841f18cc09493ee827f08fc3198129046a46fc31b876900be08ec54e820f027d08fe02f83c30c6604a48df86370ece342c11f829721d23c9c797423f8c6604a411a91bf0c6e1d9c685884927de3f7445e423b815e00dc2fc8f4509024fbc83f42358aae017c057930b0c6604a441e8633025246fc31b87730dae1d9c685805f078a2f5c41342339976149c618422fa23a3724874422d89022b1a10ac6d91cad05061768140826f4d2c09b90268427222c23a8896841f20bc23a883083d7375c3b486cd201e26e49a3405f8aae18cc2818129000a069c10781eb00be05ec8bf87e7099e232a02fc50300bd083e2ab81eb000a069c0f6c58102f611f441841eb8aae07ac319803500be218400281a71bae3bf43b487390a1e092c16a81e91ece2a2a02fc633006a4fd46eb87690d9a017a0f5c557000a455c3198035041e16040d381eb042605ec459884d0c1e087c0f642138c6600d42c081a70c12375c3b487390a1e0b542098249042507ae3198035037607aa107c00522ae18cc01a81a7041e09141258f550e56084e151858102f618dc3b493ef0e722b3c1b4850e841f02bc2c08633006a00140d38dd101a221640f542058ece1dcc68586d70c9e35441574005800a002c41941ad93b206b4109899e800b001441441e983763bf20f0c58322d500160f481e10c6600d441e8005014a375c3b48739046216045458add207a142427382590c5a20d20f0c1e9000a18cc01a8581014a078416a8ed103f73bf45bd888283db16042eb83611f9107ae2c081ea83d318cc01a8581000a02940f4914303d507a600281e903da11e423f886483db18cc01a80050b0202940f5cefd03c20b5c47341e98c6600d40dd8581014a3bf40f082d71bbe183430589a9138e0c5463a41e389ee492a002c6330009078630083f70bca400a0e0c073041e38920ddc82b08fe20a20d6c1ad136d06e62a58ee083630d5c42941af87ca2c820d6cf6d006906960469480833f0aec67b419d8c6600d20ccc79f0886113c3f9418b96ce158a072c0e5104905ee5058dde82833dec54c413f8c021d3a067c0cf11ad04f607a8e6681d703ac21f8972826f160c95f412b87c214d2075c0eb0aee15fc4bf40f7837609f2075c973087e260206cd3591ed23dec161878281a7326c28a40cf8afe24a2062c1e1259101de1f68627244a44a201bc34720e239dc2e1839d2141003e10f8ae6801741e406781410a36033c5118633001e0bdc17780371e3201dc28a91d70bf2002c90980c51dfa450c4bd8a8a818b25b418684490e0e3d648e2400b8c6600d44d88533235e002a03bc633006a03ac49080c51362002e305800a806f0bbc17382f705aa033c5118633006a003c78c812b0a2a01dc01b8609205e1da436580d91e6e03d48f39145095237da03bc00f14460bbc78c812b0a2a0b9c16a8633006a27a42fc8635228a1da436686cb00ee03dc06c80d325de17bc09b9272825718cc01a80eb1242335207bd02f0ece342c3048efd15f632d442c916f08d900de3198035006d036657d896d213a23242bd88fa81a71914200896c818b18cc01a80eb12423bf201bc533006d01de29991af1e2d00de8d7910e800b0014067803680bf27cc8a38581116e4d1c95d81e124ea233a01bc03500be00dc2ab85510a62130444e8ab90ec900de01a805f006e375c9f7876920fe1b3424080770fca2f2454540779bae1d9c545828d104d017e01b80770c1202bc300805f1dfa1de42ab8d0b12ba193c2c18df901a501de05789f3018a155c03b40c5a7de4d044f980af1176375c3b386c30ed21b34152907f072a171c304855d257608bc9a38255035e1b0202fc0370c02017c77e87790aae1544685895d1af21204783890e80bf00dc05793ef13e64d0402f80778aa237f4487405f8c1202bc3008dd720fe1da43b388bb1a161b34117828d268e23e40f08e0508b900de0578e1f00be00dc452884d0a66183c31b87730dae1d9c36187690e723b4416a850f0ea2072495a405f8e16155c2ac8dfd144100de70f8ddf0c1e230a007cf1901e5002e6ef91bd0aa226c2002c83b000a002c02f80c50bfa08b42fb85fb006e00d403b800f0dee02bc01a872b0c0217ec9f78d1d0b064d7c0cd8570801f00d400285fb0016017c2fe822d0bee003c01b8077015e0a8c11a82331bae3bf43b487670ee64fbc3f284c1152a1ce436186d71426355c90385f1039220ac28783ff15f101de39580770a66155c6ae91bc81a3166c8a540c58bfa08b42fb85fb006e031401a872b27de034450a874d01a718047908e0b179a261a068cdd71dfa1d9c42c87e50d86489a062c0350e1601de29981ac806f02bc01a872b27de387c03b8ab3006e27ca03bc077268227d203bc0af0c6e0a943b485830d9a15c40f0828a80bf003c00285fd047500de93a819b28e5003e0028233015e00d4005800f018a36bc1438035001e002c9f782a3000a08cc11a85fb015e03146ad80372176323201bca47006604fa007c00504820a1c3e7864c8017001411a8233015e40941554005907600dc0078011006a)) (q (ReplayFast.packedGroup 6 0x3084034866d069d023e1898c21070e01ec0fc808f0df61cd40c68dfb02b230641758b948593065460e8c250626308404a8093181a2ea41648327185207e42e781a4864f307c15e809317520254606809114ce0c4c6108c25070e01ec2c18327183640841ac83af10fe1bf40fb86f318324a4c78e8b94864f007c150835b0dfe1bf443f922103aa1b7c37981f305ba159478242c9812a30341898c21070e0cf40498ba90626308437d82c900d1065661283270686307c0ca8abf0593024404a8c0d03f207cc6148c0b1fd229c20cacc25062630841c381950cf619fc3388703067e303404f809b06a9065661283270686307c164834b14ce026c04c8c0d175207e40f98c2918164a742b583591a9e014c8488be915fa4cfc0ca894286970d0c60f8351181a027c1a54351859207e40f98c2918164a741ac8e1086972ea41a586730d5e4b44611434b86a22ea21a1c31318420e1c1a186ff0dfa19c4379834b181a025404f809b157e0d565d48a6706a300641a7cf4118450d2e1898c2103ee30641a58c1b1fca0d3618e8a66869742bc22d845f17222e521a1c313184201ec1d7835d157e025419e8c0c864f0c4c6108c25070e0c9c55f80950126303419e8ba9062630841a0c0690df50cfe189833d18410c9e1898c21184a0e1c03d8327169e056439a86890df61cb41d7835906ba307c21c845b091e1064611432780e201bc1938ba901323fb45338fe518190cf6a098c26864f0c4c6108c25070e01a41898c2100f619b437d83af06c6306c611831d14ce006473d43178a862e52189c09d01462962188c4cb18490c367a68b9485f72e54053854285eb045c61142eb9e662d3a174cb1f15f90b7e5ca8ef9169d0b2e690800a84db15c41a84267806a28a205cc0b91575090624384d321e5088e23492ea841f164419c41f5839614aa0e9c245001507260798d1681ef17f42fa80f6807f04ec88b803f06aa0d3c0388075048100fe09d85e3222e4cbc0e481f5215611ac11181d3205613bc01f924b1bb249a41a883a30b4d074e11181f5041e365c88b82671df23d340e942679d5e49741a841d38a223f4c7f99117039249741a88b0324d61db46b28245025e2bc49f481d2841f3be47f9820e84bb2d6c02242238276145482485da83eb088c28a81f5154611ba111d1170bf213c48e6846e83a729f460c81d3192d07d6234894b05964cbc09d81c90bb637d48248513058600fc834824b1a42088c946842f04d904ee1cb826709e23c647579057058600fc09d8aa320d104ee13384f11d5e3c640fa81a90bea0e5c82b92e508de04ec12e42ab8bfe065c05f92e484cf44e498f919883eb07d4278825da79614b20fac3971d5e415c78c84f112960724039816d095a07d42ee859b04ba099c1228642850329dc14081db03a6303a140ca7303a229a2133c03f058632ba12ec0731b02083e122827283eb3c6427885d91aaa15c20e4c1c91522187401a41c9a22e0d448e683a30cb904b6096851309e613c489c8326825b3abc89940ff841e07d409681c903ea092407f812d841e04b40fa81d703a2097413380870501099e5f5826305d5097610781d103ae07d4124825c83930724602425d85562faa107c12d03ea040c12e80330096026c1078c6918da098c0898c0f160a07341248bf284bb04b40fa810304ba3acc71d82e904c60a0417a81cd01fd097609681f50206394c5628c63041e31a413382630226303c5828e7301624e8c04e8c671e763194214825d18da35d411ec1cd17e504b60fa812d23e9083e634810d16b107d608181711926044c0868b0b16ca00bc6ed80b10d6e4e8c34b84150c5e01bc038809b013a315c6488bbd03ea323c1c28c97282602940e886ff18321c4c043845107ea083a0fac315085a3f8c64b823d03e904b609682df1926044c5858e51274507d662b8c19192a17440fa42df9ae2324a0fac1f503490aae60182ab021a098c5a54281985a044c57f41c9839230c466582df021a098c5be412d8502040c31e8e430c4603f409682e885eb300c0898af885d72be40828b4a85570aac60140ff9996044c58c40fd81fe03f40368eb085030a040818e4f048e0bac3d182df0a9e152c3928cdf0c7a17cc7ba827b0a250bae1758f85162d0bae0898117147d0ba61748105021a2c5a174cae502262de216fcccb022e044c0868a891632431c5be417b814a05ea14cc2990f0e279216bc3bf04810b4e0798efc85a306540f38fd32792496a163c43d090e11ec1ed90f308421e2c3c786cb0e66476480342c586c634bc36742ab821a044c08b8b4b15f2431c52e41378ed21d9c38d8d0b026d0a861c1835b0eed0a7e34986e5083a0e445f39092853b007c0229389010a2eaa14cc78713f90a4610f87b881734d8405c428d89961fb213ec27d180a31b40ea8a8884fb09f453981d917e50a2e10f883884fb075c0ed8a5c84f318746224277836a20d213ac1d114e909be6178a8703a6333a134c06d1ded099660e83911849093605282a4802f093401d81a9002e38aa126c231049a06a40d580c3002f17e42798016827b121447440178c5e48f409e8016847318bc11c426192ea17fa12fd3111e69095e0c9842a84ab16ec5148c8a848329142ed40f181e24cda11fc603147108ee3168cd2847308e494a4235897a43ca107c0db1ea103c607883150d0a) (q (ReplayFast.packedGroup 6 0x308a011c2f514ce1a5c001c053157e02546068023184a083c5d48313184201540018c0a80ab07cc10f81a48007000c037811680a7008c612820f17520c4c61084cd070e01ec02983af0dfa19e402a4053862630841b18c1b00a60c4c610807106b20d7482b8c1e8123045461140538046000c2fe846f04d2000a011c0030626308403d805301322ea40ab802318360244533817d053a19b433786730d3e19e43578093172a3a040bc8abf098602543d38c0d08b60ab409c8c19015a02d2049c02318360c4c04c809102fa299c14e866d0db2000c610806d017e05142a180928123008c60d83131842024455f836301363034001805301322ea40ab8e810cee19fc34f87030ef630a40868d0722fa38645a78b071729043604d8c0d01322ea405dc2ad1831008e611810d0176299c0488abf0006014c04c8ba902ae0c4c6108e7f0d621c0c0f3802305820b0c60e8c1f06ba33aa0f3c3131842043404c8ba90006014c0ab84d10176299c0488e8d157d055e0a6814b183202d66838b4e8047024455f80030bee17f4011802117d22bf405a92a6821b02645d48053000617ec2fb806d0206043458e8b4e817702645d483131842010c0be80bb169e052c61184d102ae19cc3578e4a834334b45ca40bb8006014c03680bb046204020bec09900a6000c2fd85f700da040c58e8e648133014c00185fb0bee01b404c8a6702fa01c4037806d1e1e2afc04c8ded14cd05f60818b1d1971024e22d821480a7000c1898c21082a024c60d80530342299c9c4866d0cea1b9434986d90e062b8c60e842d18462d3c0be8ff518322e549c580bf15fa079c5d4824393ee116c2348215a15e307a0f3c4d10542150c60f41a180a6024c60d8415000601b404881a1157e30742168b4f042a19ec6d18ff51dee2e52029c05301322ea40d08c1d085a308c0868b4e8343024c60d8091157e00941898c2106c6105457186e70cf20cda029c1030126306c00183131842299c0ca8c1d034202ec75c8c2304d63cec60c8053157d06865338195161a000a0cac42d1971024e20a83131842024c1c28383183a307c2168b4f063a299c65c807100de06545d48fd714b1065653381570cda1a4c3aa8ff505f5055e5338ec50329024e0498c22822f06840f340938126000c1218a6702ae045c65c8115175209ac7248afc8487000c2fb85fd04860c7421b4243800617dc2fe826b017610b4024921082af024c20a8003062630845338157175213441218b4f04d610b460e8e1b0e2a115c31980351b11090e1898c2102ae2ea4268828f082a01ec519817d0d3a1c0c38b90dd075e114c2bf847f254505f60ab8ba9082a000c87d8ff5049e3e945ca4157882a000c038806d00de3c3c55f8ec50cda1a4c0ab8b4f1fea45f45ca4157800609ac05d8eb902fa2aba049c415000617ec2fb85fd00e201bc60c8053157e024c5d480991fae299c60681f71846090c0a98157172a2d3c2168c1d052a3b1433686e525aa307c1558a70852b04547788afc8487299c001807b0e6a19b45388ec5022a090c57e40939832024c533809b055a3032049c14d00a62afc20a8313184201ec00c8c2309a2045c7a0866d0ce61a4c39a86af052a40547f082de80a702540498c0d055a2ea2001c00300a606560ca8abe831b0e0c60f405380a601c403782c917523f5c606800303190b260018a670032308c0298313184213447a081170cde19cc33c86af202a2e541758c1b064e0d641ae82c885d7000c5338c2300323d043378679042b0c4c7408c20811f307c22d8383042a42ba001c091157e0c4c610800318360d8c61180991752134404d8c0d00f63a0433f8703011e0ed2001c00300d70c7460e400381222afc04c8ba90136303461180530626308403d82eb183600cc001835906ba307c161894b26124cac111845b172a052403592d302722bf405380ad166e2d3c217811b285901ae1c286a71b361c0c035821d217d000e1898c21070a02645d48091157e308c0368ceb0dfe1bf46d6867921222bf419b80030606105420d8b4f02362c7a19bc091157e0c9e03d805085d702645d48091157e0c4c6108363004a33ac37f8dad0dbe4b6458d87ff169e0fd485e8afc85d32e54164d32d183d065604a8a5880a70c4c6108c2500a613246114053984a065460e82c9157e014c5d4820f813e303404c818d9fca299a029c31318420e1c03d814f00a606946d8818d14ce026c606808f8ba2309a029c08f062630841c3820f14ce026c60681f318160cfc37f86fd1b5a1bcc33c8053183e0af41ae92d515620cdc20e82c5972a116c6c78b4e80a70c4c610806f0ad60b1402981ef17d10b161ac8363253a0b0c60d420f829e023c2c1831318420e1c03d80711466063437f8727075e0d641ae836506ce0d8c60f8c1b0586415c94e845b03fa124424786131a39063600c8671069d023e1898c21070e01ec614808f181a027c04d8ba914ce063460f82bd06ba0ebc43f86ff0dfa0bac379820e831b30a40478c0d0136299c04f8ba906263084036818d058a1dd437f86fb0ce20bac3918ec50b260e040818e650222105417442c5811e303404f8ba9029e026c533831318420e1c03d80710b1616341628c1b05d61bfc39383af09220d6422d905685d701b46d686710f363aec7628415169e040c08882e8831b299c00c8ba90626) (ReplayFast.packedGroup 6 0x1c071410598422ea40348c25011e306c5338109020a2afa084c0031b150416046802300323b1433786730cf21abc0288fbb202a0d64174406998420e1c61184c90902023c60d803d00aa008c0348ba903122d3c20c8109020a299c18e812508661fb2082c4190046041461341098832056401186930e4644042478b9508b627da082c089070e132437d87110766156422b40699842308c2648481011e306c01e8055004601a45a78419020a1fb45e98433172a0c740899100820b308c5a7841902e213240118133063a3074613829f0e22115c37d85590ee901a6610808d070e308c264808f1836008c001869714ce04143ba83af0b8e0d647868abf1d8a19b40848068820b023401186ff068219c47628ea3157e086c5f48db51819023e6118c210046000c0478c2509920e1c0828ba9028a2d3c34b8a6702af4e2433a870302ad05160a7808d070e1324011841903020e04247845b028a2e54880869d0e0605f20a2c023016602b40a283af02ce1bfca218c191b460a6c0734181811a1ca4380817d815a0eba082cc21011e30941c38c230992008c0018105169e10640be8159172a27dc0ae845b0302123c092872714ce19c49c4417d811e30946118c21020a2d3c20c84c905aa015401191010d3a352438b867308ae4e2453381250fda309c8f985a4820b000c08c8ee8811f023c5d4878900060b540478ba902fa2d3c0b18c210046299c9c481810cda1a4c36c8243172a3fd420a8027020905f6825869714fd023e6108c2309a20234056817d172a02cc0b48543011e05120bec003004605f46108c2309a205fe80a810c82fb3084056817d14ce308c268808d0d621c0c1d783b507120e0c2e38c29183e309c2e88c0d044e1db20bec2d500860cb20abc0ad0eed045e7628abf14b204566da8a5a815b000c1ac80ac8227299c01180031a9219cc762810d9b162afa084c1f1043a08a46064105896e116c0118a67271219b436c90af183e0e849169237097d03be26585e91e8102fe011837506de2afc04c8c1e80f73c3455f405f89a213245d48c25074a34ea02ac0d7184e308c02a8c210046000c082810905e6043403d831d017e017c26884c9175228ec612405f90022024052805e817f34cc69c80bf138a097a03dcc27184601546108023183a03bc3e887ed075a1fd432187f700f6426407940ef882e106c61280ef169d043602a810502120bcc6138c2307ea000c90780031e1a2afc20a8023063a299c76286730e2a115405281290f6904266118c210046306c1968f7b064610e460f835b0fa613442648ba9184a058c98941058d923a6c7be85f5017e190401a40ad86c602565528abe80ab035c04a80ad183e3b447bd8c231836015401180bf020a34cc084810d157e0d7c3e984430fb1043602a8003154904268da87ea820b308c05f8d330046000c6138eaf169230541eb807b07360e646128417183902fe01184b70ff63092056c055072e02547bd92590815025602a80230006102418d8c23183a0c841798c27012a12ec98f839707ae190c05680b500e602fc61290b721ea059450c8ba91a4a0a3205fc02302c605b425681330fde155c3fb40b58b8e157460e800300f229140f88c29193e0e4c9c740ad8006105420d8417169e30940b68e9124de291459440958642299c02a8003063630746118409007a0fd460f8095015a30941cd83d7169202d420a84b708e649ba05ac02301323ddc55f40ad857a008c20b8cfb01322ea45538abe812b0154001831b183a307c15e8c270642308c1fa802301e602541eb839b073a309461484171f2a4e4422a4095812a176452c4095984e190c29f8c9f01e6247202ac095183a0bb41cc81af0006306c2058f7b0bea17e41f0863f063e0c645339113139a01546a68e4d184a48cc05640558bea18fc1f085fd0bf22d3c7f380b500aa2ea205ac0031a7a048461280ad8cb627440948298812b308c1ac83f5004602545d482ed1836102c7bd82b907c233ec61283b70972051c0b7816902da09cc5ca8b4f015a106c07186950d3a1b7438b82d90252115204ac2ed0129026e20d80999c423b1204acc230046306c2058f7b07c234f44fb904b184a2e545a784192706427a049cfeb169d01ee3f88b9f0fed01561db8c2306b20fd400f8f410cda19bc34986dd16360b6c60e80070576478c3aa8c1f139a1064895856b184a4dac25b40279a6600d2011c0030206008c5d4802700f6299a013c0551842008c5d4809309b6309461181030642306c18f8c27183a427c37386dd0f123f3c57e802717d1024e0118ba901261e2457e40939846008c5d481091a6e2d3a02ac0231752040c001817f00aa040c72980231752057c5a7805514ce041c6e68afc80ab024c02a8cb914cd015602a8c1b0206000c166409380462ea408180918006391203dce45197101be0418de280ab015408180231daa2ea202ac05514ce2afc03d86df00aa01bc55f407b86c619ec708406f94ce0d8c0128023175229c40488afd007601bc03d8c1d19723924825862f032a10a40cb8cf1086901ee57e810316360fd406d406f95fa02c465c4055957e0154018802f17d22bf4613850506c6009403786df05c20ff4611406f8cf63a0202ac10300a9008e081800305ea299c0118b4f020a369c57e40558006012a029c3631c0d008e0118afd0226))))) (q (q (q (ReplayFast.packedGroup 6 0xc0a7807f0d5205e40f886ad1b4a368c0b28b4f083a294a03dc4c31846000457e80ab0722008c20b815508b612ec60d909f23aa39d201ec417184500ee1ac835d00f5009e00183b32826172c60682b718510096011816d02c62d3c6ca8ba8803f4e2470182a08033299c9c4866f0d7239d2000c0030002006460d801f169e009461080ad004e42f401d40279da2412c2724025807a3074012831f017d0096001800107862a9455f86730d5e007c5a784c3004600945d490151df22e52012c15f0232136c867401f9846000426180230006007c0598b95004a009c61080bf0cda19cc34986af220230941e184db154a2ea480a8abe804f0094533801f01662e5401e8c1d0032306c01180f127120e243368c290d263b9420a8ff4804b007c00180cd1b4d007e00f8b9502a2009c04a8a67175200f460e801918360004261802300060c7c61080ad011a362c55f80251d1d02565d480191836308c00084c30046000c02a86730d5e05fa013c019183600040018027184a136c61080ad0f1200ee53381150219009e00f8b951846008c00191011a9219cc013878514cd009e0118026803f3bc485a8c2502b2308c20c80dd007a307400c8c1b0002130c0118ba909c60c7c5338133003e0154077866d0ce61a4c38a80e708a6093c1fa80af01b6050c73c803b0009015600f8f40807b006461180010986008c01e83f5081602dc02a8b4f08364c9438886e50d260a7c96a8ff5184a0c5c60f4055800200f400c840b016e3dec76883f518360ae461184c30046000c8258d8f17522e5467d8c25285a046c533801f010a011433786730dba1abc58d901506b2025201ec003021a0154000803d0786308202ac0191836008c0018aa5157e015460f80f9169e42f43158a6681f3015460f838b00062a9455f801918360d7c611802308363a5c70e86eb08b635247fa8c7b172901560018aa5157e00f461082ff18460004261802300aa2d3c20d80f904ca136c5d4810926ce2e52084d1dd2029015661180191836008c85e8a671d8a19b4372909f184a4b3c02a40f99846006460d80010986008c20d8e970dd635243948ff5172a02cc2a18c2502b203e4247403d9846006460d80010986000c1c280ad010603c41d78a670dfe1a5c6d692d9169d006661180010986008c00c8c1d0212308470a8abf007a307c0928a671d8a0264339841708361abc6128b4f09b605b45d49015061904960848321184100f60848c210642299c161836f263e385455f8019183a00f461180231d8a19b433986930d5e1c5409283f505fa3c6469080b101662d3c5ca841b1fe9049661180010986008c9928453169e105420b80b1209630942a18124821300641d58109065504965ca9015175104261d580010006369c09284e4804f3b140134019869a006418d8c208033042455f80190582000426180231d8a19d4381811506b20d7460f839f087244cc09d93cf0b8e051461485cb184d05162618003184e504c606820b044e01e209dc003070e0e246128c29092e12745db8318822b008c7fc4113957e0c746138115245103e622d814281e30004261802302ad023e1908a6680d30d641b9818d075d01565ca80250002130c011802f1d7e18ac76283591842307c33983970d5e40545d484db1c92412c3178bf7188610e4218402f9d8a01f46f54001800201a4001802f06e22a92017c0690002023c60d8003157e03e4533831f184e30746d38125175201fc0178be90a0a01541e2851b0c860014451405597d2141415c8abf004a0e5c00183d706b21b8c16e402f81f2299c00180551b4e01a418f8c1d18461a5c5a7841b184e00bc0008397011e044c1eb80f109c204ec4f785550a9e278c889881e827734e432085f30a2621ec2a5854f114103c672890770a2603c499b90d9107e3512089c0f914ce01a4321831f18460154613802f0002023c0898eaf2132261c48e854b1145044e1e29139002a004c3a3897881f3309c55f80231d8a19b4372804314b2296c112803b0002023c60d8069078a04b42ec8c2927ba30744c4913281c70e5c1e285d904d90006000802782122afa000c00300021a5c0478a671836307c011862a8003308c000802f0076296a000cb4f00d2015400084150832106c6128c1d07360c7c0718133004e48b2071cc5d0cc634e418c4001969e307c089802300d20c7c60e92d50dd635247fa8b95011e306c02a8bd3024a2ea40a5912101c6093c00080f9022f0d641af8efb157d03e696a86eb0e2a1b9c36e808f18360aec0118e1d05ba116c09480f908ae05a41884113969e015401180bf0cda1a4c7fa8b9517a63bc409940bf94ce008c08b408f80d20154011803d06420c6c6118a67183a023c5a7841b017e307c04c81059c2a2afa05fca67183a308c5a7841b017e309c001931f05860e5c17e83d70276190c05a81610e8a04cc331408f80d200f402a80030162023c98f836f05860e5c72383d705fa04ec0e08ec6811f307c02a8069022602c418d8c1d0642299c611803d0046385406d8abf0132105420b84df184a0a0c61540699842023c61184d1175201a40828c24822700f40c4408f80d23094047810582c6000c0c2408f811e306c6118c210046000c5d48105063a1a5c60e8c27169e106c1c28a93029607c408986fb217e504c2e390c31819044e37286930606) (ReplayFast.packedGroup 6 0x1b6474e8c291d4a38240a4814b0589013e6128003009e3a74614404f807230940b78003005a0e6c7d68e9f181a302c0ff8019183e158460d8c270b9a02549ee851f22e900e6016808f010a000457e801b005a308c7a0866f0cf238540278abe805b308c00c8c1f00022bf401180031842001c04684d1157e00b4533801b003e3d0460d8675005f00e4381806900b500b66118c210006309474e8c29011a00b460e8019183e0af461385cb1f2a36b437f90be805b000c74e8c2902de006460f83a500f23eb41048c0b181a173c0cf831d1835009e00185d10b9630344eb8c288033000457e802f157e01441b98c1b06e230840138b950156000c02c800115fa308c011802d003101460178abf00060172013c06b00a230840178abf065e37145338089004d01460178abf06e2434a017cc2300022bf4011802100a22ea403f802f000e30941cb8067172a11a425d8c1b07fa4b3c5a780a917a23a142618359215616f4313928880cf01445d4802f184a000457e8007184602ac0a480ad02da019c3478d530166306c35584bb0d422bca033c6ad016d01460288067063e001a033cc1d1846000457e8023000e0eac1908c1b184e0ff40338b4f023e01bc6128417213e1b9c37586b90e2a419422a8b95014a2bd2037c11f0141019e60e82b900022bf41fe81710042008c519841b00de01ec74b8067019501ee1fe80210dce1bac36e871505b6114c23e836b09ad01be8548d4b213d01ae6128469261900be197802f1846008c03f814f0996001c0bc83210d5a306c6d6909f012900be533807d004f308c60f800115fa299c00d8023005e30842648387008a4f3c33686730e2a01ac013832c80d71c8c37283870992307c0008afd00460e7c1d18c1d1852105c2e5879b0a4a162457b845308ae162c31b848d057e0fec6fd8462804f308c0178c210992299c1c3802300022bf400d80450cea1c0c1d7835920ae116c5338c231842000457e802300360114336869321522d3c02986750e0613241c3832b004e309a029c00115fa057c0b281a1175100be2408c2300022bf4533801b0046000c1cb8053005e0f5c022866d0ce61b9434986f10e2a42a45a7806b263e0c6c60e8265184e105c05a8309028e05ac64f8681183215ac0fe406b872e000c1eb8c2300022bf40118c1b025a0ff484f8c1d226610e47b4806b175204d426587de80d7309c2ae85c70046000c71881f10b4230a41ca85950a3a4c4420a898708a900be0008afd0036008c1ac8371005e2afa029c3c314ce014c52c8a5b063608ac60e8abf010201ec5ca40538986308c0008afd0036008c60d841307fa011433686730dca1c5484f8459183a44cc1e78c271d5e2f72026ce21008900ce18d8c1c800f3084041800115fa0084027867b1b5a309c0298051006601340548b4f000e008c0018dcb063a2ea46118c1d09a23a341c28305029a053c64f8c191d3a3092028c0db14cd01360008afd0042008c0268a671bde3b12026c053063a30840298c2300d6000457e8021004630740288359009a032434586910d3e1c5c0378c25082e1324229406f8586000457e8223265647345ca845b25a641545d4815319e63062026cc21010601340358053058630741c2805100de309c04985cb0ba230a4606820b2185024e6108c1d070a020c0008afd0042008c92b406f86b2308c011800309861344264843d1752309434d8163044607c40c38b95023e024a028cc21183a0e14611806b0106000457e80210046000c028806f0cf619fc6d6868f0e0603241d78ceb099210f45d48c2506121a6c61385d1193e082c606406b9842020c0008afd0042008c60f835d00a219ec34780c900a6008c0008afd004230846118c1f06ba00bc533808300a219fc3818383075e10f4785806a80a7308460d802300022bf46118e810cf61a3c04183fd1cea001c029404d9842020c0008afd0042008c611804d18360ff474080530cf6001c183404d809a0d3406dc0231bd9013661185c71842020c0008afd004201340118c1d070a01bc1ac835d183e0b0c0738ba901b6088c4a5932b239a2e5420680ef14ce037412e40ef858633cc01f8dc081b7308460e83851846171c0118003184a13249e783b314ce1bec14f80db169d039e1c2800115fa0084037835d183e0d64041802309a242fc38086af02f240540a78b950446309206ec66f0cf2349a06dc11f059902ee5a780bb0d1e000457e80a900460c8460d8e75184502ee0008afd0cf642441af80ba819b008c02240b380022bf40558023184602cc73a8a6701770c8460d40b7800636941cb80b7181a36841048e5a816f000457e80ab02921a8c09c845b0006369405b8c290046022c0bc8c23098612ec60d800115fa02ac1cb8023015a39d4265868b184a1b9425c8d4d082a30741c98e96816f082c10b80bb181902ce0008afd029235ec61080850d1a306c25d845b1a5902b60a4800115fa02ac5a780ad14ce0214677868d0d46306c09c845b097502b60008b4f15fa02ac0118321183639d4345869322e2025618f8c1c81030e5c2618003012a2ea40ae90f503e202040ac8467169d020661183970002000c056807d0102299c60681c71b423c246148c190c9633b460d82c309764c7c1b78f6925923702056c417072236c48f88dad08b6427c25d8c1a812b0e440008afd0046)) (q (ReplayFast.packedGroup 6 0x3cdc289800705ce3482003c0870fb600c47218007063a0bbc179851100ee006401080230026012c14385c3003d004e72180870fb6001c17782f30a220064011831d00ee00c40108321082a03b4024843325ce17dc009813f0b7630d401285bb015e021c1128f0d00350096093801e802703b400980110742415c1118024804700c418e802100ee0c840098011123a02bc01180ed08664b9c09f82230bee0e8482b80258be24632011c91d015e00c40258e3b1f9e0a1c0388d8914aa47b435a849709c500860088c78803728a4010801b0046305c1ae81d1158100860128ce5165e09c4570401f803e0082012cc3d19ea149c66c4023987e148c66d401fa5c22bba00cc00704f6001c18e851100ee0bbc19083ed0026004404387db1c8603b4024934d08664b9c00c801f0be24a3200fc169044629147a34019815e2474122808700424b8457783a91bed001e0098011048a006407680070a2641dc69f801f0be204ba00fc31f1ce1001e72180351c86021c3ed824504720064009801102563abc0578a290b76247400980110be2089436a825519120a8c4b48dbb000d006e2a7899c8033021c12282390fb600c4721804b1c76027475780350b8a177c0578a290daa3182003c54f1395000e5358275151900060018019183e007c0128c1b0636308401d80230042299c0008afd0036007c0128c1b0636308404480450cea1c0c00c8c1f0706309c611800717520ebc1d884c9184a058c01340258042009433780be804b000457e8c2307fa00845338019183e0aec00d8c2703b22fa400186dd05b60d641af9141157d008600f831d18460084610801f0032307c0008afd0046306c01482bb06b60ff416d86f50db61b8422d86d90e2a3c142ae8c2701e6116422a84c3082a017a010c31f003f00b40108c1d000e2ea400c8c1f00022bf401180251842007c69b8a6700360224026401f804a30840168c1d0032307c261801f1b8a2afc041835d2719007e0128c210032307c60e838b003e299a012c02d004230740038ba90032307c0008afd004600bc2618c23004a047c5338099157e4b5470a86eb18361c547d3402f805a001c5d480210032307c60e82bd00022bf401180031a6e299c00d8c2301322afc96a80651c2a1bac36e8c1b0e2a1ffc1fe835908aa4504002402d800e2ea4010815f0006061460e8c23082e30940038ba90042006460f838b0986136c610801f14ce047c012401f800e2ea400c8c1f00022bf4011801b0112007c0228c1b0cea1c0c1d7835906ba40b455f4025800e02445d44021983a2d3c5668019183e30745a7802125aa000457e80a90032307c15e838b0046000c37386eb0de6352419c939321263fd49c5824f184a2e5460c8e9d1f26407a010c00115fa2d3c00c8c1f183a0e2c01183590042306c1af8abf1df6299c56680291d2e1bac3778d490cea01845294021969e00846108c1d004a2afc0478019183e008c04d8c22804b0154010c3590032307c0038ba906ba0d6c55f902d1835001e0108025184213340468019183e0e340008afd000e306c01482bb06b60ebc37f86df2596308a003c02d183a00940038112805b00940038abf00423084266808d0032307c00182bd005e306c611841715ee36b4016402f8032307c15e8021004a3084266808d071a0d6c1d786ff007a36b457b402d8dfe0142012cc230032307c0128c1b00420e340a7802d0072299c0008afd07fa0aec011831f19f63072016c021005e00b40198a66807b00f40104033863e013a016c02f03e200840168033009f00f460e403380022bf40018399184642a45a780790032307c0b292e300a500be031802f14ce000457e8025183600a40108023008a19cc38a8c2309963e9a017c019183e009460d82bb0042000457e8023063e30742cb8c22805b3524339806300022bf40128c1b00520332012c025172a00b40b2808f0032307c010838d029e000457e80230006006c04280450cda19cc37286d9041a1abc0f8817900f20e741cc8c29183a0af496a93230906164419d402d8042000457e8023169e00b4533801b010a0114336829f006500b600c8c1f01760412012c0210032307c0008afd08be34b404740218032307c010838b0706307461080250636306a012cc250032307c010838318420e3c6148c2300022bf40128a6700363d0433786dd0cda1af400183fd05760b6c1ac835f06660cc455f8d2d172a05a487181c7181630340c7914117d1009600c8c1f00420e2c60e8383063e3082010c021185200b460c814d184630940008afd0006013c533801b010a3d0402d867303fa1abc871802f004a05a455f84d1172a30843468e151835013e0108c29005a3064001802f1b662afa017c007055a3b9c6064021805a30640a68c2300022bf4101804f183600bc55f802100fe001c047805b9b1a3d02017c04f183600b460c8203184600bc02ace15184100be001808d09a200bc99c405180d23c32027cc23005a30640a682030072299c027808d00fe022c6108abf181a309c02886db0dca4f7404a40518032307c15d800115fa0ff401482cf05b614141ac822b17d1013e00c8c1f029a080c01c8a670576000457e83fd005236c436f811705b500e60428d8d00a900b66118c250032307c001816f005a0e6c7d68c0b0072306c15d804f14ce021402a866d0ce2) (q (ReplayFast.packedGroup 6 0x3c00c8f1b014a375c0268bad1202387c76882d5210e0f8402985e70bca18045d88d1f132a0cd40f18a1c809b4eec0074019814a375c02d890d0032016c00780a50c76375c2278c330f79006602d80a500a6182c6eb891e801f029431d8dd70c66016c9f3805b001e014c30580a50c76375c0d689b0801f016c052863b1bae239c226849f0f79001e27785130c5a41e465e82e7000e0bdc91e8f97014a13bc69c800f1a41001e2778515000e327428e801900ca0e740309113205646c465193230dd6352417b82e709de4a040438a83009a18b481280632495019627780072502021c1954061800e018478c4007803213bc316830f0a6e420c0038d211e31001e815851d063a2a0c00c85370002093c00381cb18020bcc6558d39062a13bc032932f197e1a0c0f78a59189236d48238ad50d6619b476240659a72089436a8c5e8033001c277862d0a7a431468481bd278a0c3c815831d09de14f469c832d05ee0064812800f817a48bc2cc81310f75001e003800f1955018e12780a7017a03049178b7117322c440a8810701c10186277804d222618b4757802f008a08dc812828904c2439c01e400f89de4a040058087037a327402691130c5a093c194832b05ce0bdc11b8019204a0a2405380bd0182348c5b88b9914ae328a003c007001e13bc005862d061e14dc8418d20801f13bc00591130c5a14f48628d09010e0184655800f065a3d1c17b8237051210e2030c31b19563abc007405f843e24a202ec05b0545014602881cf03b63102028c0c7190d011e3028e8a807700ec0d38833025202940f6403d8ae24a7c2ba40359fee1cec2b9402b8056152c2a78810805720342aa8816804710544e4848700b9006e14989e4801f02bc01a80230036016c015800f0016035c65b81a901d1003e007803d13be15f44f5403d8af215dc4f0400f806a008c00780f31dfa27b44f28b9b225d00ae997802a803700d4011800f0036035c9dc8f81228d00d601a843f007a21a401a860d001e03cc3ca8035087e238201ac8f1008e18cc01a800f134615e4169404791da00f601e802b265e03ac00780f30c6600d40fd403d92a600ae011800f145a4ee40578b8f034e417c42e817a804718cc12d88d900564cbc02d8023001e03cc01e80e50aee377c95689e8807b2364015932f001e03cc77e82f308160f9c15389208057016c011802b11b2003c07988131dfa15dc02381410079011e3ea857b088e25f201ec811088e2782011c8d90056008c179840b07ce0f94165402b91b2003c079802b0332016c01e844713da3bf42be858113d605044bf403d8a0603cc4108efd040216040a087d6805703cc007805b0af207ea012c60d11ed008e4ef8447101d003e02f80f30056003c01e8023087e1834436802505aa016c011860d0c6e1da43b786670c662a5449d877d03d6410a01ec00f0056017c079803d088e183431b87690e72011c42d88410f49011e83d81a70e1e001201ec02b00be21d423c870f10a1003e015800f004621d443c8479007a2142011cd9310c5003e011802b00be111c21f800f0f3a221c9dc8864801f11e40238889109e444c997886b001e21ba023c4790e1e14c49dc8796807b06bc9a883e70595008e015885b10fa111c21f889f10da008c3d2402b80a2111c306802b1ed23dec16a82f3007a009406b87a0807b2ae43d2402b80a210fc02f803d11ce014401581bb087e21b40238869222621aa023c0f30b1e13b4057860d008e43dc3b784170a5100ae028805f007a04a40318837008e1dbc33387690e961ce402f860d087e116c32280f3004a41ec0158c8311c6161c0c5405180be00f4079805100c221e4441887d07f2218a031c645000a32d429981a709d60722030c06100be018c1e1911306ee0dfa031c0510375018602882ef0375017e030805b00bd01860288d3080bf017c44d80f321ee465c0d88d310b0e1c84109405f898a272202ec483111d016e83e803480b32d5c3c940558b0211fc6824053814a18da028c3e30d920362027c75b1ca1013627d8c52801316bc0044049978e17bc3824047814a375a022c2e72055010677a8772807b2c945b5849b007a11c4236815d0bea311201ec49b007a456401a403d89360e8c01e804100da09e401a4041893643d40908d43260500f624d90f1006900ee1ac8004807313c495c403384220102018c21f0da500be9308514805b49a480940298c2e0c0420f402787ba04da012c0f31f8d008e04b82f901aa06bc6b48059224e06da010c57d0b8e067448b86091eb61dcc36b8d731bcd007e149824c803703cc5bd4017a34a241a009c9a10fde112c4e9400780261f6c00b80068027004c2778007032638ac4a34013800e005c86d40078a36145483c82f7003e001c06980f51e6d001e00f80130a2a13d483c851b000e006c526923b04c626ca00dc01320f2145400f8f190a360bdc00d8f3701ea479c3d5401f800e004c28a84f520f2070c5268a5b1e32146c17b82e70036007c72182871b2e3cdc2f890cd22f1007e1e7914b26fa37da00dce430069004e83c80128033492c828401380263c64721800b04cd004e7218f19000e0894009801900362a3c0ea8c088037076c0eb8a628033322c53d81d917f1001e0038e430a36145418e82f70bf641dc79b929701da02c40234013806a16ea003c0070062) (ReplayFast.packedGroup 6 0x1ccc66f807b1ed60204037400b8016001c02d93070079002e004800b0032007c44e4019a60e001a005c00700b6008c0048025004e0064278800b00ee06a4177801c8033000400f8889003200844504027800e08941e1805b0002003c3b38d0b0462002401b8067068e01546ac85f909fe00d41bd91f703450096003805b0002003c3b38d0b0012007c012803700ce0d1c2fc846d0902443445040258002003c3b38d0b105e00942c4934b10610096003801f004a13c44504025905e008c97e80071056009c41840018002002441a40018082002c00483bd0002009400b92fd0ece342c00480070082002c0d4805b237e00b44c7803e805b087c45f40258082002c0d380170aa207740048074802f016c41e4009802e01041188017004a002400384f70c5a27cc00787690c021d3c00f802d04b21302016c01f0a6201fa012c23b000d0026004800709ee18b42ff83d9001e1da438d8017003e008c02d802d0b364cec0689317065e34c4012402d8046016c003800909ee18b42ff800f0ece342c00b801f005a01640228583122e010c839404589ee15c498b8b4307e602f40314043890200b41e184c3002e016c00f80070012245c02189e1091220bc1a38d5906f60bc471f84e2808709340ad8359001e1dbc33380a5003e008447685d50ba6122c11081f700d900b600b805b003e002400787671a16001c27b802d20e2160c48b90731942240a016c0231a62016c003800909ee18b42ff83d9001e1da438d8017003e20bc5a1829908c20cbc5e24025905e0a642304009800e13dc8c39033105e005c31685ff07b2010c0228609014a37f40048d3119fa377a004c007062a00946fe84f7002e007c01680091ae60f0c31685ff001e1dcc36b82af056a0a3c0b884e30946109c03c80f700ae030a022c00700b6029400b801f1412270423b849f01a2292c5108021221d010e00384f7105e016c0078137002e00f600f88a4805b001c27b9033230e005c00f89ad1bfa01fa012c4f70b6206f42a24017800e002c8898045205600cc0038077001606a4022923f004a00f45ea92ad00b6005c27b8289005a16bc2d8824512ee089452c8061008628b44cd8fcf09c9010e9f78c92805b001c012803d2056005c964853f063a002c0d4805b044a357c9f78280802f00b4003c083015e003c3b4805b00e218040038023131e34c43a78053002e46b40358838800f020c00581a900ee02bc007876900e21804125800712421d3c6f28d30800f02bc041800b048a001c02d8043035201dc00787730dae1da4038860100fa32b452c874f0432379c8d74043815e020c005807100b6021c0218e6904fe267c00389e9001602bc00787690c02092c7ae8d310e9e46bc49082930409010e057800f0ede1aec041800b034e03cc02181df043206a403b805b013a178c125805f01d20222038c0af010601c4997805b004a017c492892915ce247a038d32f01e61824042807112422baa038c08501060bbc34383c31fb2371403840858106002c0578083265e022c04281a90692254c044408b80ee020a044c0f3124207a2042c3e90c5e065c24b8cfe8107007c419403fa49a00fc1478d5f0616193a040c4811c2e20ba03ecd3106a6379203bc1ab001501b6a2183ae80b30f0c1a282e280ab17cc31480368077003c3b38d0b014a09346bc91030b0601da00fc01f0c02016c02a84c30252003c3b48773047e1b5c03680231a622a743a7401f80aa130c281803b00b604a400787730dae1d9c68580a5107a20a46f382b1003e41bc1e2805902e62efc265827f194901b646b829300d90156418805500464d043008129014a003c3b587690e7201540118005034e143c03e882880ab016c094800f0ee61b5c3b38d0b0ed60294415883d056241bc02a829302e212044148dd522c220e203fc9f3003101f616a92a51ef620ba036c06d055d01ee22484d4808304a40204077845a20ba03ac277104d01be319866303062f0414380a517bd008e7be806f0786016c74d84b71082060c02c807500462f0a03ac2471f0101c66a7832480df0bb44208bb51ca60cb2019c4f1006501b610f88d280cf002c5518f568083010445d402f9e32455c964858309e200bc12b805b265e00fc698828f00ce038c7498d8924e2029412689e915aa377c653836710c1019e75785e30642296201ec1bf00cd00ce01e803303ca3552035c293098e343c62885c92135007600e8d6f0d0d010612781290082016c48b404180820a5c12780af00d604a444e8559114203446fe8bef112101ae0208297049e02bc3078637054a41fc3b986d7055e07e41ca82970aba408c0a7808b202237542ca4041852e093c0358041043201bc03681e1054901be020824f025235ca020c51d0c1e18cc0379337008218da037c24f00d60a5c307866500db452c2c182970a3a183c31991a70432397499b406b8aa204a414b860f015e18dc83f87671a1622442428887045e01a601d885680cf066c9b7406580ea01c416b40639abe346484a406186423aba029c0170892470a000c1b5048a0002028c0b911de013457640238046272409e8882809b13e4119400380a2000a012c1d3000d00664d5800f80b6003c0528dd7004a014a007c0530c1602946eb800f00323c6c455800f1d36003c00c8ed11e3602946eb8bad12023c1c17284811a56)))) (q (q (ReplayFast.packedGroup 6 0x4401c800b00a9007601e8021003a0114017401d807600f40108649102230e45d3400b88f6002a00dc03b007a004c00b80050056152c01c804f00c61fbc037805d001710f400540138076008400b80030066006c01c804f0026152c00e80010099004e00180170066006c0278013007200f401086490046010c0308b892636011c0888bcb007e2f8a023c0210c922c64596803f80b23612011c003007e072c0118a4300960642011c0030036013c011403f807200fc5a9810f188100fe01e802100c22e245808111175d006e01d8021003600fc03380458c2200142be80451f1e1d5c3ac87390e8607d47e54045839e07543a0403f80760084324895b12ba2e9a019c017000606d4002911d052e00543c6879103b61b1c36b825302160aca013c03b036a001488e8297002a1e342a586c711da037c129401380424db2006c05b007a1ef2003c05b1155000e01d80410042001c01980250072396400690db00060a02008c05b007a00840328069002a017a003c05b00420a8c00380210026130c02d803d007e0042001c03b0006004c02d803d0042001c0208039004e30e403a854b04a21f0421e805e804f130c013844b008e0a5c035401180822a2401090df14d207340228a5c8007004c261805b007a00840038043007e000c0248a5109962a1c01c931a800700f402d801309860084021804100720044001405380b600f402940138072004a03ac05b007a008440d82970f8d004e003801300e70094027c041079e013c26e401380b600f4020807100261104029c80300ba202a009c03b007a016c01080410026276c4778053127d000601d802100020b1c481405d8076008440080530f85015601d80210fde1f04029c54b0029003e01080008017184c243800f001643cc16a83ab0f1a0c943868a04800f001c02a805300b6010402e8ba31509001e01d805500a62a3402d8033000e2a12017c0150f95000e0178002807f00bc01f4027805e009a009c02f002501c601788da80df00bc698406d805e3402035c02f126101a601787e280cb00bc3f44063805e1f8202fc02f0f7d014601788de809b00bc49a4019805e0062023c02f1351005600281b5052e447430a878d0bda384a006c02f149a070c006801505fa398201bc02f10e5009602d8047007a008401b93e905460894026808705221ee43d687bd18da155415791a10b0e1ed436b8024809b008401b805b007a011c9f482a3044a09f402090da806f0894020805b00420a8c01e804727d2013401b881b102e1f1c10f9167234231b433588150b060314015404d80b60084151803d008e4fa41488c0e808f0084081805b008e087c112804d00ae00cc9f7805080af01040108d15038901466368281181e017c11e404d808e087c112805b008a008415193ef176603fc13e4047851600844248eb70082229a01ac02f126a007c4d04025805e3c649e1892111c2011c46840018b06452c2c180050082192401c85dd26da176c07d88ef000208240128ba3000a09bc2438904805b00b42c18005008219245d185dd0bb608646f386d11a16192402a80510c0e0f3c01a8650805b0014016804112c100b6112864905460014016804d00822e8a026c04d0082255a026c55518d9001601080630b0600e42c78057007a00142ed85dd2296028c02640058a3a001401c931100ca15bc27e8318800b00ec28e89591f7e1f242a5915b125e00e44a2803b12b2176c8a583bf12a2001422282a91271019e01088be80c700842c48057117d01362c185dd0c9203ec7498207004a01343258c3680af162441c8057052e160c127851d036a152c9b685dd0bb630c40518e9280af160c02b85dd04323ada02bc03b0b12244a001c281000600fe9f4893d08962552017c03f00ad0026004802e80c30474017405f9c5a00ba02cc48712a9008e01e8182800b008c18c8e6d07ca102a000c0010009015e584800480ab18f400240538c460012028c6210009013e0028e431389012e124802e8093027c7744045848a00ba021c021054501067278004807f091c017403da74e001201dcf71000900e67218004802307140e180730022040201bc1b50f9a2e9c3e5403591de253c24389648067008402e402f8c860012013c4450882236a012c0731ad9008e0278004804335dc002401f888a121c14b8048803b152c4a0401b8a9e152c4ad400f887a003a00cc05b1381003e23d8234801710f412040078a962572000ce4f0002001a004c12301f900061e7809d0c8639cc1908e431c9e0c7c6bb8f7100b60a1402580fd030600340e182a3000217742a58d9712ba49bc028400185464fbc5be8b191976332c6598bcb07fa0002003ce43079e4e9c18f8d77013a016c02580fd001a070c1518ba30bba01446cb926e8003000477540059076000602d80830002001c0058005035201dc663800f0ee61b5c3b586010012006429987628033020c03b800b000a06a46638001014a07a2004c0cf0516379a003c00b000a0024003932f048a006427885131ef200e4654803305a200ba00cc01f00d1002e005932f0016016c00f898f114a001c00580010032016c4c7800f0ece342c00f801d00760a3c4ec8dbd00350076005805b131e007c44840198016000402d8007003e263c01e8903003e008c02d898f10d2007c011805b131e262c698800f0ee2) (ReplayFast.packedGroup 3 0x9401c800b002e003c02088ee802f010401e80390026130c03788ef00ea1e8c7c440138016112c21e8041007223bc01e8054802300840088013007600f43e2401380760044005802d058e00e44a040118072004400f8041004e23ba008c03b007a1ed2005c03b004200f4005801900c600e401a400b808200f400580690a960042005c05b006e05d402880050c224812001c0410005000600089d2800701cc00180170016009401c88ef00a2224c007c00f058d002e0018017001600f401d806f00da203440b857d0061002e01e8003007223bc00b880300d2003c0054003802e000c002803d0026006c00e804f00a6)) (q (ReplayFast.packedGroup 2 0xe44414003800a0034005843d000a016c01081751186000c0108415001200f40da80df16a2015c5a240058016130c03780110026009400b80050c220064007848707b643cc210878b0f1a1e3c2a586cb0e1a1d0c3998f8b005206e429584d5036605cc0bb93d88033005c01c80210022152c00a88b8802f) (q (ReplayFast.packedGroup 1 0xe4002803b00060002002c003000a001c010854b002a2112004c00300a500160028007a65e0092002c893000701040018005000d000e002805b0006) (ReplayFast.packedGroup 0 0x410006001c02d890d004a000c003800900e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31625 : (runProg 6 (evenMask 217) (s31625,get4 s31625 0) p31625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h94 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4053 u14 14) u22 22) u78 78) u86 86)
  have u67 := (R (R (R (R Z4054 u14 14) u22 22) u78 78) u86 86)
  have u5 := (R (R (R (R Z4055 u14 14) u22 22) u78 78) u86 86)
  have u69 := (R (R (R (R Z4056 u14 14) u22 22) u78 78) u86 86)
  have u29 := (R (R (R (R (R Z4923 u14 14) u22 22) u78 78) u86 86) u93 93)
  have u32 := (R (R (R (R (R Z4924 u14 14) u22 22) u78 78) u86 86) u96 96)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s31625 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1146 7),Z5837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,(R (R Z7529 u28 28) u116 116),Z2157,Z2157⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z5027 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),(R (R Z6844 u28 28) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,(R Z7725 u116 116),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R Z545 u67 67),(R (R Z5291 u22 22) u86 86),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1782,(R Z7105 u116 116),Z1782,Z1782⟩,Z2556,Z3692⟩,⟨⟨(R Z806 u78 78),Z5722,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1977,(R Z7276 u116 116),Z1977,Z1977⟩,(R u62 Z2789 62),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4900,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1201 20),Z5861,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2212,(R Z7592 u28 28),Z2212,Z2212⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z5044 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6892,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2433,(R (R Z7755 u28 28) u108 108),Z2433,Z2433⟩,Z3443⟩,⟨⟨Z578,(R (R Z5307 u22 22) u86 86),Z578,Z578⟩,⟨(R u100 Z1857 100),Z7158,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2620,Z3739⟩,⟨⟨(R u65 Z854 65),Z5755,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R (R Z7393 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2855,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4956 u14 14) u78 78),Z87,Z87⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6744 u108 108),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2246,(R (R Z7628 u108 108) u116 116),Z2246,Z2246⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R Z5220 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2453,(R Z7785 u116 116),Z2453,Z2453⟩,Z3525⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z5475,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1900,Z7196,Z1900,Z1900⟩,(R Z2663 u116 116),Z3784⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5778,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2064,(R (R Z7449 u28 28) u108 108),Z2064,Z2064⟩,Z2875,Z4804⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5011 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,(R Z6804 u116 116),Z1373,Z1373⟩,⟨(R Z2316 u61 61),(R Z7696 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3326⟩,⟨⟨(R Z514 u3 3),(R (R Z5273 u22 22) u86 86),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1738 u36 36),(R Z7036 u116 116),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7830 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3637⟩,⟨⟨(R u71 Z739 71),Z5500,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1935,(R Z7246 u116 116),Z1935,Z1935⟩,Z2735,Z3835⟩,⟨⟨Z1023,Z5804,Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z7485 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2928 u118 118) u128 128),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),Z5842,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z7566 u116 116),Z2171,Z2171⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5032 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1461 29),(R Z6854 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2413,(R Z7729 u108 108),Z2413,Z2413⟩,Z3390⟩,⟨⟨Z550,(R (R Z5295 u22 22) u86 86),Z550,Z550⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z7126 u116 116),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2581,Z3713⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5730,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1987 7),(R (R Z7288 u108 108) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2830,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4926 u14 14) u22 22) u78 78) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5868,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2230,(R Z7596 u28 28),Z2230,Z2230⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5049 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1604 u96 96),Z6896,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2438,(R (R Z7763 u28 28) u108 108),Z2438,Z2438⟩,Z3469⟩,⟨⟨Z589,(R (R Z5311 u22 22) u86 86),Z589,Z589⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7167 u108 108),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2634,Z3754⟩,⟨⟨(R u90 Z899 90),Z5760,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2023 71),(R Z7413 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2859,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4963 u14 14) u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1328 90),(R Z6762 u116 116),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2254,(R (R Z7650 u28 28) u116 116),Z2254,Z2254⟩,Z3211⟩,⟨⟨(R Z462 u14 14),(R (R Z5260 u22 22) u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1698 65),Z6986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z7791 u108 108),Z2459,Z2459⟩,Z3579⟩,⟨⟨(R u7 Z707 7),Z5479,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,(R Z7200 u116 116),Z1909,Z1909⟩,Z2668,Z3801⟩,⟨⟨(R u20 Z971 20),Z5783,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2070,(R Z7457 u108 108),Z2070,Z2070⟩,Z2882,Z4809⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5015 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1378,Z6809,Z1378,Z1378⟩,⟨Z2336,(R Z7701 u108 108),Z2336,Z2336⟩,Z3339⟩,⟨⟨(R Z519 u3 3),(R (R Z5277 u22 22) u86 86),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1743,(R Z7049 u108 108),Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z7837 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u71 Z746 71),Z5508,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1942,(R Z7251 u28 28),Z1942,Z1942⟩,Z2758,Z3859⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z5810,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u121 Z2121 121),(R Z7491 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2941 57),Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),Z5850,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7584 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5036 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6884,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2425,(R Z7736 u28 28),Z2425,Z2425⟩,Z3420⟩,⟨⟨Z557,(R (R Z5299 u22 22) u86 86),Z557,Z557⟩,⟨(R u100 Z1796 100),(R (R Z7135 u28 28) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2596,Z3725⟩,⟨⟨(R u1 Z823 1),Z5740,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2838,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4930 u14 14) u22 22) u78 78) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6341 u116 116),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2236 u108 108),(R Z7603 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3069⟩,⟨⟨(R u65 Z415 65),(R (R Z5054 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z6900,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2443,(R Z7772 u108 108),Z2443,Z2443⟩,Z3475⟩,⟨⟨(R Z596 u108 108),Z5464,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1873,Z7173,Z1873,Z1873⟩,Z2655,Z3760⟩,⟨⟨(R u20 Z922 20),Z5768,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2053 u36 36),Z7429,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2864,(R (R Z4775 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5003 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1358,Z6784,Z1358,Z1358⟩,⟨(R Z2263 u36 36),(R Z7674 u108 108),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u90 Z476 90),(R (R Z5264 u22 22) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1704 65),(R Z6996 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z7796 u116 116),Z2472,Z2472⟩,Z3614⟩,⟨⟨(R u7 Z716 7),Z5490,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u69 69),(R Z7223 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u20 Z2675 20),Z3823⟩,⟨⟨(R u20 Z977 20),Z5794,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z2074 100),(R Z7470 u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2897,Z4850⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5019 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,(R Z6829 u28 28),Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),Z7713,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3353⟩,⟨⟨Z529,(R (R Z5281 u22 22) u86 86),Z529,Z529⟩,⟨(R u100 Z1751 100),(R Z7072 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2538 121),(R (R Z7844 u108 108) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨Z758,Z5712,Z758,Z758⟩,⟨Z1954,(R (R Z7255 u28 28) u116 116),Z1954,Z1954⟩,(R (R Z2767 u118 118) u125 125),Z3863⟩,⟨⟨Z1129,Z5815,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7512 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u57 Z2948 57) u61 61),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4896,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,Z5856,Z1182,Z1182⟩,⟨Z2196,(R Z7588 u28 28),Z2196,Z2196⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5040 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u29 Z1566 29),Z6888,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2429,(R Z7740 u28 28),Z2429,Z2429⟩,Z3427⟩,⟨⟨Z573,(R (R Z5303 u22 22) u86 86),Z573,Z573⟩,⟨(R Z1817 u67 67),(R Z7143 u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2611 u118 118) u122 122),Z3733⟩,⟨⟨(R u65 Z847 65),Z5744,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R (R Z7360 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2851,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4934 u14 14) u22 22) u78 78) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),Z6735,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u108 108),(R Z7621 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5213 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6915 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z7779,Z2449,Z2449⟩,Z3505⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5469,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R Z1894 u5 5),Z7191,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2659,Z3776⟩,⟨⟨Z954,Z5773,Z954,Z954⟩,⟨Z2058,(R Z7440 u108 108),Z2058,Z2058⟩,Z2869,(R (R Z4781 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R (R Z5007 u14 14) u78 78),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨(R Z1366 u28 28),Z6795,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2268 u36 36),(R Z7690 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u90 Z486 90),(R (R Z5268 u22 22) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1733 u36 36),(R Z7020 u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2480 u64 64),(R Z7825 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),Z5495,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z7239,Z1924,Z1924⟩,(R u20 Z2684 20),Z3828⟩,⟨⟨(R u20 Z986 20),Z5800,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2083,(R Z7479 u108 108),Z2083,Z2083⟩,Z2914,Z4857⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5023 u14 14) u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1391,(R Z6837 u116 116),Z1391,Z1391⟩,⟨(R u62 Z2356 62),(R Z7719 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3373⟩,⟨⟨(R Z540 u67 67),(R (R Z5286 u22 22) u86 86),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1755,Z7086,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R (R Z7851 u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨(R Z780 u14 14),Z5716,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1973 u118 118),(R Z7261 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 Z2777 62),Z3873⟩,⟨⟨(R u7 Z1139 7),Z5825,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,Z7521,Z2147,Z2147⟩,(R u121 Z2961 121),Z4875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1149 7),Z5838,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,(R Z7535 u108 108),Z2159,Z2159⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z338 7),(R (R Z5028 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1430,(R (R Z6846 u28 28) u116 116),Z1430,Z1430⟩,⟨Z2402,Z7726,Z2402,Z2402⟩,Z3385⟩,⟨⟨Z546,(R (R Z5292 u22 22) u86 86),Z546,Z546⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z7116 u116 116),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2560,Z3696⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5725,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),(R Z7279 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2825,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4901,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5863,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2213,(R (R Z7593 u28 28) u108 108),Z2213,Z2213⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5045 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6893,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2434,(R (R Z7757 u28 28) u116 116),Z2434,Z2434⟩,Z3445⟩,⟨⟨Z580,(R (R Z5308 u22 22) u86 86),Z580,Z580⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7163 u108 108),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2623,Z3750⟩,⟨⟨(R u65 Z856 65),Z5756,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R Z7407 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2856,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4957 u14 14) u78 78),Z141,Z141⟩,⟨(R u90 Z1322 90),(R Z6746 u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2248,(R Z7630 u116 116),Z2248,Z2248⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z436,(R (R Z5221 u22 22) u86 86),Z436,Z436⟩,⟨(R u65 Z1692 65),Z6971,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z7787 u108 108),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z5476,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z1902,Z7197,Z1902,Z1902⟩,(R Z2664 u116 116),Z3787⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5780,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z2067 100),(R Z7450 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2876,Z4806⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5012 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,Z6805,Z1375,Z1375⟩,⟨(R Z2320 u61 61),Z7697,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3328⟩,⟨⟨(R Z515 u3 3),(R (R Z5274 u22 22) u86 86),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u100 Z1739 100),(R Z7043 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7831,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3641⟩,⟨⟨(R u71 Z740 71),Z5501,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,Z7247,Z1937,Z1937⟩,(R Z2740 u61 61),Z3839⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z5805,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨(R u121 Z2115 121),(R Z7486 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),Z5844,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7568 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5033 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z6878 u108 108),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2418,(R Z7732 u116 116),Z2418,Z2418⟩,Z3412⟩,⟨⟨Z551,(R (R Z5296 u22 22) u86 86),Z551,Z551⟩,⟨(R Z1791 u3 3),(R Z7128 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2582,Z3716⟩,⟨⟨Z811,Z5733,Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z7289 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2832,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4927 u14 14) u22 22) u78 78) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5869,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2232,Z7598,Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5050 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1605 u93 93),(R Z6897 u108 108),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2439,Z2439⟩,Z3470⟩,⟨⟨Z593,(R (R Z5312 u22 22) u86 86),Z593,Z593⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z7168 u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,Z2635,Z3756⟩,⟨⟨(R u90 Z910 90),Z5761,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2030,Z7418,Z2030,Z2030⟩,Z2860,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4964 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6780,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2255,(R Z7656 u108 108),Z2255,Z2255⟩,Z3231⟩,⟨⟨(R Z464 u26 26),(R (R Z5261 u22 22) u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1700 65),(R Z6988 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R (R Z7792 u108 108) u116 116),Z2461,Z2461⟩,Z3589⟩,⟨⟨(R u7 Z710 7),Z5480,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1911,Z7206,Z1911,Z1911⟩,(R u20 Z2670 20),Z3803⟩,⟨⟨(R u20 Z973 20),Z5786,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2071,(R Z7459 u116 116),Z2071,Z2071⟩,Z2884,Z4810⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5016 u14 14) u78 78),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1379,(R Z6814 u108 108),Z1379,Z1379⟩,⟨Z2339,Z7702,Z2339,Z2339⟩,Z3341⟩,⟨⟨Z522,(R (R Z5278 u22 22) u86 86),Z522,Z522⟩,⟨Z1746,(R Z7051 u116 116),Z1746,Z1746⟩,⟨(R u57 Z2512 57),(R (R Z7838 u108 108) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u71 Z748 71),Z5709,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1943,(R Z7252 u28 28),Z1943,Z1943⟩,Z2761,Z3860⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z5811,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2123 121),Z7492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2945 57),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4893,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),Z5852,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7585,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z5037 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6885,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2426,(R (R Z7737 u28 28) u108 108),Z2426,Z2426⟩,Z3422⟩,⟨⟨Z559,(R (R Z5300 u22 22) u86 86),Z559,Z559⟩,⟨(R u100 Z1797 100),Z7137,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3727⟩,⟨⟨(R u65 Z840 65),Z5741,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7302,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2843,(R (R (R (R Z4734 u14 14) u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4931 u14 14) u22 22) u78 78) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6409 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2237 u108 108),Z7604,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z5055 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6906,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2444,(R Z7774 u116 116),Z2444,Z2444⟩,Z3498⟩,⟨⟨(R Z597 u108 108),Z5466,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1874,Z7177,Z1874,Z1874⟩,Z2656,Z3762⟩,⟨⟨(R u20 Z924 20),Z5769,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2055 u36 36),Z7435,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2865,(R (R Z4777 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z5004 u14 14) u78 78),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R Z1362 u28 28),(R Z6789 u108 108),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u36 36),(R Z7676 u116 116),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3254⟩,⟨⟨(R u90 Z480 90),(R (R Z5265 u22 22) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1706,(R (R Z6997 u28 28) u108 108),Z1706,Z1706⟩,⟨(R Z2475 u64 64),(R Z7819 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3615⟩,⟨⟨(R u7 Z719 7),Z5491,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u69 69),(R Z7225 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2677,Z3824⟩,⟨⟨(R u20 Z980 20),Z5796,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z2075 100),(R Z7472 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2899 u64 64),Z4852⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5020 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z6830,Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7714 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3355⟩,⟨⟨Z531,(R (R Z5282 u22 22) u86 86),Z531,Z531⟩,⟨(R u100 Z1752 100),Z7077,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),(R Z7845 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u32 Z768 32),Z5713,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1957,Z7258,Z1957,Z1957⟩,(R (R Z2769 u118 118) u125 125),Z3864⟩,⟨⟨(R u7 Z1132 7),Z5816,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z7513,Z2131,Z2131⟩,(R u121 Z2955 121),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4897,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z5858,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨Z2198,(R Z7589 u28 28),Z2198,Z2198⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5041 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1571,Z6889,Z1571,Z1571⟩,⟨Z2430,(R (R Z7744 u28 28) u108 108),Z2430,Z2430⟩,Z3428⟩,⟨⟨Z574,(R (R Z5304 u22 22) u86 86),Z574,Z574⟩,⟨(R u100 Z1845 100),Z7152,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3735⟩,⟨⟨(R u65 Z849 65),Z5745,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z7366 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852,(R (R Z4742 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4935 u14 14) u22 22) u78 78) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6737,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2241,Z7622,Z2241,Z2241⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5216 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z6916,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2450,(R Z7780 u116 116),Z2450,Z2450⟩,Z3512⟩,⟨⟨Z638,Z5470,Z638,Z638⟩,⟨(R Z1897 u5 5),(R Z7192 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R Z2660 u116 116),Z3778⟩,⟨⟨Z958,Z5774,Z958,Z958⟩,⟨Z2059,Z7443,Z2059,Z2059⟩,Z2872,(R (R Z4782 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5008 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1369,(R Z6796 u28 28),Z1369,Z1369⟩,⟨Z2295,(R Z7692 u28 28),Z2295,Z2295⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z488 u78 78),(R (R Z5270 u22 22) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1734 u36 36),(R Z7029 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2489,Z7826,Z2489,Z2489⟩,Z3632⟩,⟨⟨(R u7 Z725 7),Z5496,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z7242,Z1925,Z1925⟩,(R Z2687 u36 36),Z3829⟩,⟨⟨(R u20 Z989 20),Z5801,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2086 57),Z7482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4859⟩⟩,⟨⟨⟨Z334,(R (R Z5024 u14 14) u78 78),Z334,Z334⟩,⟨Z1392,Z6838,Z1392,Z1392⟩,⟨(R u62 Z2360 62),(R Z7721 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3375⟩,⟨⟨(R Z541 u67 67),(R (R Z5288 u22 22) u86 86),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1758,Z7096,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z7852 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z791,Z5718,Z791,Z791⟩,⟨(R (R Z1974 u110 110) u118 118),Z7262,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 Z2780 62),Z3874⟩,⟨⟨(R u7 Z1141 7),Z5826,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,(R Z7522 u28 28),Z2149,Z2149⟩,(R u121 Z2962 121),Z4876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z5840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2161,(R Z7537 u116 116),Z2161,Z2161⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z339 7),(R (R Z5029 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1436 90),(R Z6852 u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2404,(R Z7727 u108 108),Z2404,Z2404⟩,Z3386⟩,⟨⟨Z547,(R (R Z5293 u22 22) u86 86),Z547,Z547⟩,⟨(R (R Z1788 u3 3) u36 36),Z7119,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2576,Z3708⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5726,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1984 7),(R Z7281 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2826,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4902,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5864,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2226,(R Z7594 u28 28),Z2226,Z2226⟩,(R u121 Z3055 121)⟩,⟨⟨Z386,(R (R Z5046 u14 14) u78 78),Z386,Z386⟩,⟨(R (R Z1602 u93 93) u96 96),Z6894,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2435,(R (R Z7759 u28 28) u108 108),Z2435,Z2435⟩,Z3446⟩,⟨⟨Z583,(R (R Z5309 u22 22) u86 86),Z583,Z583⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7165 u116 116),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2630,Z3752⟩,⟨⟨Z859,Z5758,Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z7409 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2857,(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4959 u14 14) u78 78),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z6754 u28 28),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2249,Z7631,Z2249,Z2249⟩,(R u62 Z3191 62)⟩,⟨⟨Z440,(R (R Z5258 u22 22) u86 86),Z440,Z440⟩,⟨(R u65 Z1694 65),Z6983,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,(R Z7789 u116 116),Z2455,Z2455⟩,Z3574⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5477,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1903,(R Z7198 u108 108),Z1903,Z1903⟩,Z2665,Z3789⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5781,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u100 Z2068 100),Z7454,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2877,Z4807⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5013 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,Z6807,Z1376,Z1376⟩,⟨Z2332,Z7698,Z2332,Z2332⟩,Z3333⟩,⟨⟨(R Z517 u3 3),(R (R Z5275 u22 22) u86 86),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u100 Z1740 100),Z7044,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7832 u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),Z5502,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1939,(R Z7248 u28 28),Z1939,Z1939⟩,(R Z2741 u61 61),Z3854⟩,⟨⟨Z1062,Z5806,Z1062,Z1062⟩,⟨(R u121 Z2117 121),(R Z7488 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2939 57),Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z5845,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7578 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5034 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z6879 u108 108) u116 116),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2422,(R Z7733 u28 28),Z2422,Z2422⟩,Z3413⟩,⟨⟨Z553,(R (R Z5297 u22 22) u86 86),Z553,Z553⟩,⟨(R u100 Z1793 100),(R Z7132 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2585,Z3719⟩,⟨⟨(R u1 Z814 1),Z5736,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z7290 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2834,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4928 u14 14) u22 22) u78 78) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z5871,Z1235,Z1235⟩,⟨Z2233,(R Z7601 u108 108),Z2233,Z2233⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5051 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1614 32),Z6898,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2440,(R (R Z7765 u28 28) u108 108),Z2440,Z2440⟩,Z3471⟩,⟨⟨(R Z594 u108 108),Z5459,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7170 u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2651,Z3757⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5762,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2044,(R Z7419 u108 108),Z2044,Z2044⟩,Z2862,(R (R Z4769 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z4965 u14 14) u78 78),Z247,Z247⟩,⟨(R (R u90 Z1338 90) u122 122),Z6782,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2258,(R Z7669 u108 108),Z2258,Z2258⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u90 Z469 90),(R (R Z5262 u22 22) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1701 65),Z6991,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z7793 u108 108),Z2463,Z2463⟩,Z3591⟩,⟨⟨(R u7 Z713 7),Z5488,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1914,(R Z7213 u116 116),Z1914,Z1914⟩,Z2671,Z3806⟩,⟨⟨(R u20 Z974 20),Z5790,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2072,Z7468,Z2072,Z2072⟩,Z2885,Z4812⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5017 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,Z6815,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7703 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3351⟩,⟨⟨Z523,(R (R Z5279 u22 22) u86 86),Z523,Z523⟩,⟨(R u100 Z1749 100),Z7063,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),(R Z7839 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u71 Z749 71),Z5710,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1945,(R (R Z7253 u28 28) u108 108),Z1945,Z1945⟩,Z2764,Z3861⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z5813,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2125 121),(R Z7497 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2946 57),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4894,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),Z5854,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z7586 u116 116),Z2189,Z2189⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z5038 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1558 32),Z6886,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2427,(R Z7738 u28 28),Z2427,Z2427⟩,Z3424⟩,⟨⟨Z561,(R (R Z5301 u22 22) u86 86),Z561,Z561⟩,⟨(R u100 Z1799 100),Z7140,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3729⟩,⟨⟨(R u65 Z843 65),Z5742,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2848,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4932 u14 14) u22 22) u78 78) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6589,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2238 u108 108),Z7612,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5056 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z6907 u28 28),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2446,Z7777,Z2446,Z2446⟩,Z3501⟩,⟨⟨(R Z598 u108 108),Z5467,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1879,(R Z7178 u28 28),Z1879,Z1879⟩,Z2657,Z3763⟩,⟨⟨(R u20 Z926 20),Z5771,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2056 u36 36),Z7437,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2866,(R (R Z4778 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),(R (R Z5005 u14 14) u78 78),(R (R (R Z271 u5 5) u14 14) u22 22),(R (R (R Z271 u5 5) u14 14) u22 22)⟩,⟨(R Z1363 u28 28),(R Z6791 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2266 u36 36),(R (R Z7683 u108 108) u116 116),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3257⟩,⟨⟨Z481,(R (R Z5266 u22 22) u86 86),Z481,Z481⟩,⟨Z1712,(R (R Z6999 u28 28) u116 116),Z1712,Z1712⟩,⟨(R Z2477 u64 64),(R Z7821 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3616⟩,⟨⟨(R u7 Z720 7),Z5493,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u69 69),(R Z7236 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u20 Z2679 20),Z3825⟩,⟨⟨(R u20 Z982 20),Z5798,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2076,Z7474,Z2076,Z2076⟩,(R Z2900 u64 64),Z4853⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5021 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z6835 u108 108),Z1389,Z1389⟩,⟨(R u62 Z2351 62),(R Z7716 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3359⟩,⟨⟨Z535,(R (R Z5283 u22 22) u86 86),Z535,Z535⟩,⟨(R u100 Z1753 100),(R Z7078 u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),(R Z7848 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R u32 Z777 32),Z5714,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1963,Z7259,Z1963,Z1963⟩,(R (R Z2770 u118 118) u125 125),Z3866⟩,⟨⟨(R u7 Z1135 7),Z5817,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7518 u108 108),Z2136,Z2136⟩,(R u121 Z2956 121),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4898,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1191 32),Z5859,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2207,(R Z7590 u28 28),Z2207,Z2207⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5042 u14 14) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1597,Z6890,Z1597,Z1597⟩,⟨Z2431,(R (R Z7752 u28 28) u116 116),Z2431,Z2431⟩,Z3430⟩,⟨⟨Z575,(R (R Z5305 u22 22) u86 86),Z575,Z575⟩,⟨(R u100 Z1848 100),Z7153,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2613,Z3737⟩,⟨⟨(R u65 Z851 65),Z5750,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z7381 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2853,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4936 u14 14) u22 22) u78 78) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1316 90),(R Z6738 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2243,(R Z7625 u116 116),Z2243,Z2243⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5217 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z6942 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z7781,Z2451,Z2451⟩,Z3517⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z5472,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨Z1898,Z7193,Z1898,Z1898⟩,(R Z2661 u116 116),Z3780⟩,⟨⟨Z961,Z5776,Z961,Z961⟩,⟨(R u100 Z2061 100),(R Z7444 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2873,(R (R Z4783 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z5009 u14 14) u78 78),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨Z1370,Z6797,Z1370,Z1370⟩,⟨Z2308,(R (R Z7693 u28 28) u108 108),Z2308,Z2308⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z493,(R (R Z5271 u22 22) u86 86),Z493,Z493⟩,⟨(R Z1735 u36 36),Z7030,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z7828 u108 108) u116 116),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3633⟩,⟨⟨(R u71 Z733 71),Z5498,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,Z7243,Z1928,Z1928⟩,Z2719,Z3830⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5802,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u57 Z2089 57),(R Z7483 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4860⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5025 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z6839 u28 28),Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z7722,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3376⟩,⟨⟨(R Z543 u67 67),(R (R Z5289 u22 22) u86 86),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1763,(R Z7097 u28 28),Z1763,Z1763⟩,(R u121 Z2550 121),Z3690⟩,⟨⟨Z802,Z5719,Z802,Z802⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7263 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 Z2783 62),Z3875⟩,⟨⟨(R u7 Z1143 7),Z5827,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z7526 u28 28),Z2151,Z2151⟩,(R u121 Z2963 121),Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z5841,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2162,(R (R Z7562 u108 108) u116 116),Z2162,Z2162⟩,Z3018⟩,⟨⟨(R u7 Z340 7),(R (R Z5030 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6853,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2407,(R (R Z7728 u108 108) u116 116),Z2407,Z2407⟩,Z3388⟩,⟨⟨Z548,(R (R Z5294 u22 22) u86 86),Z548,Z548⟩,⟨(R (R Z1789 u3 3) u36 36),Z7123,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z2579,Z3710⟩,⟨⟨(R Z809 u96 96),Z5729,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1986 7),(R Z7285 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2827,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4922 u14 14) u22 22) u78 78) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5866,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2228,(R (R Z7595 u28 28) u116 116),Z2228,Z2228⟩,(R u121 Z3056 121)⟩,⟨⟨Z387,(R (R Z5048 u14 14) u78 78),Z387,Z387⟩,⟨(R (R Z1603 u93 93) u96 96),Z6895,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2437,(R (R Z7761 u28 28) u116 116),Z2437,Z2437⟩,Z3449⟩,⟨⟨Z586,(R (R Z5310 u22 22) u86 86),Z586,Z586⟩,⟨(R (R u100 Z1867 100) u116 116),Z7166,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2632,Z3753⟩,⟨⟨Z864,Z5759,Z864,Z864⟩,⟨(R u71 Z2022 71),Z7412,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2858,(R (R Z4748 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4960 u14 14) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z6760 u108 108),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2252,Z7642,Z2252,Z2252⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5259 u22 22) u86 86),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1695 65),Z6985,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2458,Z7790,Z2458,Z2458⟩,Z3575⟩,⟨⟨Z705,Z5478,Z705,Z705⟩,⟨Z1905,Z7199,Z1905,Z1905⟩,Z2667,Z3795⟩,⟨⟨(R Z969 u67 67),Z5782,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u100 Z2069 100),Z7456,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2878,Z4808⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5014 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1377,(R Z6808 u28 28),Z1377,Z1377⟩,⟨Z2334,Z7700,Z2334,Z2334⟩,Z3335⟩,⟨⟨(R Z518 u3 3),(R (R Z5276 u22 22) u86 86),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u100 Z1741 100),Z7048,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2507,(R Z7835 u116 116),Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u71 Z745 71),Z5507,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1940,(R Z7250 u28 28),Z1940,Z1940⟩,Z2757,Z3858⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z5809,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z7490,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2940 57),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4890,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z5846,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7579,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z5035 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R Z6883 u116 116),Z1553,Z1553⟩,⟨Z2423,(R Z7734 u28 28),Z2423,Z2423⟩,Z3415⟩,⟨⟨Z555,(R (R Z5298 u22 22) u86 86),Z555,Z555⟩,⟨(R u100 Z1794 100),(R (R Z7133 u28 28) u108 108),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2586,Z3722⟩,⟨⟨(R u1 Z817 1),Z5737,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z7292 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2836,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4929 u14 14) u22 22) u78 78) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5872,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2234,Z7602,Z2234,Z2234⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z5052 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z6899 u116 116),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨Z2441,(R (R Z7768 u28 28) u116 116),Z2441,Z2441⟩,Z3472⟩,⟨⟨(R Z595 u108 108),Z5460,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1871,(R Z7172 u116 116),Z1871,Z1871⟩,Z2652,Z3759⟩,⟨⟨(R u20 Z919 20),Z5766,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2052 u36 36),(R Z7421 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2863,(R (R Z4774 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R (R Z5002 u14 14) u78 78),(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨Z1341,(R Z6783 u28 28),Z1341,Z1341⟩,⟨Z2261,(R Z7671 u116 116),Z2261,Z2261⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z470,(R (R Z5263 u22 22) u86 86),Z470,Z470⟩,⟨(R u65 Z1703 65),(R Z6992 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,(R Z7794 u116 116),Z2467,Z2467⟩,Z3613⟩,⟨⟨(R u7 Z714 7),Z5489,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1919 u69 69),(R Z7217 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u20 Z2673 20),Z3818⟩,⟨⟨(R u20 Z976 20),Z5793,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z2073 100),Z7469,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2888,Z4849⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5018 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z6816 u116 116),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z7704,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3352⟩,⟨⟨Z525,(R (R Z5280 u22 22) u86 86),Z525,Z525⟩,⟨(R u100 Z1750 100),(R Z7066 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),(R Z7842 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u71 Z751 71),Z5711,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1951,(R Z7254 u28 28),Z1951,Z1951⟩,(R (R Z2766 u118 118) u125 125),Z3862⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z5814,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u121 Z2126 121),(R Z7499 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57),Z4870⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4895,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1175 71),Z5855,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z7587,Z2194,Z2194⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5039 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1560 32),Z6887,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2428,(R (R Z7739 u28 28) u116 116),Z2428,Z2428⟩,Z3425⟩,⟨⟨Z564,(R (R Z5302 u22 22) u86 86),Z564,Z564⟩,⟨Z1805,(R Z7141 u108 108),Z1805,Z1805⟩,(R (R Z2610 u116 116) u122 122),Z3732⟩,⟨⟨(R u65 Z845 65),Z5743,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R (R Z7358 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2850,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4933 u14 14) u22 22) u78 78) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1276 121),Z6713,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u108 108),Z7615,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5211 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z6908,Z1659,Z1659⟩,⟨Z2448,(R Z7778 u108 108),Z2448,Z2448⟩,Z3503⟩,⟨⟨Z599,Z5468,Z599,Z599⟩,⟨(R Z1893 u5 5),Z7179,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2658,Z3775⟩,⟨⟨(R Z943 u3 3),Z5772,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u100 Z2057 100),Z7439,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2868,(R (R Z4779 u22 22) u86 86)⟩⟩,⟨⟨⟨Z286,(R (R Z5006 u14 14) u78 78),Z286,Z286⟩,⟨(R Z1364 u28 28),Z6793,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u36 36),(R Z7688 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u90 Z482 90),(R (R Z5267 u22 22) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1729,(R Z7005 u108 108),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z7822,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),Z5494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1923 u69 69),(R Z7238 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u20 Z2681 20),Z3827⟩,⟨⟨(R u20 Z983 20),Z5799,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2080,(R Z7475 u108 108),Z2080,Z2080⟩,(R Z2904 u64 64),Z4855⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5022 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z6836,Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z7717,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨Z538,(R (R Z5284 u22 22) u86 86),Z538,Z538⟩,⟨(R u100 Z1754 100),(R Z7080 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2544 121),(R (R Z7849 u108 108) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨(R u32 Z778 32),Z5715,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7260,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z2774 62),Z3868⟩,⟨⟨(R u7 Z1137 7),Z5821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,(R Z7520 u116 116),Z2141,Z2141⟩,(R u121 Z2957 121),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4899,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z5860,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨Z2210,(R Z7591 u28 28),Z2210,Z2210⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5043 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1598,(R Z6891 u28 28),Z1598,Z1598⟩,⟨Z2432,(R Z7753 u28 28),Z2432,Z2432⟩,Z3441⟩,⟨⟨Z577,(R (R Z5306 u22 22) u86 86),Z577,Z577⟩,⟨(R u100 Z1851 100),(R Z7156 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2619,Z3738⟩,⟨⟨(R u65 Z853 65),Z5754,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R Z7392 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854,(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4955 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6739,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2245,Z7626,Z2245,Z2245⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5219 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1674 1),(R Z6961 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2452,(R Z7783 u108 108),Z2452,Z2452⟩,Z3522⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5474,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1899,Z7195,Z1899,Z1899⟩,(R Z2662 u116 116),Z3782⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5777,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u100 Z2062 100),(R Z7448 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2874,Z4803⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z5010 u14 14) u78 78),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1372,(R Z6802 u108 108),Z1372,Z1372⟩,⟨Z2310,(R (R Z7695 u28 28) u116 116),Z2310,Z2310⟩,(R Z3263 u125 125)⟩,⟨⟨Z503,(R (R Z5272 u22 22) u86 86),Z503,Z503⟩,⟨(R Z1736 u36 36),(R (R Z7032 u108 108) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7829 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3635⟩,⟨⟨(R u71 Z736 71),Z5499,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,Z7245,Z1931,Z1931⟩,Z2726,Z3833⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5803,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z7484 u108 108) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z2927 u116 116) u118 118),Z4861⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5026 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1423 90),(R Z6843 u28 28),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2365 62),(R Z7723 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3380⟩,⟨⟨(R Z544 u67 67),(R (R Z5290 u22 22) u86 86),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1765,Z7098,Z1765,Z1765⟩,(R u121 Z2551 121),Z3691⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5721,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7274 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 Z2786 62),Z3876⟩,⟨⟨(R u7 Z1145 7),Z5829,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2154,(R (R Z7527 u28 28) u108 108),Z2154,Z2154⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31625 ok31625)
