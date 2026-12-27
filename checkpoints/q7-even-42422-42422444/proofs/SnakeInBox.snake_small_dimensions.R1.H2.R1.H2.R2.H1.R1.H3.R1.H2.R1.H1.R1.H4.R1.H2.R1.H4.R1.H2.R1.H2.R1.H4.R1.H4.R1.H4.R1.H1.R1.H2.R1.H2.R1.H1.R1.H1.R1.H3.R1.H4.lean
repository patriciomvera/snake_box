import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25612 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743943) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 9371999934020294885434) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 7453232285785140805654) (lf 7449747535) (lf 7449747535)) (lf 110621361578709332567834670)) (node (node (lf 3288604689) (lf 1053925883742339096) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1008922872817385556) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 792723700276658212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800679)) (node (node (lf 48930482233353) (lf 8486484150990983086120) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623145) (lf 891820486613844036) (lf 8120623145) (lf 8120623145)) (node (lf 105785658223678075989245982) (lf 999903577189843006) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326231)) (node (node (lf 1318945) (lf 8265096207105371308084) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 7010501415318493364236) (lf 15369674949) (lf 15369674949)) (lf 108203214782563297027211302) (lf 3391829))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 7453205266386399789082) (lf 16040714439) (lf 16040714439)) (lf 140203773485263)) (node (node (lf 5570256915) (lf 123155772080156) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849705) (lf 1144031961552978006) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106603545) (lf 7231979452087373643814) (lf 48934106603545) (lf 48934106603545)) (lf 1007675)) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 7010483398720960593928) (lf 12819325083) (lf 12819325083)) (lf 140202699579551) (lf 3178789)) (node (node (lf 725166411895472272) (lf 1144013269855305780) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5973270597) (lf 909804096448970764) (lf 5973270597) (lf 5973270597)) (lf 991335) (lf 3211615))) (node (node (node (lf 9887797121270329483274) (lf 112160387203096) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1417261) (lf 15301804132) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 909811793030365210) (lf 132505178579089) (lf 132505178579089)) (lf 16175186096)) (node (node (lf 14295670933) (lf 1080949680529866780) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 1035953266674679908) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 855777393594843178) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 15944730714125) (lf 8412670155297269645356) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 7231979435594699227144) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709957996704) (lf 3457325)) (node (node (lf 11611218085) (lf 8412679167994082541622) (lf 11611218085) (lf 11611218085)) (node (lf 5973352457) (lf 7305649324896429572116) (lf 5973352457) (lf 5973352457)) (lf 59930565173291) (lf 3359083))) (node (node (node (lf 81605370723245044590002182) (lf 954846691940007960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686309) (lf 8412724216084984234060) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 7453367399271520305184) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 963870386419859607) (lf 123156577386536) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7986405415) (lf 738667312957390860) (lf 7986405415) (lf 7986405415)) (node (lf 999919527894007962) (lf 999895880608448560) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (node (lf 9371806279240076607646) (lf 8781559980984648679432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7315693637) (lf 3473723)) (node (node (lf 100067236446375) (lf 123157785346106) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 7315742797) (lf 3449251)))) (node (node (node (node (lf 1351817) (lf 14227767303) (lf 1351817) (lf 1351817)) (node (lf 401449) (lf 126457528238156) (lf 401449) (lf 401449)) (node (lf 6375989319) (lf 792716003695263766) (lf 6375989319) (lf 6375989319)) (lf 132507192090855)) (node (node (lf 11879456909) (lf 8486258964412544385052) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1026937271326900308) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 855774095059959844) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 84122774184073) (lf 8486529186987256873000) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606745) (lf 5460866824533992112136) (lf 8120606745) (lf 8120606745)) (node (lf 123710025195679) (lf 8781541999571487998020) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 53328528777241) (lf 963869284357554228) (lf 53328528777241) (lf 53328528777241)) (node (lf 6912925767) (lf 747674509863337996) (lf 6912925767) (lf 6912925767)) (lf 1108016365720846534) (lf 3539285))) (node (node (node (lf 11342585993) (lf 98966247473176) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 139652339056726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 7453232287984164061210) (lf 62127843434573) (lf 62127843434573)) (lf 9372026984762366017742)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 1035947769116541018) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 7453376409769309945894) (lf 8120901719) (lf 8120901719)) (lf 69826438225983)) (node (node (lf 85232590957989897477251082) (lf 116559775957036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855786745484361882) (lf 6493992579054663139336) (lf 855786745484361882) (lf 855786745484361882)) (lf 9371954918371161129118) (lf 3162407)) (node (node (lf 1008894837687255184) (lf 117659958689846) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 663623) (lf 999876089399148556) (lf 663623) (lf 663623)) (lf 925797) (lf 3342687))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 15436021862) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360118928) (lf 999883785980543002) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 958563)) (node (node (lf 84022336846697872777953286) (lf 774711502937882664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 1080989262948466788) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844703002698) (lf 7453376411968333201450) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260675)) (node (node (lf 1279039888305586188) (lf 1008900882584829996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 855758701897170952) (lf 105015911309487) (lf 105015911309487)) (lf 6913040483) (lf 3260721)) (node (node (lf 15369314469) (lf 981884782378696758) (lf 15369314469) (lf 15369314469)) (node (lf 58829174317131) (lf 747678907909849108) (lf 58829174317131) (lf 58829174317131)) (lf 109412288176133265261609002) (lf 3244399))) (node (node (node (lf 1433759) (lf 9371909843336049639448) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 8855464088253328293964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 7674755349754201849888) (lf 46734814781461) (lf 46734814781461)) (lf 1859763)) (node (node (lf 13745439023113) (lf 131952670539816) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 936825696562053132) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 882809986475393086) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 7010429357724455305228) (lf 6644359235) (lf 6644359235)) (lf 15369781444) (lf 3211583)) (node (node (lf 26940786663461) (lf 131953878499386) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 999880487445659668) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194605) (lf 3391869)))) (node (node (node (node (lf 1613965) (lf 6862891440528599253016) (lf 1613965) (lf 1613965)) (node (lf 97318121824393) (lf 119860995244116) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448523) (lf 7453367393773962166294) (lf 14027448523) (lf 14027448523)) (lf 140203907735783)) (node (node (lf 14026940553) (lf 8043591149838238384156) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1144030862041350228) (lf 16040583343) (lf 16040583343)) (node (lf 999917328870719638) (lf 909817290588504100) (lf 999917328870719638) (lf 999917328870719638)) (lf 17114783927)) (node (node (lf 720660063086346376) (lf 8855473075661373751336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1405189058061467672) (lf 7010429355525432049672) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202833862863) (lf 936857580050448454) (lf 140202833862863) (lf 140202833862863)) (lf 3473693)) (node (node (lf 10625756950164884619280) (lf 9371972909123995729972) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 7453277316283856453644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108016365720617126) (lf 3490135))) (node (node (node (lf 106507) (lf 810731503863889944) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 125359358771296) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192781) (lf 7453277323980437848090) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762097385646)) (node (node (lf 10182836931263069331474) (lf 8634031075386093895708) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1080961229026295952) (lf 8486529217773582450784) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 8191264187117543702566) (lf 66526963769429) (lf 66526963769429)) (lf 140204310388959)) (node (node (lf 102265185861787) (lf 126455380754476) (lf 102265185861787) (lf 102265185861787)) (node (lf 1482925) (lf 6494001586253917896712) (lf 1482925) (lf 1482925)) (lf 53332690018337) (lf 3309863)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 581641) (lf 7453160227091591118868) (lf 581641) (lf 581641)) (lf 827433) (lf 3490145))) (node (node (node (lf 918828892453732493) (lf 131951596797976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59926672416781) (lf 139653681234026) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 7453232291282698944544) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 84023517546408279781031942) (lf 810740299956912168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170901) (lf 1144040757646000230) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825607806998102042) (lf 8191264189316566958122) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178761)) (node (node (lf 10805813389) (lf 1026915281094344748) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866527) (lf 882780299661443080) (lf 140200551866527) (lf 140200551866527)) (lf 15504023779) (lf 3506485)) (node (node (lf 88858040197222780681601030) (lf 1026920778652483638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 792714904183635988) (lf 129206509478091) (lf 129206509478091)) (lf 131407411765419) (lf 3408241))) (node (node (node (lf 1187857) (lf 9371927857734559154200) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1053954471044661324) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 1071944679627096096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 958565)) (node (node (lf 48929945346057) (lf 918826691014000680) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161174) (lf 84670650449946) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690001951) (lf 891817185730150462) (lf 53332690001951) (lf 53332690001951)) (lf 3195157)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 7453160222693544607756) (lf 55531042021443) (lf 55531042021443)) (lf 1892455) (lf 3350935)) (node (node (lf 3288670247) (lf 954865383637680186) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260804) (lf 7453178242589612261398) (lf 114362968260804) (lf 114362968260804)) (lf 1957999) (lf 3506557)))) (node (node (node (node (lf 882795696851353736) (lf 8264843990133075312664) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 792726454291169416) (lf 128657088397396) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 8781559988681230073878) (lf 13893198023) (lf 13893198023)) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 7822257242551085383708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 1026938370838528086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 1071946878650351652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991321)) (node (node (lf 87971199090824) (lf 1080956277599633448) (lf 87971199090824) (lf 87971199090824)) (node (lf 11585104751532957909034) (lf 7453160220494521352200) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245099679) (lf 999910174259609674) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 88521223381137) (lf 8855491096656953032756) (lf 88521223381137) (lf 88521223381137)) (node (lf 15436792007) (lf 855760900920426508) (lf 15436792007) (lf 15436792007)) (lf 843877) (lf 3473755))) (node (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 128654538801323) (lf 139653010145376) (lf 128654538801323) (lf 128654538801323)) (node (lf 132505178595533) (lf 855768597501820954) (lf 132505178595533) (lf 132505178595533)) (lf 7584210993)) (node (node (lf 12147957909) (lf 8855464061865049227292) (lf 12147957909) (lf 12147957909)) (node (lf 3959857203) (lf 1080987063925211232) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 792726998811541546) (lf 8120967257) (lf 8120967257)) (lf 140204243140798)) (node (node (lf 119859250970779) (lf 8412634126500250615852) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564735) (lf 7453250292487068925960) (lf 1564735) (lf 1564735)) (lf 1585320401054597152) (lf 3244331)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 729157) (lf 693635712381304852) (lf 729157) (lf 729157)) (lf 991273) (lf 3457381))) (node (node (node (lf 647185) (lf 918817894920978456) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 8486457149184428113996) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 792721501253402656) (lf 5704933395) (lf 5704933395)) (lf 811091)) (node (node (lf 118209782210711) (lf 112161460944936) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405351) (lf 909801899371872264) (lf 3691405351) (lf 3691405351)) (node (lf 122060489244874) (lf 7231979457584931782704) (lf 122060489244874) (lf 122060489244874)) (lf 3293449)) (node (node (lf 2214846487) (lf 1080958476622889004) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196298414) (lf 8191246156226359771144) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1876069) (lf 3277113)) (node (node (lf 100617059377319) (lf 1080963974181027894) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398221003) (lf 7453367392674450538516) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 129207784521898) (lf 3424627))) (node (node (node (lf 5435957261) (lf 8855464059666025971736) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8634040113371674230868) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 7453250307880231714852) (lf 117112082825364) (lf 117112082825364)) (lf 8523817079)) (node (node (lf 1677893641) (lf 954855488033030184) (lf 1677893641) (lf 1677893641)) (node (lf 3691421737) (lf 909831586185822270) (lf 3691421737) (lf 3691421737)) (node (lf 69825364451407) (lf 8191264200311683235902) (lf 69825364451407) (lf 69825364451407)) (lf 3211543)) (node (node (lf 12819095703) (lf 12080578612) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 693631314334793740) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 3457357)) (node (node (lf 335911) (lf 9371927876426256826426) (lf 335911) (lf 335911)) (node (lf 1695823) (lf 7453205264187376533526) (lf 1695823) (lf 1695823)) (lf 62129856897103) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11274616843) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 335909) (lf 1080966173204283450) (lf 335909) (lf 335909)) (node (lf 5302214727) (lf 7453250300183650320406) (lf 5302214727) (lf 5302214727)) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 1080947481506611224) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 9371954912317672259668) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 8781442902787499622436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800663)) (node (node (lf 5972959257) (lf 981877085797302312) (lf 5972959257) (lf 5972959257)) (node (lf 8120623129) (lf 107760394633284) (lf 8120623129) (lf 8120623129)) (node (lf 123710025195735) (lf 1071961172301512766) (lf 123710025195735) (lf 123710025195735)) (lf 3162395)) (node (node (lf 18144022470681) (lf 8412670159695316156468) (lf 18144022470681) (lf 18144022470681)) (node (lf 125358554316997) (lf 7453223273088327909388) (lf 125358554316997) (lf 125358554316997)) (lf 127008828350631) (lf 3424597))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 720660608680460314) (lf 16040845519) (lf 16040845519)) (lf 140203773485231)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 1008926171352268890) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288983) (lf 7453340380972290916390) (lf 6510288983) (lf 6510288983)) (lf 208915397509228)) (node (node (lf 32437673615379) (lf 8412535047308448284716) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550758555) (lf 7453205256490795139080) (lf 12550758555) (lf 12550758555)) (lf 9371954918371161194702) (lf 3195173)) (node (node (lf 1008894837821505688) (lf 102266795671606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 581701) (lf 8191264172823892541452) (lf 581701) (lf 581701)) (lf 8121016361) (lf 3244383))) (node (node (node (lf 9887797121271134789642) (lf 116558433779736) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 26941055131685) (lf 139653278580836) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 8191264180520473935898) (lf 132506252353681) (lf 132506252353681)) (lf 132507124760752)) (node (node (lf 954862087519273109) (lf 1144000075715772444) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 102266796671155) (lf 8855491123045232099428) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232909905995) (lf 8781505956480817807402) (lf 52232909905995) (lf 52232909905995)) (lf 3219847)) (node (node (lf 18143888187405) (lf 954857687056285740) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070832476190) (lf 7305766411889671651336) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123709957996704) (lf 3178801)) (node (node (lf 125905692598437) (lf 8486466144289054965814) (lf 125905692598437) (lf 125905692598437)) (node (lf 663561) (lf 7453223277486374420500) (lf 663561) (lf 663561)) (lf 59930564976683) (lf 3391851))) (node (node (node (lf 1302673) (lf 8043744270026546003992) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1008918474770874444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 882793493800976416) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 117659959279767) (lf 125355600674856) (lf 117659959279767) (lf 117659959279767)) (node (lf 30239992635415) (lf 792710508083281932) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 7305793463174249873470) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 6375596059) (lf 7822257255745224917044) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 936823495189987336) (lf 4765294659) (lf 4765294659)) (lf 6778560549) (lf 3506491)) (node (node (lf 126455515512999) (lf 125356808634426) (lf 126455515512999) (lf 126455515512999)) (node (lf 59928551710733) (lf 909808494495481876) (lf 59928551710733) (lf 59928551710733)) (lf 7315742765) (lf 3187075)))) (node (node (node (node (lf 1613961) (lf 14227767307) (lf 1613961) (lf 1613961)) (node (lf 3288670217) (lf 131955086458956) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 7453340372176197894166) (lf 7449731143) (lf 7449731143)) (lf 140203907735787)) (node (node (lf 14026940557) (lf 756690507358601244) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1035944470581657684) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 7453367401470543560740) (lf 135804653068487) (lf 135804653068487)) (lf 7986667575)) (node (node (lf 88520954929289) (lf 8855464068462118993960) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120508441) (lf 7453115184498247565320) (lf 8120508441) (lf 8120508441)) (node (lf 123710025162959) (lf 7674755369545411149892) (lf 123710025162959) (lf 123710025162959)) (lf 3293467)) (node (node (lf 53328528777233) (lf 8412724202890844700724) (lf 53328528777233) (lf 53328528777233)) (node (lf 47834057990211) (lf 7453250294686092181516) (lf 47834057990211) (lf 47834057990211)) (lf 1108016365720846502) (lf 3359063))) (node (node (node (lf 11342651529) (lf 7822230218754297856024) (lf 11342651529) (lf 11342651529)) (node (lf 90068884532267570048622602) (lf 125358956118106) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223439) (lf 747682206444732442) (lf 6510223439) (lf 6510223439)) (lf 9372026984762366017710)) (node (node (lf 46731190542357) (lf 10469965852) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 1053962167626055770) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973401625) (lf 891803991590617126) (lf 5973401625) (lf 5973401625)) (lf 14093884496544902529118)) (node (node (lf 85232590957988797898440714) (lf 117659287601196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532085) (lf 7453223270889304653832) (lf 1532085) (lf 1532085)) (lf 9371954918370892693662) (lf 3211559)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 1071933684510818316) (lf 5436399625) (lf 5436399625)) (lf 7584129065) (lf 3375457))) (node (node (node (lf 112711552868493) (lf 125354526933016) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964965) (lf 139653412798566) (lf 59926403964965) (lf 59926403964965)) (node (lf 8855446076609906966672) (lf 1071941381092212762) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958547)) (node (node (lf 84023517438318590189256710) (lf 98967321215016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 1144039658134372452) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844703002650) (lf 891806190613872682) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293443)) (node (node (lf 10805813403) (lf 8486529189186280128556) (lf 10805813403) (lf 10805813403)) (node (lf 105015911309471) (lf 7305793433487435923464) (lf 105015911309471) (lf 105015911309471)) (lf 7181475939) (lf 3309873)) (node (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 7453250299084138692628) (lf 58829979623499) (lf 58829979623499)) (lf 109412288176133265261412394) (lf 3285391))) (node (node (node (lf 1695903) (lf 8265123213309972791320) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1026932873280389196) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 909815091565248544) (lf 48933972254741) (lf 48933972254741)) (lf 1728691)) (node (node (lf 1677910037) (lf 11275272232) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 909811794976522266) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034719) (lf 8781532989073698357310) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 10805829787) (lf 117659824472116) (lf 10805829787) (lf 10805829787)) (node (lf 97322144410151951708749891) (lf 7231790286609372577804) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15369781412) (lf 3244351)) (node (node (lf 2751782949) (lf 12483231802) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 1071938082557329428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7315693645) (lf 3416479)))) (node (node (node (node (lf 1351829) (lf 85772107743256) (lf 1351829) (lf 1351829)) (node (lf 97318121808009) (lf 123159530176596) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 7674755344256643710998) (lf 14027448519) (lf 14027448519)) (lf 132507192058063)) (node (node (lf 11879587985) (lf 810733702887145500) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 981902374564741206) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 8191264186018032074788) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577781975)) (node (node (lf 87971199107220) (lf 1035920281325846568) (lf 87971199107220) (lf 87971199107220)) (node (lf 1531963) (lf 7453151213295266594824) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 999907975236354118) (lf 140202833862815) (lf 140202833862815)) (lf 3490077)) (node (node (lf 88521357631641) (lf 8634112153373526245428) (lf 88521357631641) (lf 88521357631641)) (node (lf 127008023109831) (lf 792710506137124876) (lf 127008023109831) (lf 127008023109831)) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 221195) (lf 100065759117336) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (node (lf 7584096337) (lf 792718202718519322) (lf 7584096337) (lf 7584096337)) (lf 9372022478413690945710)) (node (node (lf 10182981046451145187346) (lf 954848890963263516) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1080961228892078224) (lf 1026943868396666976) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901717) (lf 8781559997477323096102) (lf 8120901717) (lf 8120901717)) (lf 140203773386943)) (node (node (lf 119857371906203) (lf 131952938975276) (lf 119857371906203) (lf 119857371906203)) (node (lf 1482909) (lf 7010510420318724866056) (lf 1482909) (lf 1482909)) (lf 53332689952801) (lf 3326247)) (node (node (lf 29139809902627) (lf 128655075131446) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973352517) (lf 675621313871790100) (lf 5973352517) (lf 5973352517)) (lf 991345) (lf 3514795))) (node (node (node (lf 139275) (lf 10201530392) (lf 139275) (lf 139275)) (node (lf 11068532859376786292772) (lf 16107110512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 747685504979615776) (lf 5839167571) (lf 5839167571)) (lf 1007715)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148056213) (lf 1080992561483350122) (lf 12148056213) (lf 12148056213)) (node (lf 122610245066955) (lf 8781559999676346351658) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 720662262378037388) (lf 1035922480349102124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833775) (lf 7453376393276635529224) (lf 140200551833775) (lf 140200551833775)) (lf 15772459235) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 9371972910223507357750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 7231979442191768993812) (lf 129207314784459) (lf 129207314784459)) (lf 130857656139978) (lf 3457393))) (node (node (node (lf 1140957193) (lf 1008889887468552216) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1080976068808933452) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 6494001601647080685604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 958549)) (node (node (lf 5972893719) (lf 7896161319033439420456) (lf 5972893719) (lf 5972893719)) (node (lf 1107986125593821334) (lf 855777395541000234) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701903) (lf 8781541996272953114686) (lf 69825498701903) (lf 69825498701903)) (lf 3227925)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (node (lf 5704884293) (lf 675616915825278988) (lf 5704884293) (lf 5704884293)) (lf 6913024039) (lf 3547567)) (node (node (lf 26940786663433) (lf 963872582892437562) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 693636811892932630) (lf 114362968260748) (lf 114362968260748)) (lf 62129856929895) (lf 3539325)))) (node (node (node (node (lf 73735) (lf 8633778871607937433624) (lf 73735) (lf 73735)) (node (lf 92919873962120) (lf 131955623329876) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972619) (lf 999881586957287446) (lf 14966972619) (lf 14966972619)) (lf 140203773485287)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1035945570093285462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 7453250308979743342630) (lf 53332287348821) (lf 53332287348821)) (lf 1040507)) (node (node (lf 1269787) (lf 1144006672785539112) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 675614716802023432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 1071967769371279434) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 123705863938201) (lf 1053941276905127988) (lf 123705863938201) (lf 123705863938201)) (node (lf 126458200178887) (lf 7453376395475658784780) (lf 126458200178887) (lf 126458200178887)) (lf 6913040425) (lf 3490139))) (node (node (node (lf 42334217805837) (lf 7822257240352062128152) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064430763) (lf 126459138850916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132506252353743) (lf 8191210137324945391642) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510795824)) (node (node (lf 14295441557) (lf 1026906485001322524) (lf 14295441557) (lf 14295441557)) (node (lf 3959873587) (lf 1144037459111116896) (lf 3959873587) (lf 3959873587)) (node (lf 6510288921) (lf 7231979454286396899370) (lf 6510288921) (lf 6510288921)) (lf 140203706269886)) (node (node (lf 1286173) (lf 8633995055385167888428) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 7453277314084833198088) (lf 34638576148527) (lf 34638576148527)) (lf 123710025113761) (lf 3260715)) (node (node (lf 10773132750418941878306) (lf 8412634131997808754742) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5973254153) (lf 7010483405318030360596) (lf 5973254153) (lf 5973254153)) (lf 1925227) (lf 3506533))) (node (node (node (lf 385055) (lf 8043735262827291246616) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 954875279242330188) (lf 11879686315) (lf 11879686315)) (node (lf 6107619411) (lf 7231979448788838760480) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 100066162573463) (lf 116559507521576) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309031) (lf 909801899774525448) (lf 4228309031) (lf 4228309031)) (node (lf 122060489244826) (lf 7453340386469849055280) (lf 122060489244826) (lf 122060489244826)) (lf 3178765)) (node (node (lf 4228128799) (lf 1144008871808794668) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196298398) (lf 7674755336560062316552) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 7315693667) (lf 3359035)) (node (node (lf 127005338443943) (lf 1144014369366933558) (lf 127005338443943) (lf 127005338443943)) (node (lf 128657491853515) (lf 7453376399873705295892) (lf 128657491853515) (lf 128657491853515)) (lf 1071985919098699946) (lf 3473779))) (node (node (node (lf 2214731785) (lf 1026904285978066968) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 963886876543598676) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 765702102512386084) (lf 117112082825364) (lf 117112082825364)) (lf 8121147495)) (node (node (lf 48929945329673) (lf 8265105207707556298792) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421721) (lf 909831586588475454) (lf 3691421721) (lf 3691421721)) (node (lf 69825364451359) (lf 8781560010671462629438) (lf 69825364451359) (lf 69825364451359)) (lf 3227927)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 7010483400919983849484) (lf 125908377247941) (lf 125908377247941)) (lf 61029808365607) (lf 3490125)) (node (node (lf 2751782921) (lf 1026922977675739194) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 720658409657204758) (lf 5436465227) (lf 5436465227)) (lf 69826438324327) (lf 3441023))))) (node (node (node (node (node (lf 1155209) (lf 12080021515) (lf 1155209) (lf 1155209)) (node (lf 2751766537) (lf 1144016568390189114) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 765694405930991638) (lf 6375989323) (lf 6375989323)) (lf 110621361578709332567638062)) (node (node (lf 5436219409) (lf 1143997876692516888) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8486529211176512684116) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 7231979450987862016036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800631)) (node (node (lf 5972893705) (lf 8486511172588747358248) (lf 5972893705) (lf 5972893705)) (node (lf 3557105689) (lf 108859906261062) (lf 3557105689) (lf 3557105689)) (node (lf 123710025195727) (lf 7674737355146901635140) (lf 123710025195727) (lf 123710025195727)) (lf 3195163)) (node (node (lf 53328528793629) (lf 954862085102796852) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 738667310608580620) (lf 1630279) (lf 1630279)) (lf 131407143297191) (lf 3473749))) (node (node (node (lf 1677860873) (lf 774702706844860440) (lf 1677860873) (lf 1677860873)) (node (lf 58827831861283) (lf 128657222615126) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 7453223280784909303834) (lf 1712209) (lf 1712209)) (lf 140203773452495)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030833321) (lf 8486529214475047567450) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769431) (lf 7305793449980110340134) (lf 66526963769431) (lf 66526963769431)) (lf 2089087)) (node (node (lf 85231410240267290920763402) (lf 819749698234925100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 720650713075810312) (lf 105015911276699) (lf 105015911276699)) (lf 8265145767599913156766) (lf 3227941)) (node (node (lf 1008894837821505680) (lf 112162400469046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294601) (lf 8781559983183671934988) (lf 4765294601) (lf 4765294601)) (lf 843817) (lf 3277151))) (node (node (node (lf 13758505101) (lf 117657945423896) (lf 13758505101) (lf 13758505101)) (node (lf 26941055131661) (lf 128658296356966) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670284) (lf 8781559990880253329434) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507124760752)) (node (node (lf 1237015) (lf 94569274638376) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1053967665184194660) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 7453367404769078444074) (lf 52232909905947) (lf 52232909905947)) (lf 3227907)) (node (node (lf 1279039888305635348) (lf 963864886311043116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070564040734) (lf 7453340364479616499720) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15101198496) (lf 3211569)) (node (node (lf 12148088997) (lf 963870383869182006) (lf 12148088997) (lf 12148088997)) (node (lf 729097) (lf 738671708655091732) (lf 729097) (lf 729097)) (lf 61030076604459) (lf 3441003))) (node (node (node (lf 1433745) (lf 8265105198911463276568) (lf 1433745) (lf 1433745)) (node (lf 11879686285) (lf 8486529206778466173004) (lf 11879686285) (lf 11879686285)) (node (lf 119861130461395) (lf 7453376406470775062560) (lf 119861130461395) (lf 119861130461395)) (lf 2023603)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 909804098395127820) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 7453367415764194721854) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 4228112407) (lf 837768494790950964) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 999873890375893000) (lf 5033730115) (lf 5033730115)) (lf 107598678076771388835266596) (lf 3522875)) (node (node (lf 126456052433063) (lf 126456320278586) (lf 126456052433063) (lf 126456052433063)) (node (lf 12249124497688531386436) (lf 8781559987581718446100) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194661) (lf 3219847)))) (node (node (node (node (lf 1220749) (lf 983047) (lf 1220749) (lf 1220749)) (node (lf 335881) (lf 13691191372) (lf 335881) (lf 335881)) (node (lf 7449862223) (lf 855766398478565398) (lf 7449862223) (lf 7449862223)) (lf 132507192090831)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1053958869091172436) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 7453376408669798318116) (lf 122609976533143) (lf 122609976533143)) (lf 17114783975)) (node (node (lf 88520954912905) (lf 1026913082071089192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405152774043533336) (lf 630578720528236552) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 140202833862871) (lf 936856480538820676) (lf 140202833862871) (lf 140202833862871)) (lf 3375389)) (node (node (lf 10625473221738958618640) (lf 1008905280631341108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630151012419) (lf 765688908372852748) (lf 56630151012419) (lf 56630151012419)) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 8043591147639215128600) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 14630715482) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223437) (lf 7453250302382673575962) (lf 6510223437) (lf 6510223437)) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 139648446742556) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328744) (lf 1080983765390327898) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882073) (lf 8191246172719034187814) (lf 66526426882073) (lf 66526426882073)) (lf 14093884496544902529086)) (node (node (lf 85232590957989897410068490) (lf 123156845821996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532077) (lf 738665111585325064) (lf 1532077) (lf 1532077)) (lf 9371950412022486253726) (lf 3227943)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (node (lf 729159) (lf 5903633724897170210836) (lf 729159) (lf 729159)) (lf 991333) (lf 3408225))) (node (node (node (lf 13758603405) (lf 126454038577176) (lf 13758603405) (lf 13758603405)) (node (lf 59926403964941) (lf 131957099724906) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670224) (lf 7453223284083444187168) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1007735)) (node (node (lf 84023517546404981246148614) (lf 8486313014205142695976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363716796102272647188) (lf 1053968764695822438) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844702937114) (lf 7674755355251759988778) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3318163)) (node (node (lf 88521223348365) (lf 8634103141776224976940) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866551) (lf 7453367386077380771848) (lf 140200551866551) (lf 140200551866551)) (lf 7181492323) (lf 3375413)) (node (node (lf 15369412773) (lf 1008906380142968886) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 765693306419363860) (lf 58829979639883) (lf 58829979639883)) (lf 109412288167125515646877738) (lf 3309935))) (node (node (node (lf 1695919) (lf 8634058094784834912280) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1035940072535146572) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 8191264183819008819232) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 135255098540210)) (node (node (lf 2214797335) (lf 139649252048936) (lf 2214797335) (lf 2214797335)) (node (lf 855784546461073558) (lf 909811795379175450) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001999) (lf 7453376422963449479230) (lf 53332690001999) (lf 53332690001999)) (lf 3293455)) (node (node (lf 10805829783) (lf 119858847760436) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (lf 125909249589412) (lf 3277119)) (node (node (lf 22542605918217) (lf 139650460008506) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 6272586621870053474326) (lf 114912724082885) (lf 114912724082885)) (lf 7315693613) (lf 3441021)))) (node (node (node (node (lf 1613973) (lf 7822122132363240767512) (lf 1613973) (lf 1613973)) (node (lf 792726454291169416) (lf 125358553464916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 909809594007109654) (lf 14966989007) (lf 14966989007)) (lf 132507192058031)) (node (node (lf 14027071633) (lf 100066027552796) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 1008923972329013334) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 8781559996377811468324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16577781943)) (node (node (lf 84122707067016) (lf 9371981909726180720680) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576050203) (lf 666607517547266056) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 1071965570348023878) (lf 122610245099727) (lf 122610245099727)) (lf 3522845)) (node (node (lf 123705863954589) (lf 8855473082258443518004) (lf 123705863954589) (lf 123705863954589)) (node (lf 14362984647) (lf 7231979437793722482700) (lf 14362984647) (lf 14362984647)) (lf 7584145509) (lf 3391835))) (node (node (node (lf 352267) (lf 8412535036313332006936) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223377) (lf 7231979445490303877146) (lf 6510223377) (lf 6510223377)) (lf 1974385)) (node (node (lf 10182981059645284720658) (lf 963856090218020892) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466419) (lf 1035951067651424352) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 936839987864404006) (lf 5973385241) (lf 5973385241)) (lf 140204243271902)) (node (node (lf 981886983952629915) (lf 11543707692) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1417373) (lf 7453232278088559411208) (lf 1417373) (lf 1417373)) (lf 1585320401457315920) (lf 3162411)) (node (node (lf 29140078370853) (lf 131953610063926) (lf 29140078370853) (lf 29140078370853)) (node (lf 663621) (lf 7010456383720266088468) (lf 663621) (lf 663621)) (lf 8121098281) (lf 3539297))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 139654083887216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 7453250305681208459296) (lf 6107603027) (lf 6107603027)) (lf 1007699)) (node (node (lf 118208171548823) (lf 102265856147496) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517749035156) (lf 1144042956669255786) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245066907) (lf 999892582073565226) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 1302559) (lf 8855491092258906521644) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 7674737322161552801800) (lf 140200551833759) (lf 140200551833759)) (lf 15772475619) (lf 3178809)) (node (node (lf 88859811120685952419553286) (lf 8855473083357955145782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860593524939) (lf 7453340371076686266388) (lf 119860593524939) (lf 119860593524939)) (lf 130857656139946) (lf 3482023))) (node (node (node (lf 2214731789) (lf 9371954879332323426328) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1144026463994839116) (lf 3154468903) (lf 3154468903)) (node (lf 14295908548) (lf 7453232293481722200100) (lf 14295908548) (lf 14295908548)) (lf 958517)) (node (node (lf 18143619751945) (lf 8265096200508301541416) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220062870) (lf 909820591069544490) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909938767) (lf 7674755366246876266558) (lf 52232909938767) (lf 52232909938767)) (lf 3293461)) (node (node (lf 12819095707) (lf 128654940913716) (lf 12819095707) (lf 12819095707)) (node (lf 6778626117) (lf 7010456379322219577356) (lf 6778626117) (lf 6778626117)) (lf 7449927751) (lf 3457347)) (node (node (lf 3288670247) (lf 8634058113476532584506) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 8191048005539336503318) (lf 112713499443340) (lf 112713499443340)) (lf 69826572574827) (lf 3359103)))) (node (node (node (node (lf 188423) (lf 702645112806801432) (lf 188423) (lf 188423)) (node (lf 96768366002312) (lf 14228062292) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714443) (lf 1071939182068957206) (lf 16040714443) (lf 16040714443)) (lf 131407411994831)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 1053959968602800214) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973401685) (lf 7453277330577507614758) (lf 5973401685) (lf 5973401685)) (lf 1007723)) (node (node (lf 32437673631771) (lf 98967589650476) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104749883086422042) (lf 7453178234893030866952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612319) (lf 1071978764487606360) (lf 140202699612319) (lf 140202699612319)) (lf 3277089)) (node (node (lf 123705863938193) (lf 9371999930721760002100) (lf 123705863938193) (lf 123705863938193)) (node (lf 126458200178887) (lf 891789697939456012) (lf 126458200178887) (lf 126458200178887)) (lf 8121098343) (lf 3539291))) (node (node (node (lf 9887652997286160605194) (lf 8633913979596758794264) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 128655344107691) (lf 128658162139236) (lf 128655344107691) (lf 128655344107691)) (node (lf 132506252353741) (lf 7453367395972985421850) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 1035913684256079900) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 8634112179761805312100) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 7453340383171314171946) (lf 66526963769369) (lf 66526963769369)) (lf 3162371)) (node (node (lf 18143888236565) (lf 8855355984270085161004) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 792708307113869320) (lf 69823216705591) (lf 69823216705591)) (lf 15101313232) (lf 3309867)) (node (node (lf 10773348923201055662114) (lf 8412670160794827784246) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 565257) (lf 7453205263087864905748) (lf 565257) (lf 565257)) (lf 61030211084363) (lf 3539301))) (node (node (node (lf 647199) (lf 8265096191712208519192) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 963882478497087564) (lf 11611234469) (lf 11611234469)) (node (lf 6107586627) (lf 7453340377673756033056) (lf 6107586627) (lf 6107586627)) (lf 679987)) (node (node (lf 117658348617879) (lf 117659019165736) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309015) (lf 720652914045222924) (lf 4228309015) (lf 4228309015)) (node (lf 122060489179290) (lf 855780692129726512) (lf 122060489179290) (lf 122060489179290)) (lf 3195149)) (node (node (lf 6375612447) (lf 100067638165556) (lf 6375612447) (lf 6375612447)) (node (lf 1144019321196232862) (lf 909801897425715208) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 6778806341) (lf 3391803)) (node (node (lf 127005875314855) (lf 116560715481146) (lf 127005875314855) (lf 127005875314855)) (node (lf 128657491869899) (lf 891794095985967124) (lf 128657491869899) (lf 128657491869899)) (lf 7584194667) (lf 3506547))) (node (node (node (lf 3288473609) (lf 1035911485232824344) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 981901275053113428) (lf 7449600047) (lf 7449600047)) (node (lf 14295793812) (lf 7010555471708161441828) (lf 14295793812) (lf 14295793812)) (lf 8121147479)) (node (node (lf 5972893717) (lf 8486466136592473571368) (lf 5972893717) (lf 5972893717)) (node (lf 8120623157) (lf 104461457096766) (lf 8120623157) (lf 8120623157)) (node (lf 105784551419033653416149022) (lf 936853182003937342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277079)) (node (node (lf 14966841503) (lf 918833288083767348) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 7453205258689818394636) (lf 14295867589) (lf 14295867589)) (lf 56631493189671) (lf 3408207)) (node (node (lf 3288670245) (lf 1035930176930496570) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 7453223278585886048278) (lf 5436465223) (lf 5436465223)) (lf 69826438291535) (lf 3506559))))) (node (node (node (node (node (lf 1220745) (lf 12214255627) (lf 1220745) (lf 1220745)) (node (lf 3288670217) (lf 125358016593996) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 7453277321781414592534) (lf 7449731147) (lf 7449731147)) (lf 110621361574202983892762670)) (node (node (lf 10805715085) (lf 92369446043676) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 8855464092651374805076) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 7453340379872779288612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986798679)) (node (node (lf 88520954929301) (lf 1008898683561574440) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120606761) (lf 114357464399952) (lf 8120606761) (lf 8120606761)) (node (lf 140202833862875) (lf 891820484265033796) (lf 140202833862875) (lf 140202833862875)) (lf 3244315)) (node (node (lf 18143888220177) (lf 8412679166894570913844) (lf 18143888220177) (lf 18143888220177)) (node (lf 6912794691) (lf 7453232280287582666764) (lf 6912794691) (lf 6912794691)) (lf 135805189808295) (lf 3490133))) (node (node (node (lf 9740061028098951421958) (lf 6862999526919656341528) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90067113590792198824411146) (lf 14362280022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 738675007189975066) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 128653330300956) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 1026940569861783642) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348761) (lf 7453367402570055188518) (lf 53332287348761) (lf 53332287348761)) (lf 69826975227999)) (node (node (lf 85232590831888008332066826) (lf 837764096744439852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 6125057697579801018376) (lf 105015911211163) (lf 105015911211163)) (lf 9371954918371161194654) (lf 3309861)) (node (node (lf 1008894837821472912) (lf 116560447045686) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973352519) (lf 936825694213242892) (lf 5973352519) (lf 5973352519)) (lf 8121098341) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 119856968712216) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416811) (lf 131956831289446) (lf 59926672416811) (lf 59926672416811)) (node (lf 1008921229322190992) (lf 936833390794637338) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16174940336)) (node (node (lf 47832447000599) (lf 8486276985408123666472) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187621) (lf 9371999957110039068772) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 882798991359115306) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 981879284820557868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 7674701293364533772296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1859683) (lf 3244337)) (node (node (lf 125906229469349) (lf 9371909859828724056118) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 7453232284685629177876) (lf 1663051) (lf 1663051)) (lf 109412288176133265261609034) (lf 3457387))) (node (node (node (lf 1695889) (lf 963853891194765336) (lf 1695889) (lf 1695889)) (node (lf 11611185293) (lf 8634103159368411021388) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 891800693055733792) (lf 1744981) (lf 1744981)) (lf 1859795)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 909804098797781004) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 7674728344649111994430) (lf 53332690034767) (lf 53332690034767)) (lf 3211535)) (node (node (lf 6375596055) (lf 112162266251316) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1071931485487562760) (lf 5033746499) (lf 5033746499)) (lf 125909316706469) (lf 3162431)) (node (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 936830092259754004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194637) (lf 3375485)))) (node (node (node (node (lf 1351821) (lf 983051) (lf 1351821) (lf 1351821)) (node (lf 97318121824421) (lf 117661971955796) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465414) (lf 8191210135125922136086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192090799)) (node (node (lf 11879456905) (lf 98966515908636) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1080980466855444564) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 7674755351953225105444) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114783959)) (node (node (lf 720660063086346376) (lf 8634112146776456478760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308763640348606488) (lf 5534689829625983565832) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123710025162911) (lf 8781560015069509140550) (lf 123710025162911) (lf 123710025162911)) (lf 3440925)) (node (node (lf 87046200935750735069642768) (lf 1026919679140855860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687948871) (lf 7010555458514021908492) (lf 56630687948871) (lf 56630687948871)) (lf 1108012517094375590) (lf 3424599))) (node (node (node (lf 92369178460297) (lf 8633886957998994522136) (lf 92369178460297) (lf 92369178460297)) (node (lf 90068884532267569981440010) (lf 139652607492186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 765696604954247194) (lf 7583965261) (lf 7583965261)) (lf 9372026984762365821102)) (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1144034160576233562) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510288981) (lf 909818390100131878) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902398014)) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532061) (lf 8781388844198808289288) (lf 1532061) (lf 1532061)) (lf 1843297) (lf 3260711)) (node (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 7010438369321756573716) (lf 5973270537) (lf 5973270537)) (lf 8120999977) (lf 3440993))) (node (node (node (lf 13758734477) (lf 128653061865496) (lf 13758734477) (lf 13758734477)) (node (lf 26941055082509) (lf 15704457322) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 738678305724858400) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 974947)) (node (node (lf 84023517546408279848181766) (lf 8855247895680004816936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170917) (lf 1080990362460094566) (lf 12148170917) (lf 12148170917)) (node (lf 12765696388194831515674) (lf 909820589123387434) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3482023)) (node (node (lf 10805813397) (lf 8855464070661142249516) (lf 10805813397) (lf 10805813397)) (node (lf 140200551866543) (lf 7674728314962298044424) (lf 140200551866543) (lf 140200551866543)) (lf 6913024067) (lf 3424565)) (node (node (lf 1026919682631073957) (lf 8634103147273783115830) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410416455883) (lf 7453277320681902964756) (lf 120410416455883) (lf 120410416455883)) (lf 131407411962059) (lf 3342703))) (node (node (node (lf 113261375897744) (lf 981868289704280088) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288719399) (lf 8855491109851092566092) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 8781559994178788212768) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 991349)) (node (node (lf 1677910025) (lf 8486421100596199784488) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220161190) (lf 84670247796762) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 7674737351848366751806) (lf 69825498701911) (lf 69825498701911)) (lf 3178773)) (node (node (lf 12819112095) (lf 123157382692916) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 666609716570521612) (lf 46734412128323) (lf 46734412128323)) (lf 15369535652) (lf 3309887)) (node (node (lf 2751782949) (lf 8412670162993851039802) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 7010456384819777716246) (lf 114912724082829) (lf 114912724082829)) (lf 7315497005) (lf 3473789)))) (node (node (node (node (lf 1613989) (lf 7895909108658213191704) (lf 1613989) (lf 1613989)) (node (lf 96768366002340) (lf 126458065109076) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040730831) (lf 8191264178321450680342) (lf 16040730831) (lf 16040730831)) (lf 140203907735759)) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 8486529212276024311894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568553853078) (lf 999889283538681892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16577650871)) (node (node (lf 87971199107208) (lf 1053934679835361320) (lf 87971199107208) (lf 87971199107208)) (node (lf 32439015923739) (lf 7010438362724686807048) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699612375) (lf 936859779073704010) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 123705863954585) (lf 1035926878395613236) (lf 123705863954585) (lf 123705863954585)) (node (lf 15436726471) (lf 7453340366678639755276) (lf 15436726471) (lf 15436726471)) (lf 8121016421) (lf 3440987))) (node (node (node (lf 614411) (lf 819738703118647320) (lf 614411) (lf 614411)) (node (lf 102266259734699) (lf 15033368672) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709085573325) (lf 7453340374375221149722) (lf 123709085573325) (lf 123709085573325)) (lf 7584211025)) (node (node (lf 117108525703317) (lf 8486529180390187106332) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 1053965466160939104) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 7453277332776530870314) (lf 66526426865689) (lf 66526426865689)) (lf 140204243271870)) (node (node (lf 119859250954395) (lf 139649520484396) (lf 119859250954395) (lf 119859250954395)) (node (lf 102266662387868) (lf 747672310840082440) (lf 102266662387868) (lf 102266662387868)) (lf 1585320401457315872) (lf 3195179)) (node (node (lf 55528357437477) (lf 12214796342) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383241) (lf 7453178241490100633620) (lf 5436383241) (lf 5436383241)) (lf 925737) (lf 3424613))) (node (node (node (lf 385041) (lf 7822338305145354944536) (lf 385041) (lf 385041)) (node (lf 11068532859376786243596) (lf 17046683768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933443) (lf 765699903489130528) (lf 5704933443) (lf 5704933443)) (lf 1007667)) (node (node (lf 118209782161559) (lf 837761897721184296) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1144046255204139120) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1071950177185234986) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 2214846491) (lf 1053936878858616876) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 891787498916200456) (lf 860289795624386718) (lf 860289795624386718)) (lf 128658297356515) (lf 3227961)) (node (node (lf 88859811120685952352403462) (lf 1035927977907241014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128656686547147) (lf 855765298966937620) (lf 128656686547147) (lf 128656686547147)) (lf 130857655943338) (lf 3359091))) (node (node (node (lf 3288473613) (lf 8634103130781108699160) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8265105231896812109908) (lf 4228243499) (lf 4228243499)) (node (lf 14295908500) (lf 747687704002871332) (lf 14295908500) (lf 14295908500)) (lf 2023543)) (node (node (lf 2214797333) (lf 8486457129393218813992) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 909820591472197674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 909831584239665214) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)) (node (node (lf 14966579355) (lf 131953475846196) (lf 14966579355) (lf 14966579355)) (node (lf 6778691653) (lf 7453178237092054122508) (lf 6778691653) (lf 6778691653)) (lf 7449927719) (lf 3342663)) (node (node (lf 2751782921) (lf 981886981401952314) (lf 2751782921) (lf 2751782921)) (node (lf 114362968211596) (lf 7010483406417541988374) (lf 114362968211596) (lf 114362968211596)) (lf 69826572574823) (lf 3383707)))) (node (node (node (node (lf 319495) (lf 9371648634557661675544) (lf 319495) (lf 319495)) (node (lf 96768365985928) (lf 139652204838996) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966972615) (lf 7010483408616565243930) (lf 14966972615) (lf 14966972615)) (lf 131407411994799)) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1080981566367072342) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 792724799788285990) (lf 66526426882133) (lf 66526426882133)) (lf 1007707)) (node (node (lf 32437539397651) (lf 810742498980167724) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325099) (lf 693629115311538184) (lf 12819325099) (lf 12819325099)) (lf 140202699579599) (lf 3293473)) (node (node (lf 123705863905425) (lf 1080962874669400116) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436399685) (lf 7674755338759085572108) (lf 5436399685) (lf 5436399685)) (lf 925799) (lf 3162463))) (node (node (node (lf 9887797112474236461066) (lf 837753101628162072) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 128655344124075) (lf 131956697071716) (lf 128655344124075) (lf 128655344124075)) (node (lf 123709085556881) (lf 891797394520850458) (lf 123709085556881) (lf 123709085556881)) (lf 16175186128)) (node (node (lf 14295474325) (lf 1053928082765594652) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 8855473108646722584676) (lf 12550840499) (lf 12550840499)) (node (lf 8120901657) (lf 7674701312056231444522) (lf 8120901657) (lf 8120901657)) (lf 3187075)) (node (node (lf 18143888236557) (lf 918828890037256236) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 8781442887394336833544) (lf 69823216705583) (lf 69823216705583)) (lf 15101313184) (lf 3375405)) (node (node (lf 10773348927599102173218) (lf 954863184614424630) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 729169) (lf 720657310145576980) (lf 729169) (lf 729169)) (lf 61030211084331) (lf 3424615))) (node (node (node (lf 647215) (lf 8634031073187070640152) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 981896877006602316) (lf 11611234445) (lf 11611234445)) (node (lf 14430150867) (lf 855771896036704288) (lf 14430150867) (lf 14430150867)) (lf 111830139851395718072385586)) (node (node (lf 117659959230615) (lf 119858042454056) (lf 117659959230615) (lf 117659959230615)) (node (lf 3691307031) (lf 720652914447876108) (lf 3691307031) (lf 3691307031)) (node (lf 120410617757850) (lf 909823887658270768) (lf 120410617757850) (lf 120410617757850)) (lf 3244301)) (node (node (lf 2080595991) (lf 819754096281436212) (lf 2080595991) (lf 2080595991)) (node (lf 1144019320927797406) (lf 8191264170624869285896) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 59930162520101) (lf 3440955)) (node (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 8191246162823429537812) (lf 1679437) (lf 1679437)) (lf 7315742821) (lf 3252619))) (node (node (node (lf 5435957257) (lf 8855491081263790243864) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 8412724220483030745172) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 7453277329477995986980) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 2214797321) (lf 963862687287787560) (lf 2214797321) (lf 2214797321)) (node (lf 3691323417) (lf 1071961172771455038) (lf 3691323417) (lf 3691323417)) (node (lf 105785658228184424395685918) (lf 8781587032269226901566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293463)) (node (node (lf 8191210140627843104918) (lf 8043735278220454035508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 720652912099065868) (lf 15369609413) (lf 15369609413)) (lf 61029808136231) (lf 3375445)) (node (node (lf 26940786647049) (lf 1053944575440011322) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 738672808166719510) (lf 6376005711) (lf 6376005711)) (lf 69826438291503) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p25612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ddc12282291cb7396c39c470b84e2326c6148c01170e00d40b08315013e0914115873d0f4e1c2c09281411cc3001c5e34e5f8b3a0a6a72dc7df0e5a390a727c315045e1ce43ef872d003e09c47228e4383e236626fdc161003e0b946fd40e981d2393c61b4e1d99ea0f0467b4dbf803e009c1ce86d10ae21f8c6df4e138066396a074c0e9193a326c59a8c29180239140784da3806a08bc0d686fb801e31d2078c0f102c2006c1388dfb0df61f7c3b58e1881e303c4657476f89ea373c06884f90dfe1dbc1a344f589ee13d4709834681d3390c722827b1c3a2c746188bf100fa07cc0b28da301d200345db4e1d84f600cc0b08e1d062a06bc72ec22f0e6e1f943b48e189c3b32dc13d816118062ce40f98e1c9cb704b472cc709045d395e294852b1cab118c26f4df18c161aea384cdf10e11394604a84489c87390c72781611c8a394464e8c9b166a3004138820700fa03bc70c8e539c2a1dbe3d3876e9ca3058413d8e491ca22cec6038b9101de01cc6d14e5184f605847258c031672387603e8e1c9c9709ec00f81611c32392c6cc4e4983e23922727cca319b62d14605826f00fa07cc0778e4d82be0b7c6d14e4b8e5a1f7c3b54e4983ee2cea723ce4509ba26aa722c2db05ba3002721cc29186e2c746188bf104f607cc172807d01de05946d14e418fc61c0a6f6c0031bda1cc271fc1771c6936c604d8db09c7b05b40374ddb9bb608ba71dc28b0c651bae37580609c1f007c7074e39812e38de209806e9c6b025c20a806e9b8337040204e3382760682718c2751b3138be13f806e854f0a9c0374db380c236cc0654e2d85ce0d82715c28100dd38960b080331c4938a616d8d989c4f10542964e25813e0b946e74e23845e00040924e219ba61ce270fc6e500c138760778da29c27384c0304e1b803607b40134e19862a0d0270bcdd30e8d368e00d8e150f4e1cc40e880011b45385600d86d9004d384e375876d8f961db2708c2410555383e04f815f006a0c5417281251bf61c1e6da87068d8f000c03086c70d8138363d3873c9c1705e41774e09850a18ca703c1610066381a3bbc7710eed381e1a081251c0b1dbc3d3870a9b8337040304e038dce0182700c2850c7d37566ea818c9bff018c1554dfd9ba61b7a6fdc09f0191089e18a82269bf3116c27284ca9bef0a0c1ae4aa5954a0f2c5324df5806a089a6f9c7f90ebb1fac3ae4df18f961cea6f7c229116300f442fc73d0f4e1b8a131c08904c60aaa40dc81b015202b4458481b90be02bc40d4ded8f4e1b2a6f5c28103c11e563f587949bd31bb40304de78f221ecc3fe47818fd61e026b2c7351aca0a5a6f2c1d905dd1abe34184ef0d5d378e17e8a4e9bc30aec19e831a9bbf105c0374ddd8452376e03086c70e6d37663f187349baf1f7c3964dd58e36374e3ef86d49ba3007c0f980269b9f00740308db301a11d6e3fb875a9b9b1cdc6dc82989b971f9436e4d378cbe1a8c69b87d69b931abc3fac6a31a6e1fd26e3c035003e06bc0e982290e5637163f287369b87007c0e94dc18dca1f8c36d46e98dd201826dfc72903a706bc0e94dbd829a06826ddc03d052e1b746dcc7e50e8936de208806e8e971d2c0304db58fbe1bea6cbc0811b2d36ce37d87df0dd11d2e3758d6101911b36366874a9b63007416580eb061a03243aa86f78fc61bda35fc01d0d7d36be0138d9580c236543684dad8f961c226cfcd9f0e5136ae0af80c89b531f8c3944da78fca1c12363c7e50dcd1b0e0c680611b2a1c5a35fc09f00c21b9437386e90d7e1b0c36387170e0a1bec0c7812709ca032a6d2c6fd0f961cba6d1c0c9004e368637b8d9f8fc61b42378c7e50de1367616581ba9b371b3439847c38ff21fac3e1423b851208ea6ccc1af03a1365e14b80610e8636563f186e48fa70a340f146cf8d9e1f4a6c9c42507e1364620f852c86b7107c29e435986b601a41ac4d8f8c221ada6c6c1890a6d362e06b82f29b1304840a24d878cf235ea6c2c0950349360e34383890901360634286ae9aff14d43c087eb0f5935f622f80b708ed35ee34d86ae9af3128c1c48d148fb31f6432f470f8e1e1e0e3f087829aef1e6c3d987629aeb1dfc3c9c7f70f2535ce04982aa9ae3132c32f87970fc21f626b7c4810efe1e2e3fb878a8e9f1f843a74d6d851208da227c287047111162228067089d35ae339849d08a611b212ec25d046d35a620c83dc9acf359c5b183a916ad359e1df83ad16a935963f187429ac7107c0bd848d0a491d9e3f187669ac31f2c37e4d5f8d461edc3f087ec89231a4c2488d5d88320e5a6adc4190729356620d83dc9aaf02340b6810b0341355631f8647050a354e211806e8f3f1984333849283531f8c3cf41a38352018c0d14d51926a0cb44f54d4f882a11326a6c0690349352e04982ae9a9310641ea4497892e198c2484d47838e15ba293c49309221a4c6a145238a4e01ac2914d4582e214ec20a85289a87104c1cb4d4187da34fe20883d49a7b104c1ca4d3b8d3e0f2c2f084c91a731a8c3c98d378fee1f9a69ac28b0475172e34f85e10796172a699c69f0bde34c61298d2f8d461d043ea87ee9a5b19ac33181dd05e5134634f84f909a2101c3554d2b8d3e0f2c2674d298fee1fd2693c28703c9349634f84e508b61322691c5e707c9288625484b91441348651384a3146d347e217843314c5) (q (ReplayFast.packedGroup 6 0x7406640cf803a033a064c01d019100fe018803e8f9b10c469142cd8cea0b32239c67308e511c6339847088df19cc237422f806a08ba355c69b0d550c663508318899f1a7c26744cb8d3e132a18ec6a106390c6e350831a88db19cc23646ad8d361ab2115c035045504ae019812a8f971f843ec47bf8fc21efa3c7c7e10f1d1ede3f087b68f671fac3ed46c58fbe1b123abc7df0ead1c963ef87248de71f7c37947738fc6387a35ec7e30d791d963b987648ea71dcc3a947158ee61c523d8c7b30f611e6e3d9879a8f231ecc3c847878f661e1a3bdc7b30ef51c4e3d9871286d71f541b547c78faa1f1a3bcc7d50ef11ee63ea87b88d931fdc36447c18fee1f023b8c7710f9d1ea63b887a88f4f1e9c3e647278f4e1c9a3d2c7cb0f491d663e587588e3b1f2c38e46c18fca1b02391c7e50e451a8e3f986a28fbb1fc435147db8fd21a8a3ebc7e70d451df63f786a28eeb1fb4351465f8fba197a3a0c7db0cbd1b263eb865e881f1df4207436b8eea0daa001c6c900051b1636280028d831b0400146bd8d7a000a36ec07b00361b7239bc31502c209dc1a040f58036055c03e80f503e604f436e4735803e38c2394c09f003a36aa381c1570e6d1b5634f8df88d5f1a6c3574101829a043472e40e98522377a030c0e900c2328c66d8c37197a09bc01981af0daa31740408101172e09140f88d648203336c36a8c5d186e32f457d8af9000a2d1408086ec8dcb33941dd8cf6820307cc0408157035e00cc137801f013a03d409e8dd10da21f8c35e87030e521cd400181010e6d1b5665e81af186e00cc66d826f0ed22f5436a8b9700ee09140a08dee8dab30dc65e81af0066336c1378005168a01f470c80e51ba21b443f187350452090c1c5c00f190d074e05984571a6d040609381d31b3208a42a7845d062e1a241238d3680c303a460381010e8209c4030838b18522c745bb8c2d184207cc0188245035e08a43858e32871705841c5801f0daa2ce45c58c5500fa07cc09f80ff0dbb375401346d5806609c418a81af045e1b540f98e288dab09c45918e5916150e2e019827119362cd46288b87062a01f41c5406197ca30b45c58b390ed22f2c07c814119362ce40f9807d003e058401982711ba21b4436986d50fc61f943ef86e50dba1d1c030803f05360f7c1fc8635085239446664be584e200d45f28c29163a2ddc0d7807d03e609146b2cd6504512f9601a876904e2058418a8be5035e08bc39c87df1cd5368e589814116152f9601a8b87178e091404e814104561c24092476982da041c06d4101980e04043a0cc31193a17e665b8033062a09ec0d785f88e6f00cc04e813d0249040660380e9020230b464d8b3902c21cdc62a87410eab00345e5474180fa03d409e8dd51ba11cde64d81f300fa007c1388e1901ca0b6c6e886d10fc61ca40e8873183561cb60078c788dcf1f543a0410184e2301c0748e43020203941c386e7163a308403e81f302b6310416d8e670e621ca43d387e30e3e1d540c884b906211b9e0d7803504e20c542fcc22f0e721f7c7344387966a0f14657410182020e1c58e8c2105b603fc41944f3801e30921c3c387001a13ca1c3c271006a06bc18a822f0e6e1f9437387390fbe1cb43628161003e02746dc813d164601f40f9806103a6000c1fc8571070e0e5c63244f384e200d40d78315045e1cdc3f287690e8a1b9c39c87df0e5a058400f8b1300fa07cc03081d305360d0c1fc85710c6a17e43528be50c6201a406d4101806a09c459a8c2918a201f40b0831501b605ec65881010fca1cdc6d1410180361b9c38c876900c20d0c2798191020232ba736c0f5027a398e382818c9c8700d41388c0701d2390c0d78e6301ca39ac3ef8739045e0c5458e8e651b3e399a735c2711cd31cb4733c01f05b639246cc4e6580fa3742731c16d02a2397604381a09c8709c460380e9166a30a400d807d062a38640728207004e1b443f187351b4538660b680da980f301c6188c9d196e09ec01981af062a08bc39b87e50ed2058416d8e18980f03a41388c071c8630b401986fd18aa02040028b8b027e396e0048c7903d2093c6dd4e4384e200d40d786fd000a390c5bb8c21048a08a439b87e50e8a07c47194e5980ee091409f88b09c9f393c09f813d16d9393e5be8141177922c601a8315116208ba719c2711c65390e0d78035003e09c418a822f0e721f7c39682db1c8538a639c87df0e5a007c1388e289c67020414b473d84521cf43d386e31c6600f2725c2db1c95388e1228243170536e601a8161062a39640924c0784e2326c6148035062a1bf46288081000a2e1c1c5c245027e0e2a382c0350e3a1c643e587e50e761c14711470b9b721cda37ec16d0216036a1c5c8b1045503a6074838b1946336c61b8cbd181606bc04f815f006609bc00f86fd172e091411487390fbe1cb416f8e428dfb09bc00f82df03e2366439787cb0dfa032407586ed801a2f521c5c38b1862327465b8c070066058418a827b035e0b9472e438b84e200143858e4f185a300c5c5803302c2027c172838b0d97002463c438b80ee007c0d581e9049e074439887290f4e1f8c37686cb0dc61bfc3a18061000601040688299071610a423f8cc91a7a3332727c271006a06bc72d8e4f17e1396e0d78035003e09c41728e6305ca06bc01a801f04e20c5472d822e9cc7) (ReplayFast.packedGroup 6 0x1bec03081d300ca025403e81af04da1b6471182e1048a08a46e68e0d0dc610bc02046d982de09b46e886d105b306bc72441d399160e3c03e86fb035e09b403081d305b203940838e19048a3392170c10517410b660d7816f0e7a091e1e28ba083a7322c1c7807d0df606bc00f826d006a1b64072884f048e09145728ae716da027473286d10da6374c6d48dd90d7a1bc40e88dc3045e153c17082d903a615c41fc838d072e2e6a0e9c6e9023a074a718c48d0739213e07281af04da08a439c8dd31ba11b66030816f19160e3c37d81af0e7a213c16b87351b361b647188e64909f1bec0d7838f00c205bc39e8c8b1c62213a39ec07d04da00d4122873c9c6303e45b6484f80c205bc0d0832f06ae0a442eb884e99170e3c6458e311ca304146354e499b523764721c1d1180e08ba384c1250e1208ba718cc8b071e34840078c4c99170e3c030816f010e322c0728dbd01f201f45f28e29801e2f0a712c421072d322e0078d21192200441dd8c8a9ba301f40134d2180fa09b41218d20871f1bec1c78dd100ee2c2c0048b83037637e60038b6c9ba306bc01a8df91ba22c2a711c1af006a2e7c6e8c2450fd50e3e1c78dd08eab1d5439c4dd586b20d5c3478dc185221ad21c7c06102de0e3c07280050fde37021c7c6fb071e01dc6ea8b7d1616002403b81af04da388c5c182290e72375c0e882d71c3206ec3b48b6c9bab374437d8005001e3752710c60516c137560d7826d1656090c11487391bae074416b8e2116261da46ea4e2183762caa6f0cd951825371e34786b4871f1bec0d7826d00c2371c1c78b7d1646091411487391c1a375c37181d105ae38846f08d9517f205e406d4e2196fa393c01e438f835e007c13680351bf22c2c12287d9045215c439c8e0d1b6a375c37181d105ae387c3b48b1902be027c0658de908fe0e3c1fc839d16a5387e5858da3007937e60048df89c3336545b84e07828200f26fcc1af1bdf00d45f287eb048a2e0a6e3c00d1b8d37860848dc89bab365458c4dd1800a2c8a6e6c26d1b9a08a26e4cd9517f1371e0028dc1962606ec6ddc00f165536e62eb8a189b57357c2b24d999762365616f8d818e6a369439446fb84121bea6b2c7910cbd301e16b831306ad22c63c984e709911bee4588c510102301c0408be50df5348e0ab813d0db934860d68ce5845230c67108026980f2e1c09f824504da1f9a42fc1ad007a217c1144be5806a090c60348b184da22c45c3824500ee30c45f28007178e050401e86db1bb208a40d68cdb801231d2618cb8700ee09141368c31178e05043f34c31970e30c40098c74986301dc1228035180f06b43f54be5840e2cd2458c005166a081c0028b3500c205bc37d807d04da090c0d681bb04522f1c39c87ef1ba6039401345f98d1e143435a41bb84da090c07dc1ad059608a40dd80f18e4a1ce2030c06101e217e407d8c31196e22c45c84a218fea1aaa458ccdb035e1cc45e78277062a0b5c11787391bae07440038e488e63050417a40fb8bf203c407d8731185a32f45c58c5502c204fc0f888b1167203fc36e48b197163154616813f00ee00cc1378e5a90571f743d885348fef040c66740fb81e207c403080f10e6230b42fc8b8b05da01dc16b87ed167203ec6cd86d9004e1fce0828cce8ecf025422340fb997a2e2c59c826f05ae07440ea8001035631e43f8876700ee0584019826f003e03e407d8d951cc91fc60a0876780262f2a207c77b0fb903ee03b826f0fce09440b08af515ee03ec36886d30db239043b38dcb0d9a049c1a2803f0bfa15e420740fb81f6009a3f6c6cb00ee09bc0d5824f03a21cac6e5803d0276355a207c29b068a10a427c87b3081d1cc6078826f0bf2018416b81af0e622ddc12287ed04511cc60d7826f0e621fb639c8dd703e207423aacdd70e691cc61178229062a09145cb45f981e200143988cdb0bf230c2398c00501e201843f68c2d16721cc462a80f50ea91cc60f9826f05ae1fc40728e650da236a439881d08fe30bb416b873102da1fbc5e581f304de07446cd86d91cca03ee07d8cce8fdf053472e47ed81e2001403082d70fde2d140f987351b361b6400687ed17a91fbe16b8e49035e09bc39a872b1b36371436c822f062a2c740068bb70fdb03e473247378fe208ba1a0c1d51cbe0c4217ac09d0fc10bb6176866505e908ae235882a81e3018416b8c291946326c64e831504ee03c45c3824504561cec3b6873681e330a46518c9b04ee0c5464e806105ae001459a807d01e231443f6800d178d03c6614807d02c209dc18a80f101ca081c729834081e330a40788c0102da39743f7814d178d1fbe61480f1180205b43f78e5c8fe31cec3b683408fdf30a404e8277062a04ec703476f82d21dba3f6c1571cd913d60b484f48d7f058c35f47eb84da35923f4c27711611f9e0188dba8fcb00c46e047e38d363722248c49109251f8613b8db8844f00d411347df84f638923edca211a411f6613a8dc68fab1a846f047cf8d363602013c01b004d173634e85cc8b931a742e445c78d3a171a266c69f0999132634f84c88acb19c42b24125806604920e8c01f03a101060188040808700c4021422d806a08b2114c0350451049e0198126825b00cc096403d806200f21c8c021072104a6019812883af007c0eb41d5803e0752068c01d01a1032e00e80ca819b))) (q (q (ReplayFast.packedGroup 6 0x7c03083430bfa1c943b6805f15b22b6c5a28b23062a1f843f48705045e0284126818f0e7637146d68e030fae22c4094405f84ea217c3f6827510be002402f8c4c8edb00e409f8e4f000e2c8a2fec275035e00d400f83870fd62d1418a81610e621fa4707822f1626090458c87390e7637143b48dd70eda380c16b81d7068e1cd42fe81e716c21fce14282aa8fd709d442f87eb0fdb002464347eb835e1cc4004800717850e1e01c8275035e04ec0a08387168a368c18a822f0e7236d46fd8b1902da041c0d04387870e001c5ea438784ea06bc18a822f0e7236d46fd8d57000e2ec21a1c05b04ea06bc01a801f00c20d0c1c387250fd62d1459183151c1e1c141178b19031e1cec6e2852f1b5a380c09483f90982139c5af817b1ac601bc5a9828508162d823f5c005172e017c5be43878686016c0d78387168a2c2c3f08e0f013a2c64589816d020e36f21c3c34300b606bc1c38b970fc202746fc438782a21fb21a1c06100b609d40d78035003e0e1c3f987250fd62d1418a822f0e721cec6e28db50eda380c6fd83f9163201bc0bd8b5f07fe10345ad8b610c7a040435283428fe70e1c09d805b04ea06bc01a801f0fda2d1418a8161045e1ce46e28db51c0637ec1fc8e3d16311fb602d8275035e00145cb8315045e1ce46da8dfb1aae2dc21c3c13b00b60e1c3f584f516151fae00287df800e393a392c16102ae317227ac0051646003409e8b12870f0184142806904ea06bc01a801f034a0e1c29d84f5168a2d845af831502c210346ed44f580c20a1403481a50a7609d401a801f1aae0bb40028b97174a2e8c5b883151c8a391c20684f50fbd0e1e0308285006a0e1c3f58005168a1c945b04737862a058416d87368fd700d45cb8ba50e4b0c540b084011bb50e1e5ad8005173d016e02d83868e33079c37e470380da111a37ec26105551bee29d81a48dc305f41ab46dd8da2009a317c31504ee39046ec8203000208ba13cc21b0555080e18a81610249016e02d820319b5017e13b831500bd016e6148c9b00b631440028b8719b601d409f8157049200f40c6c6e10e3a0632131c28302fa38d2116c28304c506f60be84f281e306b411480f103790406318862f0aaa176202fc1571cc5016e0308c9b18521b740b78005170e016c085810d18022f1c02f805704de336a02fc141013e32bc141808f00be09e4659810118ea084c1588699122e06a6306806e82030924080405f90be336a02dc16f0506023c00481a1034e31d409d852f035a092402d805704521ce40058725194e158c0de405b849206b442f803d00b6017c13c86df0db632cc6da8dd9035208b4189835706ba0b5c35286b30e5232c460084ff08fe0372131c21304c51b7664d8c29194600145c38cdb035a1cc4730429b8ee21cca030c06105362b9c59d40e982f203a2214c48d1a790d066e587188537018464e829b03d6002463f429b80c232dc64e8275000a2e440038bcf001231fc137c24901f506ee0a0885e81eb0b2c05840618df603d403081bb03e31fcc59c41bb83761fdc62a41bb800a2e2c0f881bb18061fb416b86fc837703ac084c0071795018637d80f503e230b403081bb18aa055c0848b3904de2e2c09f86dc84df07c404081d284a30f04667410998aa30b40ab808103e209bc19c87eb19ca300c0bc8409027e063438d871f1bae1d5c3668341185a3154040826f03e21fac6728c0302ae04fc0c6871b0de61c646e58da7003e00cc38b87730e3e1b3414d829704a2042416b80da821304fc0848bcb199e0274381803f01661d84214846b0ef20f925cdc73d06311fae0ab80810dee1c5c0c6813f081300145c541bb81ea06ec03b807d171607560028b388377018437d80f503e230b413781bb1672393460187eb171607540b18cd1199e2ce4204841f17352f966678409875e33220eac1f11672009c36986f11b961b446d48e4104de3934601816f0066007c19c877317ca037406d840905ae07525f2c107199e2f2c04e8141024e049405880b3007e00f422a82c908d617bc18c87610ec61de43cd83e507fe1322204c57117ca33441ff8409199a350c6644be5891a15e466447eb81ea1bec61681bb0fd51fbe1b587408fd707c40e98b3889e70a446a94371883e38c2170c5530bb1074e019801f001a003c0088027179631e466286d3013a06ac16586f10e461b0405a8371037d06ee07a8c2d000a2e2c0038009179631e404e8141049e0406165803d01621bcc36f40f58df606bc07a824500ee00d40f887ea81eb1bec03080f516ee07c408082e103a603fc0dd42e181ca05bc3f78bb701f206ee0028b1c82031bec07a81f116ee04040408be509e5040607a8b7718421bec0f8806102022c7469084f2820305bc0808bb703e206ec27940f58df60b8407a8dbb048e2c2a6ddc1f1035e02040048dee81eb0b8437d80051b7603fc00680f49ba7107c1ca40f583e6348407a8e289ba3040c5ae4dbb810207c45f28dba9b9b346c2068d189b8336d4672c2df0e51217e124885e8e07027438180b119170ae418c46fb98521bec64d4b9b891a0e52573c3c519bd213e20984468e7b1d6c3eb41d383a63082383c4ed09ce032c38381268db30ffc5b086b316bd0e3e6e0835685c31bec0f881d38df606bc136838f00fa322c0e98b7d048a08a439c8dd31ca2009a0e9cc8b071e) (ReplayFast.packedGroup 6 0xa6e0fb829b02c6055c0aa828304ea06bc1c687e918da009c3688da91bb21cd46e1822f05ae15c418983610d6631bc2bf837118c90e2e20f839c86bf003c647429b83ee0a6c141838d0716018c13a835e871706bc13a8c3104520a0c01386d1071605e416c438b84ea090401386d11b52370c36b871d0da6372c00f80350ee638641c5813f031e00fc15784271bc218f46ca857718310e36141827502de0d7e16c86dc85370a6c0fb8283011209d400f803506be1b443b983f906d61bdc1c5800d1a4622c21c5ce4d17f10dae0bc806e86bf07dc013429b82de022414181fb0fd5017e02e805f00b630dc0fb82db0e6a366c70a422d8d1e143435c405f80ba016c030805f012e387413a81af062a08bc0fb8c3080bf017402d81f700bd06365c187311785048e0bd80da80bf017402d8275035e00d400f805f031a05843928af915f608b45cb80270da21b4c6d48dd91b961bc439a8dc3045e0b5c3448317023a048c3b4803f0d7a2f542a780b308ae0dbc3a0857906d508b60b08275035e00345ea809d004e1b443698dd90de208bc08e80f507150636030805b00ba017c13a81af006a007c0c68c31045e1a8418a831715f22e5c01386d10da61b5c6d487731b961bc438e87351b860fe416b8689045a2f543b48c5d027e00fc0c783df0a5e109c67a844b0c7a15dc67d422d9c8208b20c6c06100b6017402f818d0536317469186ec853709d40d78035003e05b40068bd5013a009c3688da90ee61af46e183f9071a01bc67682851b7e33ec246840d19f1063613a81af031908b604e81410d7a049c01f80b30a9e0e3422e836f0fdd017e13a81af00be302c0c6c315186208ba02fc2751c99017602d806100be063458e829b045a2fc40bc808f050609d40d7805d0556090411487391bae1cd416b832d06ad01761168bf10a6601740478179050609d40d782130c0230840ae8c4309e61cd46e182d70aee0d7c3598c448c0330946ab813b10be05445bb4533811e1afa116c22d053707ac2fe422d811e09d40d7829b02aa01740b38c43045a13ce141872b0e6637143b8822f04520c4c120835d055e1a9435986350c0a311214dc08f050609d401a801f053613cc61082df0e6a1cbc6cd8d610e3a37a4067818f09da310c0be87ea89e7023c141816f0fd50a6e0028b77053605bc39d8c208537023c299422d85be1cd20c6c283031a018c033808f0112024c04b8b0b16462d6c09f822d163207e40ab827505b21c1438b840107fa0ffc0c78b6116a62d7c297848d0d6614aa116c157050609d40d78035003e027c384831306ae0d7416b87291ac21bac20086d8831b07e40c6829b1646055c11686bf16310a6e0c68275045a2c640bc828308d613cc585885f16561c640c6870702c62d7c13a8283045a2c640bc82d90db613cc14d8635055e09043178e1e853709d43ef81a50eda1a943598b610aee180414d8dc28fbf14ec5ad83bf16b91c1e141818d045a2c640bc87ea8c5f05e4083814f829e0682279c28304ea003c0378b2b07f207ac382816316be13cc20f8b6116a615fc3ec8dc304821ccc15787710c6a180a235c179050609d409d81a1020e2c4c6d18b5d013a003c59581eb05960b6437780b508d600445a6422d83f236520c6c28304ea08b43838ae70fbe217c3f6818d02ae0024626418d84ea217c00481e7189a063431747ed80121fb46264ae78e0e09d43ef885f03f22b9a59dc5530ad12b9e0048d9517f91f7e01c87de8e0f0a0c13a816f0e0e042c6ab81a702761db442f8ae703ce0cd41554ae780120a0c03783f90a221c140b18c928e0f0a0c13a81af0e0e079c00382ab048208a439c8e0d1b6a1b8c70388b199ca2ec2383c16f050609d416c86db09ea217c0508bfd042618be1558241007913d609d8141034204346cc422d8c5e08b438384f50c5e1c1c5be87ed82ae1afa3d3c60b0bad1c1e0bc828304ea06bc01a801f00de0fe438381e71162055c6f48e0d1c2208a2383c179050601bc1fc82750d7e055c0b18c6d09e6098c20f8c6f18d231942bf8dc30e661dc431b86028d7f05e4299c2830fd508b61168e1909eb07ac0048b82845b1fa429984f50d7e08b43d346bf91620a0c13a80350fda05f457386bf013e1c1c0c78dc10e352b9e0f5822d192522c611687f783d631323f6c275006a007c03783f91b821ba23d3c1eb17f914ce3f4828304ea06bc01a801f09ea36545fc87eb02fa305c3f686e91bd21bac6eb8e0d0f4e1c7439a822f0452063c16b8313048214cc1ac82af1bc21a9431a863d0c0a30623f6c17d182e0a0c20683ff1832378431e8265055d1fae03783f90e091fa60ab815f17f118be141816f0c5e042c6ab8009034e00145c1876d03d601bc1fc85110e0a058c5d1476d865e0d72382c275035e00d400f86e91bd2375c7068e42814305bc1418275035e057c04f870906260d5c16b8d8101421ca2317c2830c5e00145b8462f84ea06bc0028e1919ca02860f386f905563714120822880bf016c13a81af006a007c030805f011e02240498097163a2d145918b0b0e4a2d6c18a813f0e0a08bc317818f1b8a1b6c7018427007d017e02d805f186e028458e473b828604a21a1cdd7068517f60048c24868707e439a40a184ea06bc0028b770012309412480a08253001c5db40a183d608a416d875480bf016c13a81af006a)) (q (ReplayFast.packedGroup 6 0x2c4c07e8b5c80ff00fc13a800900fe2edc058cc2503d609bc0028b7680ff01840008009007e024c03f800500be0a0c0b7876d066a352c31f861700dd01fe072807b8012024c002805f02de068202fc275045e075402d8b970376321a02dc1af03d60632021c15502de05c45a2804316bd015e5f080fd1a2d00fe000803f166a015c07f8c5080af0004072803f166a03bc600806101f22f1c0b68093029d010e1ff8042807f001c01f4043806a09dc18a8dda807f00045e3803f01ee314201fc061000203940048c75178e30a40d6808f000a2e1c1248731194605bc0d082cb066a0ccc48e400180c2016c0008057007e010c59c807b00fe01cc62a8ccd17160034616872d00be0a0c0b78e3917c9017e0f681ab1796027465e82cb05b60744395872f0de21d6405a830f0966333a021c03f0002010c62a80750811010e003805b000200fc0028b8b03f230b402a805700c22f2c0a08043050605bc365809d0356017c3778e411b52049460381d0808700fc6168bcb0002015c02d80431806355c0858009001631e46628ccf08fa0b2c199822a808732f41728dfb0dfe366c0e881ab0d9500fe000803f00e6010c5bb801118820eec61e40a185ca026c39a8da50191010e000803f00e6010c123405383ee074a021c00d000200fc02d8061008607dc141807f00f606bc029805700e2007c0508bbd18d202746e4817901d238e46378c650afe370c39586c106c6004463040a1850601fc0d7805702de0b643778721014202c471c80b301e903ee17486b481eb003c64683af192102ce141816f00ae0b6404e86ef004602cc09d80f4816705bc141805700e206840d2811506d610dc0958050816302741af82cb016a06fc1bb80111a1502860b7828317c238e45ed83a500222f62021c03f00b607dc000803f00ae016c0e980110dc900fe000805700b600fc58e800516ee07e4094826f0bf900fe000805b00c200fc0fc80430142001c0388b0b00ea2c8c0b7807916b60a0c0d78d9516321da408382d703421cd43b68dd70d4a0bd2050c00d00870a0c0d7805500ae02c40218b131b462c2c04e807900ea1c245ad8b23062605bc1ab835d05ae1a941a182f4808706bc029805500ae007c0218e4f00ba027438486a1062e07e4004805900ea2b945c1805f01f61bbc1258e411b521af409387351b861174344854f1a6d01665be826f1899010e14181af00b2015c038816f0086355c004876d0d4a0cd41978d4b05560d5c31a81e705ae1cd439587331b8a1dc4114860501422e941248c948143185c1b54043850606bc029805700e2007c14d81e70556090411487391c1a1bcc6da86e3116202741868141014202cc362804306de002c608430d99ca2dc214dc16f00ae01c470c84f501422ec4137800917f902c614181af00b2015402b8071000a2b6456d8b13013a0a6c0588b230e12020c18b8b5b03f2365458c817901d2098c71c8b6116be2d4c2bf8dc30fb21cac3998da70eee1dc409386030c0e13dc26285e90d4e0e441b48d3685eb016402b80710e721f241148241055e18d431e8e2085370a0c0b7800f165607ac16c8d950dde2c64235805e84a3355429e403f807e016c0d7800100ae001c126c737168901765de807516d900fe02d81af000201c402b803f00ba0014004822f03aa02743f081eb190d08be0e98bd5172e09bc64341d3835e074a02ecb4505ea2c4a01fc03f00ba393c00781d5027a1fda0eac1eb1785017601f81af070e01745858b9703d600240c6405d801e00140f58b2a807f00fc0d781d300b900fe0ea813b070e355c01f41d5835e2d140e9c31505b61d54117403f807e001470c412b848203ea058cb13027a2c8a02ecbd5027a317201fcb4516320b946c0400180b60184149805d15ee2bd40ea800103ee02c40958b8b004e1b4c6e5803d007e17bc0e981b11a61084e30b86b483a70174030805b03aa00040fb812b1716009c05886d31b9600f4120802303a6025c1288ccc83a70a0c13c40b181622f2c0fb8c2d027604ac5c5813f004e3154368809302de068437b810706e104ae0fb81d3185902c60fb8339185a0a4c04e80270da21b4c7208dcb0de2084c02f80b101660b241268b8b007a00fc2f782530e7e1d6c3c98319024a04ac0b184550991093661681f7004e1b4c378821300be1cb2109c1f70282074c5c5400183aa0174616805b00c232f413d81f705b6084c63c816115ea0a4c1268b8b004e1b443698e411b52372c0e880010fe200f40938d33007d093613d81f705b61cb4109c1ab1c36367c0e841d580ba016c0308b39049a0a6c1418b39011e30b40ea8b8b04260aac186836086e333946014361866a221a186c1410211084e1098c79021206ac165814100be1bd439381bf0ac6002c662424d80ba2ce402d824d053707ac365424d80ba32f40308b39011e016c126829b18f2084c37e429b85b609ec0d581d10e5e1d6418682cb0211093602e8cbd00b6018416d8c2d050a334c365816104f600cc00f81ab03a21cbc6cd8d611bd237ec200840d0816300c6668cd10852332202fc09d01e9017602d806100ba017c14d836116ee07dc5768aeb067209d40d780270da236a46ec8735045e08a415d831b049a1cf21b0c1f705360d8436e8155050609d416c436181120a0c36e8275006a007c6d487730e6a0fe416f836b17e1) (ReplayFast.packedGroup 6 0x2d36333847a968b15442b44b3989fa1ea43804b35865e04ca595c3ad07722d2a3a2c3bd078a341a372c6970dc91c8e391874496470f0c1e28d10963b15442b54b198cce198424a45918aa215b22c6c5910cc21632589c6790d552c2e1e985d28da3057c3684afb88a611b20f6c1e903da2cf257cc0ff01f203bc5d64af78d0e35946c14af588a6360c29a878b0f55033e6d080ce95db08fc196823895d70a3471646c382b61b0a093c09d0282049a573c6910d6d135626a8138825b131c09640d182be027c0684167803a059c6f4427584ea075a02dc3cf00b52b9604a853e95b710742e783d695b31df43e385c691631d8c3cd84ca8f331f1c3cc485f87ba0fca3fdc69f057604846b847f78c221fc634686b48fdf117c3f6c6970cd91fae23184d91aba126227ac16f09e911a632c84690ac909762a982e104ba174a3f4c3d307e91f862a982310ba91f7e2f7803b0f9b1df43bc83ea8f931a5c247440f881e1f323bbc5f30a9a171a063c223018e2fb23b9c6890a9a34da3b8c68d1b1d1dbe33982bb0edb0cf436c47278bc21c9a3b0c3670d8d1d66218882a8eab14cc29b474183720b3239fc65f0e771e1c23646ad8be21ab239bc6090c811cd62f883390d6d08ce11986a28e6709241218b8e8e632e041228c7c8e5f0f2c2e3472d87961322395c45508dd1ca622984a108dd1c5e19e87168e4f152c11183cb0b991c963a987888e33138c265471789c61f3a388c7c70ec11c362a8866c82ab05542e446f38fea1ab2367c6cf0c751b6635086d88de31bc4379470b97ae05045cc46f18de22eec0a08b7a8de71bcc60f47098bce1f72383c4e909951c1661c8c5f027e2e6237ec2d908d91bee286853e8deb182c32246f3976a050c5ba46f1827a04fc5b446ef82822dfa376c28703c51b9606b845f09261254371c41f072d1b7634d85e30bf61ecc3fc86c08db3178c1118b9a8daf1e543d685368da700d41368de88da3027c27946cb98b604fc61a46c18d021ab235fc0930d4f05bc037462f812605c4037460788420e6a302c27f04b208da301c54b0ac918063c187c48bfb108435a457f8b0a07922a7cdfd007914ce3d887dc89eb0a2403744f3803a36ca262c50d06b111ae34a866c889709b414b870b1be90c9e0ba832705120d5a159c03b07d603260648146855b0acc03282ac8853114c24d846e884f114c24d86af08de1e0c3fd440b88c6136a204c6670ad10ffe230847484bb0a2c12e43f989d214da1c8c46108ed0e36230847a870f11841bd847a86e3071c16a436f81ae0da634b849886c71a5c178436188be11e212acd2f04a90d7e3be87c70b990d1e33383438ad60d0600b8568862f117c23b430f857a0b52186c3d309bd0bd61bd856c85d310f42a242df8d2e035c17842db88de0b663c387dc857f154c2e942a787a6136214dc7130fb909363d6853484971a5c06b8492848f13a426642338e2a051a117c45504571e5c3c1846e83e30a241ae41eb8862179c1f340bf817e11ea0eac46109b1074e14f82a6837f186430b806f033a110c2a041bb8c3201ba0cec19d032a01ba0c7c2910c590636057814682ab1f1c3be41518eb61c320a7c2330ba905363cd84cc8257154c2b541298fae0ae43ad831c824b0ae418e405d80ba391416f8ca282131054221806e81f7115426740c98ef21c42059c08700dd02c618a834680f702c40af807a816302c45f78167187502c60b2816102d22fd203fc0950df501ee0b18161181d01862aa85d280bf0a1431e84170c5901767228c0a80b7145402cc46309b1015e0b9813080a7135409940438d1e1ada01fc03d0682063a017c2bf02610096231850309b1007e08c80da8003000400f81f1021203f4667401f8002007c0128053003e00fc000802f000e0492017c2750166002403880e5005e079c002805d008601d402c405380a6015c0038b1c80af017c029c03f04ea014c58e8bb7001202c2029c01f00e200fc00080e500c2015c029816d01f609d40648009000a08bc02d807f03a9015e00f800100f6015c03c80e500e204a45b680fd174104a60b68151034101ee00f80010252020c0768c1280bf007c038803f0002039403d805e8253007c01f800100a604a45fc80f318d504a603880e500be05bc0d0814d025203cc68b8079174104a6609807916e1017e00380c880a7014c5f180eb1829014e07e80f31761007e029801f000203fc7284053803e000402981051881014e0308001007e007c029809301ca017c03dc16f029d017e02f810519ed017e0fb807a80a7024c072812900be05b402980fb850606840d3876d0a760cd41978d4b06ae18f407d4129878603e45f0405f81de03e45d8405384ea014c07c8bd4803f000400f805f024b374459140b3964603dc589405f807e0004003805e80f709d40e9405f80be308407b8bb680bf002413a80051c9e010c42f8bc301ee3132021cb6d01ee2df200fc03f0002039403080930086017c0038b1d029e09d40d7801f006a05540b7816d02e22d1458c8b5f062a027c172876f1c25017e059805f176e03f4620405f81ca0024049807b00be0a0c0b7876d034e14ec19a832f1a960d5c31e80f58d221ad203fc0fd19ed017e002805e80870184049803f035e007c00080e500fe001c58e8b5b0086053a064c275035e093205ac50d0a7901fe000807f0167)))) (q (q (ReplayFast.packedGroup 6 0x3132126c24d0b03321c1ee42e389de1aaa126cc9d079e0934512861905c60d443fb8a1700de11042d286470552236a1a8c12f06a2136c33186b885c7093419682e314a225d2171cba50ce628942f8832f18ca1fdc1e3869d05c6160444e888d114a2254229868b0bc6153451c4581974a28942f88c650fee02bc2c085e30c021f1417e8a488f8b0adc34e86730a9a1a242e387c50f960bf43dfc453144d18064db89b113521534229849f0c01160649a82fd12410b8e5d28a250be231943fb83c70d3a19cc48e897312ba25ac2f1854d0d12114c1c4849d0b8e1f143c787bf0f9612141718580974b1a3c5be83210d7129466328ba494730adc5f085c68c0318042e346c9856e1a243644a258d761ad4331832109b5093664e8a25049a28744b4830711b628d60e48a2986fe15ba512c24d143a22fe2d68a14914f3804323424d865a327445f832f049a19cc1e388a7115a223434e85e30efa1f1c64d8c45114924de704864692571ec43c887870d06114c2778c02849b3274668824c8fcf0b04386c69505e509361268a37117e093438680af14ae0f1c3f3869b0ce6293c2f184af0d461f743be87530f0e1f1c2378c9b0cba292465182cc8fcf0cb449a470d92f2093619688bf0fce02bc49b892b049a28d42f184b31451093625882fd1452178c4d982c10e1a356c1268a2494531a6c33986a30fba1d4c3c3846f08e619741b68c79059924ae49684b105fa2484160870d1ab624ac126c4ef0852344c3c083a9049924de3398a51126e28e434e85e30fba0bf43c389b908520b043868a288fcf0cb464e88bf0ce60f1c3f3897b123a25d42f1877d0f8e326c4b98c458aa20dfc2b4470d88c61f2434b870d1ab92ef603481a08dfb19cc37e47298ce61ca43ee48bf99a62ef419688bf065e32c42ef869d0ce6223c44681b90efa1ee46228602917f0cbc45f44f3813613ca669cbbd0b5a32c619788a2977b2ef452785ad14791ca63c38728977b1a741968c9d19a619cc1e38cb11482177c56c87750be21edc3c18bbd015e339267ac43d0a812ef60dc8bbc99db0ddc2384ce586ee11cc257863f087a252266dc11b06720ca2658ccd3196216b45da4cb18b5a0b041e3832d193a334c668869d015e19cc521892f1462178c3ba877d060e0c243c187c711c6212c2148c9b144632c451d4cd392e216b44bc4cd1887a14f2664c66b0651331621e863e997b0aa465bc2a100dd32c606b81dd0d2e0bca653c5ad1305328e0d88b1c9273177c49c4c9d990e0f5a64dc54d0bf6171a64ac0970555324e356863e96bf1edc5af4c8f883a01ba646c695171d299e53385ed0bd624ea533c94d0bde299a49cc5e30bc224e2643c411083a18fa1f4c03b0fba1dec1f44c7f943a2e6c4b447bd8f761ef43a9878718eb31d41664c7d91562fbe5f7888e98f306c42b74c758cba11c2637c5e10bbe29aa636c3011195236618388d8980310446004c6988220f5a632c34d18c31a4435c4c5d854a191a16cc2d908e5316e349858898ab13bc3aa4c5188320f5a626c41d0c6531161bb88a29887116c69b4ad98d3a152c2ef8ad8987b16e42d089089877104429e4c378d0613dc3f14c3587ba10441fb4bbb9776228a05fc37d017d30c63378671131d30b66bb831c98530f7403580da984b05d41ae4c21860e23b25cdc2fd134d26ae17e89aa8c9311cc23682cb08d1064e0c9806e847f0a2c11f435f86be192432585cd0f32133a1afc7d706be1e4c5cd4c1f81ae125a60cc667182f19842474c1382e604ca300c60108dd304614d8148981f070c2b74c0b8d0217dc35542b1812e0ac2603c34b05e126562fa85fb1329300e2368481073e14d2600c41d0c892ff6071811697f3096c3224bf586ee35aa5f8c3950b252fbe17e889497db0dfc5f2c1cb0ad92f863e587c497b719bc339898497b317dc3604bd582d606825e7c16b00dd2f2e1bf83f695631684558435f8d3a0d7a5e3c5dd15912f0e47183071481239e18388e6977b0ddc3014bbb8312212a5dbca41176b0bf44d74bb1851619025d6c287047d22e62ee85df117104a63508128846719cc0578232974b293c5d1c2fd1365267656985e515891f9e34d869d133900fe03a803e803f05ec00f473380ee1f9a398c7330e610ace2f782b2816309dc05840a182ca02825afc5df16bd1d161d88744825b058c09646bf85061afa113c277044d2da60bb8b688c07177c3014aeb82f22baa3bbc5dd0eed15fe147857e80ff05c403f404180e6010226ac17709a9014e0bb8052973f0a1c11b4b9b8cb2133a5cbc423051601ba5c8c6750d421df25c7c2c105dd1ca60568728971719a42c74b878cd60bca5c1c20f1bd52e06045805084eb06bc13a4b7d8a2e102a5afc3790c051c2e3858c388ddf2d7c3778c2295f32be458d80eb16292c3e343867d0d062b42079caf901e603f45874b7b8b52167c2d98ac09647359c1d88b22884f02bc2134b778d2e123417944898b6e16cc486427b891236420e8c1ab04f607425bac46109b52dc60bb81308c5701e420087e48a9f01cc2a7802681eb0d7407a835685d716342c482eb0d26038a314c62900da18aa391c1fd1b3a1c8c14b44a78942129c2568a8096db115423645338a6614e25b4c4d7026513ce0ac808109e51b4e6fa8e0d0da52d86232866c96bf050c09e8b7896b71a5c17b4b538ad2) (q (ReplayFast.packedGroup 6 0x39a67348e9b963a005c5a24e69866639a26fcc6d91539234e6fc88d3060620826fcc30b1bf13a0e24e8a269cd33a6c7348e829d43183c2ea42538446094a728c4b31ca13a7e281840a9d3b02dc1c84e9b949216944754a018d421a7450049f98d3e1a844fc4e998c12175265cc6af13112e165cf8e92849f093c65c8b9304923202127cb850486093c5c64b85970a091463d4e959d2a346274bc6a9192d3a5668d86a919ed37463318dd09d27163467c8d5a922b16e42d089148fdb118c3f64e8d80da3a3213fc27f050a1752748c27f046d37ee0318dfa9d1f05cc06e4dff80d237fa155c28305551fce73687f29d1b019c15543418cd20d02745c5530685266e4cd891e9d130bcc72ec2ef02f20372718c0631c612f6e33a8bda9c932c3c7244e0581ae386c3e983629b2b3974465cd9510520c2c4654203852218ca058c09d040638140584e8799ae1aa466a4e759cea256a742c3a316ad34ae6ec84de97c334ac5f08a7c89e700dc20384f280bb0f2c02e4e838b72232a00fc01f021d3a0615c86d89acb12e46b24e7f88da114c73ec96b1cf70c1c46e4e799ae225a273bc06500c60d7216cc67305b1266e4b28223133539d656a8223140939ce2ec860f046d39c673686449cdf05ec08b4e6d80ca019c3194e6b882a111a6e0c28f03c536b64f5833d136d36462778a92950336b46c884bb150112b62f08dc0891f12b42474c2192f6308452b487190e228da734c3071cbf16844724a839cbe12cc5414e6781ae0e5c24b4e6581ae0bb2731c66b05dd398642a8a57061225ea094c675025136866d08a1d095e28da6d0c4b31b41397e54884af1575150e0cd85429b33295c2598a1e90e339646cc486b94ae21962d08a4a90c7218c43584f710c921a643884e510d139764bc88eb060a214a17fc9b711d60bfc4294e5b81b20da272cca2d09d228da71ac20d041207e459841a78cf238d20ccc06700d6069a0c9c1990325394e0b7835c827304e40a94d99941a28b45b68a1c9b2b0c246ca4a0f885a283a636c50f01b2126217cc84505f1283e1b984af1a190be617c8978908b366463644ad895a127c25684b7108912b650784ad1085123e2478a270942214a53cc4b3095229e2728c4a9141d393e2598a109b0311546bf4cf98d26162a247ca7b09562182091c4950246123a64dccf919363602726c43b0a5939263408a9a932f254c0dc89969c8f087400482169c8b16645674c938cf21fe46494e438a1a1fda720c9590372267a6bfcd7f0fad38d63418685138938c6033852c9c5b0d3c30c86b6837f06fc35a4d2b88aa116c53d4437887e10dc03747998f3234aa714cbb512e132363388c8c9c47199c5704e219bce120a70fc65d09950bee17d89789c3b0e8c24049b992f60bf44dc4e1b8d2e362a70cc5ed0bbe255a4d5c9ab12d9385630887f70c82098c31f4e138a3e1ad2369c26d0da538460dc894494cf19c434e8a668cbf1a2c15b865e9c1f1ee43014e0d8dd61e9427e4e09856e1a2c3e54e0789c61f8a4a7c651099514ce2188532929b25342ee85e30bbe253a431c4e909de218a701c54b0b9137a63cc85c696bf37a46dd43e587960f92533cb5f0ee924e649c8a668a53124c24a841f0a51380614781e09bfb1a2c2414dfb80d6111a6fcc301106537d634686b69b270f1c6c94def88360f626bfc79309952db61b9842d095e35fc5b64de98f2e1e0c5b64de186e61bf26edc69b0d3a2b526ecc41b07ad375e1b98d6a9ba3118c5704dc98d3a1eca6e1c6650d6d370622a83cb095e0dcc216846d07ca36fe3bc87849b7b0ed429a4dbb88aa132a5adc0d716b511ae2a8846a8e0f115438348f78b4223da6d9c1c90add36b625a8d9098db31b44ae48f78b7223da6d4c04d1795368e026837f18692a0e25c8a829b4312e45094981897212cc4c04d9f9b320be64db82f911d5366618382fd11a503ce0798af89b2b0c1c4104d9190e612bc4304d8185f620a26b8c30711b529de53b84af097235c2253ca77095e12e443084a714f529de53b84b31b0129de53b84a91501363e1ca858c9b03127454a4d71894629ea6b3c5b30b3e265a467c5b30b72233a6b2c4bf095221926b1c0670a490bee67c82fb136d2aae34f869d15550bee17d8852986b30d41fa4d5384fe08e269ec06d0a4924f63358663069a0bc249dc93b0bc2178c2ee893c94df29bc2f185dd12b134ce69985e10bc624fa699c9570bde29c24d6ca3705fa26b2570c58f0b1610841ca491d8d3e24721f3c43100760f9a537cad30bd2255a4aac03b15c124ee49d8a6f0bde2552698c1890ea924ee2f385e91275348e240878f0f2d2b0e2d985ad1585253669185e90bca2532691cac30bda2552690c6330c85345e22d84c8991b06e46464937926e18fa685c2810c8133ee27b84e9152933e617e8309106532c621685348b0332c42c043ad877e0ee41d68d04991b1dd43a787b7059a32342b24ce58612212a669c6930cd91f162ef87c499630934651c461193b11d400a839099370c0c4ae4c8d86da028c23d4c8788c2005c63cc01308f531362f189428f870b0419447bb99361f0c490473b8e761eea601c45517c3114c5494ba585fa26c2528c5470ad128e62ae8d36944b17ac1bc86fc924317ec34086aa923b115437e48a783ba323244ec2c91a6d22362d68a2a8f8b178c4974601914e) (ReplayFast.packedGroup 6 0xa6279cc45f1dd50fa62f783e884ab17bc01d82548a5705f42954f3787a617626c0c69f0ce6360279ac6690cc20bba799c1c316391a9e14886a6906720cc42a833d10713cc6142863d055d18c63148631083a17625b7c5530ad9161e04b8b6e873b0a3c2c281e5073a0b5c23f80d08b07160c2c3866c9bbf16141cb444f865a113c1944da58d6a19842e946e9880209f43744b6f850a377a584c5a11099075e0eb8b0896d7024c71e41d796de0ee45b541af835e0b940eb8da501a13cbe047806e9e5b0cb411f4f2b806a09dc3744b0996de0f145844f2982f603726f5c2111bd5134e20d84d29e4f034c1784b6b80162daa792c3ed18d13c8e0f482430fb13c8615486471e3f024410f4a8195022d441d58d0c95030e7c1d28b6293eb1a744fa485d950212cc25f84b910b9210642089670612283278eca1f13da28bc38788ac9e370aec36c4e95935e0cf44f14b319b5a295a496ca1d115602bc4bc4929925224b4258893481ab035408a49f58d3e1a844fa474b81361d2a594c51104252c9e37c8dc5044d09361eb8dd907b601ac1268e9490431824760422b832e14fa0e7c341039d07d60fa882083f7115411584c883eb23840c4888683df07bc0fd81f503de07ec59441ef840208140f78b3083eb07d45934f1984fe3c5e30786409e2b0ed46884cd388be334a38cc45b0e311bbe22a80ab08dd16be37785ae9bd30f2c2f08de909912b663388ad89e27199433485889e23077410e4c7380760faa0fdc1fb04160814639476188061d8208fc45b0995047608e811f0d8d2e2e3328b8a9e1f07742c7866905dd3c366ae8d4307e52d360ee82a5042d0bd61bd8b4d05e92f961c08be49b8f145c6e34f0b8b26356c2e94f098b5a28fa4c3c5ad130d39ee73d8a26819b026c0664f07832e143c29f4f058a3e084a434c44310d13c0e45980ad11253c0630c86409dff0a840ec821c9dfb2bac31f48758c2a1902434c19f0a89218e431886910e93bee15c822306391bce342869b067a1bca77cc5550ba93bde2aa861b0ba93bd61aa80dc89a7134c1ee47ef85de0bcc0bc87ef01b93bce1a688a69de31184777c4df16e32dc426c4eed838615aa775c37b08e92bae2118aea9dd31a3c29086b89db71a3430d858a9c43118c1ea46eb803601f413686ea9c2f3b6c0ff8e169af71a0c7108d7a9dcf0c542e289e69dcb117c1254ee3862e3a6600a84749adf2bec2298d6e9cc70cf415d83188e5b116c3964d0f8aaa3a62659c43d07e132a6304806095cb0a2c5b34a4b8cc6398a4a7ca4b13ca0cf44d8490988260e6a2dac4e91a521e4c4a786aa86bf1a741af457995ca14f22bbc6730f6515d62bb8ca90aea32ca2bbc5790aee343a2d7cb6f177204fc5df45a39dc2168c2d7890b0b3a24222d7c5970b4e24422d1c5a30b5e16d455f4ee19dc224342d489189dc316dc2d88ac89dbf1c743a440cb813e032a76ec0271c2f385c14b4edb83fe009a76cc06300d61122225c2bb063503860bd80e0850f06b4121844a83c30a1c0f0441988320e72206c40d080214d22afc5c10abd3b5e28384da987705e407045058a0a30ec26c4ed5934a0bf44b34ed381ae045a768c1c716393b3e0e38ecd9a8e3b2e00a82d49d93199c69584da9d8f106c1ea4ec58cd619942494a5188a62942761c69b0de53b062aa858a889b0fdc22683d107e93afe14782168c6f1eb43fc85350c6e1aaa02cc51700b13af65628ebb8bd629c275cc16b012a36da75bc16b0261000e1b280029d6b0a1c0374eb388220fbc1ea4eb18aa61752757c60b0c813ab60e1856c9d57182c2ea455f8abe03c20a7c555029d103e2f3840e9d2b04c426d4e8782421b52742c2b906353a0e05784729cd319a433082f29ca3182c15f4e158f022bea6f6c5851b8107460d58ded03a1380e2ef8e028ba3174411f49f98d3627e2500c69b140130c633a8c308ee71a743b9474b803a1d2a13cc28504f11b4601986d0993714342a04c7b8d1a189c35b4c5b9c2a1dc25b3c0951bbd06ee30b81ba8e1f1154055846f0e1e3622575c2850c5d2b86283854094a31dd43c1846f0dfa0b241b68a511a6d2b6e2ea8b9f0b2502c67348a35016126b63a28e8516a121ae6ae8d4307e10ec6184897285f7035c125866b06c509be1c9861318b50666147864081630cd47348ea90161054e34a81dd15c102c67348e970161052e7288e83143904ee4d6896e8273326c17d40b19cd207246d980110016005410f81531cd207246d9800b043e086c14081e505ae0aa42b58553089e19a400a8011068e079c09d832f0272039456d8119022a0e6453b819315d63aac31e8e6b0822052c058886b1d2a0664743826f16ce2eac124854e84df09f435485c5175209bc5f4419996920ec467840b1984e2f14644819918f6325c0b180b09d5718fc7128b229d530e046d94e4985da083c2b58e3f8cd21984178419d8cf239220cac45508e1054e15082a902a606540ce8251887609420a9c5450a7e38fc0a9463383b218ca74bc1c9163936460be835c95b7035c1b18e53021d04e66c8863315b63aa426c81389b233a5c6c881389d2f111c31f4d919d5218fc26c8411088d326634a858e8333322474b8c98827301ac0cc813899f733ec6c88aa29d5339ac31f84230c653a9e1608e1a9d4b0e045a24ea389de20aa26ac0b7033614fc0a984d508ed))) (q (q (ReplayFast.packedGroup 6 0xcd4198832d03823bbc5b48b4d0b5e21dc45c8adc9bc7016c5e181dd06d2146428a82a304ce001410c4bc3866a0cb41b485030662016c28a8ca30d2e118c1cb849500ae39540d1885d01862f0c607c5af15772aec4474bc3800a0fbc00883a69577204c18488aa949b118c098830c92cf074c32048d9956a2adc4908aba8fd7259c46c8a0c86d31fac02d83691133072c58e436988c6136419a832d0816015c6ae83688fd7016c34b8463066a0cb4205805709b20da444c82ed049a0cc43f581dd0b0a293452a85df11cd29565e18970949b0f4c77c825b0c82281a505c43d0c8d281e50385e51415264e2f285dd1479226619a832d1db6102a41dc0af108520462a98eec815b20ec44c80ad102120ee05780a91075016e198832d0482293402d87cf9d72258202dca4d00b60cb419a824d066237cc4c589930f9e0be472a8c0f054a0fb43234993949a0cb419883351946016c6f9833d1dc60d642488a551bc6154c3148da11326340a6f1c05b06623bb417c4a5586623ccc17c425d84ba04aa526c33100b626dc17c8f330b4226c2248c0250a0612424d9c50319a1016e02d8f5514aa0cb4198846312e225744b085df0f9e0c344ba405b94aa118c02d830d13662edc2ef8de2936726bc2ef89b280b73d5452a805b066a0cb41268a4d08c63dc44d785df13660a9c28c81d31edd3dc612087cf1d730bf46a847cf866a0cb408d8463067a1f543b287ff0f9e138c75c4f55866a0cb41988df39dc626e25b8c05709252956198824d1315293652685e50bba281c2318a3d07a62dc2526ca4d14aa282c7aa887e949b118c4f48a0b136a21fc19e830d054e046c27187d51be61f3a43fca3f0bbe29322c1c58305e521de43b88790bbe21fa7b7c6470c8211040d44f638d7205d41c748778bca177443b4ed59e8e04e24c5ced514190a8e14e82a300dd0936126898b1e8f02ec18b498b93160f7c1968331066a118c5b884911bb2154c7768d948923118c248840a9e63349c0f2828f1d610936126898b0bce17847458a4c849b262c2f08331049a303c74588e6849b262c1ef8463066a0cc41968eef002e04ac126472588e61c947ae48d5860e2352782c72505993b8e28b8b7d0d1e1ae476dc17502613a5674f85031d6e150250ac8a3015e28524c5c98b066217ac74a80d71482339667289709d2b0cc45db89709c133a54521498b8bd6179c51f85e1147a3b6c28a84630a32140c0e98ca3131612541cb86091c1219124c5c1d30bd6122c34b864107be0e0c19881a9131602446d089ac93172edc1ef83831316283c4c14edb88c60cd41968eb988161364248c0570921371e3058dc69c13182470480970c813826687823107be0e4c6548d4900de213c28c8e9f1d7214fa2fec51f0bf908fe3348665175a08fc2c54dd1867a1f3a4e3c67f0cf2271a495ccfb155d025604a8f628dd7127449542e38d060b8a129c5e304a500d601a86ea9b27199c6e842e785ce3d1a682c0971e6132362aa8eda98db0a0c729419d8d4a067261ec68f1e092e1e22f8ee296ab17b4646473f8ce61cfa533c5eb14cd2d2e33a8e0895031a5c63643518a3a0d424d5c5ad187921a64d58a2c82b3056407681908c5f0a0431740cb82be032a1d9c663170d0e9e1d98a81075e0e9c1d08b4e876721a45a583bb07662d525a5cd0507822d2a434c8691a0d1b863fb86e10ee1132629a8d9309913db63eb875b08953da62778f688a37146c10947598bce1d627b5c67305b53da619e87e29827304c2274d7f824235fa457c673115d3d9e1ff8f2503a93d962f487749ec7105c3534f61845a1a9c2fc4ba386f62d12434c8691a2127562bc84490a790516057814491cf293c4738974933325dc4cac9b505fa294a4c9cacf132a17d42fb8ba3132526564cc89950bf60bf44ea499997462662567cf61159e17ec5694f618bea17dc56649b99372295a56acad115ae17cc56a4daf8062006c0398dae915b287c05788ac9a5f228c2f288a884af00ec69782569ebf186c0304ef58d220bbc77a82f29e5b3cb413447e9802a00343f44efd9dfa191a6eec0351bb93d7615c82cc9eb70bc43e982f29eb30a340f245c787961e642e34f5781ae323a7aac5171ea7118c1534649895e0ddc32446ad8a8e193c35685d49e6f3cdc333830c9ea302a4056889a9e9f0a943204f4d894613944154e1f8d1a14446c3c6250d691d766c387f90eba1e5470f831a8dc30a343704bbd80ca2ef27a5c08700a13d2635087b2871f0e3c35c4f4782f20a341ab476181020a1e18a8286806f00dc3b04f45817a1c4623b866b0b93071416a43198b921c4418c4ea78b06386a5b8cb711ca90a6e14d8d889b171a4c0ee8d8b1cca035c753866b0926125473b841f02fa01bc141802b191e0852021c60b00851b5e27486d709952dee67d8aba957f2dec72285ad0b422afa722cb7b159215645bd8e449e870f4c3d34f418c161ada0a9c45f02a53c061508f00980f034c1608c068353183c0d44f3f86fa11ea79ec2bd1e7702e416a464d8ca2193416d4c8f8026002408a4c11857a386a4bfc1cd163922be05582da9123224445780a912fd224605580ad11212d5e4ac8949086224fa417c28f191d206e40d882e95bf198c33582f095bb26641848ad290d32a041db8b568e872b7456f8c108db72ca4434806e85331b6c3a18041085e) (ReplayFast.packedGroup 6 0x44c0038116807f0cc45ed803900b60cb44fc811b01ca090406b8c7f05f221a422a803f00e205042d781fb05b600541e383e307ea262a038c1e70482153c592809100de09ac14e873318b100fe09f8157007d01067a38002806f0a7417c401d9c562e22001cb87061a1a9422b805b066a0cc419682410186000c287850b026a0074246803717722f740198021008215142d78bbf1d66097c133826502ae2f8c5e68bc517a2100c1b3826d035a020408e86d2808300841968335026a2ee41208bbd0a760684059835d17ce01c4049870b03ae0ff45e8816104e2039c3f2812d17c500de1968335026a0cc40208087024230fc01b8181015100de010832d06620cd40208087024204d406185450b5e3acc12f826704ca022c037826b184631046198c2f184e02040d6808d0306029401b408d907620a2043c89110b602bc416401d865a016c19a80030a1e04d419880c3061a1a9422b847f003a0d6473b835d03e20a0c16b81a104d60a442a285af1d66175c04380410142048409e889110da315c63885c518d5021e5df8bb917662f445f58be30066055c04f8081080e373a00ec32d00b60cd4001850f026a142c19880c3061a1a9422b847f0482026c2a28181034201c4046808701261c2c0548bb917662f445f38b1503ae00741388bc905ca07cc06886f7053102a602080ad015220ea056c96d10521c3c4b4404188b202b4413401d97722ecc5e88be7162a075c0b0801d04e2039c5f1812d0c561f940208beb07fa1b7c5ee8db5073904b61ef83d481cf0f841fd409b865a016c19a81350662030c23f8d450b5e3acc12f826704ca0044045806f04d6026c14785d701ce2ee45eb8beb17c63b9c5e640e7814204f462f8c6b18ae31c418a85c508b220f2050cc2317e631046198c4b01ce13ca04dc09b025a308c5f98c39185e309c6198c2b01ce07a4050412d806604f404e8bfb18be31ac6278c5918c6314c00e836505ca07a40e8409b977e2ee45eb8bc5179a2f445e481e90ec1000e198833501860c3422b805b08fe0cb4120824d0a7a14fc205806b02da05bc0c381af0066026c606870b003a027c0658eb304be099c0088d6119ee33046448ce9035a000a04dc32d061a093429e83350a7e102c035816d02de0904198805b08ae061c0d7879f1d8a125c06186a510660b5c34b82f71bbe026c68e8be902822ea4759825f1a32174c66a85c51035026e02d847f0d522fac60e8141013603345d586f91d66097c6d38d1b19ae0c5409641af9d8a125c3528c4918721aa44198c4b0d2e377c17b41878a7e102c0b680c3030e2fcc0758bb8830f14fc205816d092e05bc29e80c308fe06bc090818712d906be22c8bd7035e277a22cc0a90156258a0d7cbe917661aa42638beb17c617446a48eb3179a3c3413b85710b0a06bc5e4430d80b60cd419684590a7a14fc205818102da05bc7748855061a3c7222cc45908ae016c19a8331065a143c2868135092221540548a2f02422ee45c380c289230cb428689ec87f70fec3f2445986621164286897a88b30cd4198853f081605bc774897a88af0cd41988aba881715e40d0853e862316a4460430d88be149a0c6c0950df5061e55d869b17b60c345168a1d03663544406885302421154377870f05b61dfc3c48183030e1e4c3ad8715099e132c742818d080a0cfc1f187e4861b2aec34d8bdb0cf20c244238801108620e40908455015e11bc16d877f0f1234a43c9875b0e2a133c26584d11d0a36240c684fb067e0f8c03a87e4849b0cd42bc8bd50a7d06ce0d98f03015602a44c241b390c22074057883080b70cb402d83350921016e02d81b30d2e0cc476a405b83661a5c34986770cc20cb419a8ee300b60cc41208bdb13721a6c17c87d70eb60c343f184e30816046c1268311081b25843ea895c86230bf474289a2849b1f5c3ad824d1d0a3542186c331065a26e46d6894f0b2e3bb470441b3865a0cd402d833103661cf45ed8ee312f627b43508a1f150622b43ba82d90e9e0db47ae81b10ac615bc52141b3861a145439e846309b6138c19a805b066209046d08d5117b61a6c3ba874f0f661fe43d68a37115625e4407880d125a28743aa85351b1a062c16d8f5d0c9a061422c84570fc61aac19e833f0dd21034363875703660c4228ac69b08c60c3426d85190a2a138c19a805b066219bc33c85390e7a1ecc3ba87ad0ff21d3c3c18b130be21f3429a87370c6e109431f8a1b12ee22a405784731eba0db40d885630ade28fa3e6cda10e7b118c64e47378cde1a6c19687b30ff22c4c2f886790c6e259c4f44539865a0cd402d833113c225bc29c830910923d1c450866f0d36284c3ba80af0e9e1e0c2398f5d06da158c0d8856f146114e66d08f47097e2122186c32d066a22e4186436983e209a2186c463066a0cb45b8424d92be26844b2873d0fa9050e2bb87ad0ce60dcc21684af05b214e40a187cc845316fc114405b80b61a5c231887701ae1254196833506d222e472a8d5d0a321454126887f061a3a2c50381d30e6d21fe196833500b60da428c88770d2e118c06b84951172395452686691aba14541eb8bed10fe074c323864108821854037487f932621fa526cd5d08c63a9a45cc519026121de1988d950662093442083690a060cd40d183311946030c196805b0a32118c5e18f33149a264c42e8de31e66)) (q (ReplayFast.packedGroup 6 0xa3c5ad40038a1e15140cf850b00de143c2a2850d0a16067c01380d7022a1a5c019400180063c1c000853d0a8a02d4285819f0036009c06b8697022a00c4019c033092a00d656f828d076500ce06b832d191e001437181df05da31b41b44031833e01ba013c32d004e31b40f8800d002609a2013ce651d6a0034009862f04d1006e02d833506620cb41208869003600840908c7c80431f3c4d1401b86620be40e08003065a3c1c00e805b066a04d461c8001188e0cc417c8545033e14f42858241184e006c617825b1d6a30cc10a8c2b010a09c408681ab0e462ee200dc003065a016c19a8f07026a309c00e8c390002311c2a280e5048209dc0d6801b16f2099461980850e46385c5dc810d163d006e001832d1e0e007402d8335026a30e413b8221184e0cc40008c4705f2079c434853d09c61514072847f048200e403c8269054a26640188d8118fe0c5c0868107163e2fcc01382dd02ca033a000c32d00b60cd40018f07026a0cc4120804100022bbc578801b04b609846178c270042007417c886918fe08b461c81e7054a11544dc8277133200c416d87d705961d6c20640318bca1774078402181ae00840384023800e044a010c0d700fe125c17d84130d7d006e000832d00b60cd40018f07026a14bc619801b004209ac13882731872312c0c6835c8043035c5f982d708fe09040108b1f0412008c02a807701022de46118267021a309c6d88bb880470a5c07287470e9236d438e80cd02b22ee40868c228043035c072802300fa385c08a8013184d006e001832d1e0e0004297801d045a0cb402d8335026a30cc61c827101ca0cc400d82f910d226e40f38c3901ca0cd41208021184601fc6ab810d189201ec5f98bb909f200c416e8b791b62099c6134031806201dc14b86cd02cd00860ad808c803b13146ea401b86620cb402d8335026a0be40f38c3304822c7c03e801b04d63b7200dc32d066a04d46198b1f00fa090400d835704ce30e461382711c2d006e09a835718662de458f8c39040e01dc1388edc8003000c072805b066200742bc853f04560004010822d0036035c08580350066338466e8cdf167a05a47598db705f221a44dc8b9304d6079c04e40358006007400d80d70002016c1988033013e3382019c003003a14fc00d80d7045615e413085870066306401a8e3d08760bac2b58abe806b0cc401b4033866200dc71c401b80420004001801d045615e4072852f00b611fc12084970f3e104c043801b04b60994130803504d60a7c019803f00160fd44ea4033806633da01fc11b00f6026c06881ad00be032c60d8b73163601cc01f405f8df21c046e287a9044e02a468040359c6e125a010c00100060074115853f0af20394297805b08fe0cb40508dd5092e1e7c1258413010e13d42ec801b18da0a0c2fc805f0c7a34b4158401b99c2337c0108c088003000c00e822b0a7e15e408d80e50a5e016c23f832d0036028424b879f006a104c0438d19182a13d40b180cb199e1bfc3808d9b0f52375416b80a506ba0a341488caf0002373468d82750bf613fa052c4131ec1028606b80e90bf20d6201ac0e500b611fc1988ec5092e104c27a809b0142306c0b184c7080a02a43d087a51b4e00d458d810d176602940938e1b16e60a3405940a188fe039424b841309ea026c0af80cb0e021ea405480a1080e025468e40a1819635840af826d0da200d403b8b65000a2ea204dccd5180a00860b180ac8037000c00e853f01ca14bc02d847f066a0cc412080211d66097c133809b02c2006c01980d1014233540568c0481a3325c5ff80ad898e101459c80ca8143039423f81ad044e1ce46da80cb1836131c17d88688067333c6488c15035a2c9c065401b88fe035c3b4810b00362d746678c91040e01f4143401b84e20584050801b00fa00cc5f48cd5192e06b439140338066131c2028e0c8137340467b8cc102c6131c20284fd0f461e946da803501962d246ab8c0c8043000c00e822b0a7e15e408d80e50a5e016c23f8241004234040b1809b181a125c3cf80cb010e1c0467b87a90153131c20284fc81372e6407280d70ed2042c3858b49040e153a010c22d00060074115853f0af2039402d847f06620904010807705f6026c05480a50ed2042c0508869040e131c2a7814117d102a613880cb0dfe1b3417c81e7052d029604f8c1a81432d9404fc4c710d1026e001807704e20584149801d045614fc2bc80e500b60cc404d810b013e10446db805b06620f74118826903820be204fcd1916ba26e44348207013b13e46d7409b80060074115857901ca016c23f8331092e1e7c0438c15137221a436884f91a31021e6db8d690462175430f8d42807f00cc26384051c1a1b4400d8b1a80432ea417d82f9137221a40f386a9098e2eac5d08ae5105e2e347258b88803b000c072852f08fe0cc419682410a1e1434285853b007e00840ab8087003a2e4c04081910e361c7c6da86cd01962dcc06b835905f22e640f38e32803b0cc4196824104b6025c5c68df717320c5400e8961060e354200ece4b0039021e001853b000a021a046c081052e3b7c0c8402180b609045bf8eb304be099c132801118d6315c6278c5918c606b40fe8365001a00cc0898bbf091a02746ce8c670e42008435e4087801a046201fc53b0a16143428784e30082000c297803f00e3) (ReplayFast.packedGroup 6 0x4840008a37007e295c0218041149e012c3048a530bca179c5208f391419012e77c806104420f1c0928d77048d010e1208d510d4219d409487dd0fae08843cd85b5048e17c42e28ef9149d00fe01382411aa200dc02d8a2d02420ae435086750d2600fc3ee87d70f361d6c18d83390ee21ae435b8c7b1dd2294c271851f0c3601bc2668a4f078e0f2c506804b07ea0dec2d48a40807f00fc19c8e850ec60104527861b0d6a018427183c7029901062ef85e114822e8c506403f8ee21adc529861b0bba293a01bc02700670cd445540278002016c19a8331004e00cc01b80431142227c25c8307110e00fc79988a305fa2aec44a8f4711360ddc48e8725008234ba021c05b006600dc013804309720ae42d985a10b7216b402f807302420152039ca2b1e66237a02fc8e5148e00d451d405580aa006c4748b1d18b606c413088ed059a19043a685f10b6901567998a3f18b60a9452186470c8213a421285f10a6a16d43d54043800216842dc85ad146623847998a30808306c45a64037865a00cc46a85a113ca3ccc2d689e2806700cc1988001004e016c196803712c225bc4b684bd0312362438a87b507f2010201bc33110520cc419689611e8e016c198896d000200cc0138121066225bc4b480370efe1e4c3838041808225ea01bc4b10e5500ce1988335111d009e00083350662009c01b8981111e00cc09e80370002016c198802712de25b44b4804112f61c1c274879516be1eb46de4041866201042d685a112e23ccc4b94033806e0cc400080270066016c4b7896d12d2048422a86d712f616842d9897318b625da020c331119e316c2d085b91199009e0518317004d00e61cb8e5a804f00046d080270082269c02d83351ea2210c01c832d0086114402a8a190aa609745f68ec71a920dba02ac0330002016c19a80390082284c508889b014e010c039845d08a2009c4d386971ea2210c350824100aa017c271824a80ab0484053880910160ae4350866f1d0a0c7419c8277044a015436284cd0e721dac3cd87951a7208a43fe87ad162614dc0c2834480e7117419a889b0242202440582b90d4219bc19683c70986097450c83cd00be3a1418e85c3044a1d54362818503163caa02fc66f0ec61d943d886a30a6a17746b8842518ba286a021c335008200cc02d8a111136048401c82b900863bb46b8405589c613a435c8a1e808719bc2a385531432010c2a8867b142d010e3508d370f961d7c3cb831d0b86133a020c335007202bc18388871e6600fe2d088a480730cd401c84670b5a285201cc8bf006f028c18b4033865a0cd41988032804f0cb41988335004e00ce051889712c202bc18b89dc804f16cc000805b066a0cc401b803305ae02bc4b7896d12ee115401c89b9067a13a40134039824219fc337803f067200e427187f70b4225ca01fc68f0ee2010c35c897312ea138c2a687fa806f0b5c0518331062e31fa01ac1c3054a15bc320803182560044796402188260d6a00ec2211df100065c38000803716b447140038dc62c62000c01b066200040018a1d097e210c00e849701ae31fa00ec01b00022874001853d066225a425f8843082600747338b9a803b006c1988969143a2e6c00d800300020cc44b48a1d097e210c06b824b1a5a35c200dc0030a7e0cd4198801b081605b40b78ec506c604e200dcf07065a0cc419a805b0002000c29f81810af214f41208021092e104c00d824b006a01ba00dc01d003500860c080d70142006e11684b3006e295a001c00100b60cd4198832d0482138c28680030036211c25a8a108037006c4b488430612287200dc9f91576006c01084b51071008622a86730242132c3cb879d0e9e1c543b280210cf212dc3ae8d8110520cfc15c80af024a0b343e583070abd00860d988530206362200dc855096e295a001c50d00023664000805b0006393c516400380620cc40108bdb01ae1a5c02d832d0a1a27e42718335007e114432e8455092a28744b4889b02421d7419c8041099a0f1c00187b302521fe41108b130be217146dc4003878e008450e80310006138c00d831d0eca1ffc58985f10b7a28640308d4280370f1c285850d0a1e08842e18a190bae006c084810080830cc44b48a1d0a1a00c45ed805b065a27e4271879d0f361d943fe87dd024a2c4c11085bf0be2286477c8d5d0bad00fe018833117b6016c196850d13f2138c19a803f143a25a444d8679057204846bf84cb0f2e1e743cd87cb0eca1ff42a38125162608842e085f10baa286201fc03106622f6c000800309c60cd401f8041087a015409084cb0f2e1e0c259892d141a0dcc2384055896622aa020c4b314a500fe02d832d0a1a27e428784e300020cd425988ab024235fc26585e70bca17743cd8a0d1482293c3fe84370fc2302c30f8a4880630cb400082411aa212cc4ee402180b60cb428689f909c60cd4198824113722f6c17c886918fe00840f38c7d08aa048426587970f3a1d3c3b287d5081a049474289b7057202bc13b8679059a35fc2af87ca8007143419880031372000c2a2818100b60cd41988241006200da01cc8b1089500de6a888ab12f228b450e89b7024205140a887d480630604271805b066a0cc4196824110d231fc010803117dd00ce17e888e80631154090875d09960cf43ce895d0e2a0512013c1210eb9006e2ec85d70cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc738413f817604fa25fc441087201ba25ec5b90b42241225cce9b068912de033806b034909d6348835504e912d62d6849e896332f4221864687630ec44264269865e09a2252c4531449127e2d08a3a892b331421e860100f912462d68ab089132a9455e4487815e3daa0fdc60b03f511fe65e806f0882191a20ac4150c7d0d162d085ad068a28ea23cce8f05d9119e5ba841b1de1117611b85d688b321d4037417f81b205fa22bc6090c7d112e230866c8843001c23d441f9c2a1fe2209c69b09de19bc3eb87dd0f161e1c2298e1d15f5104647984a511e9101606982ec88070d4c03743fd86920d2c03743f9818211da1f1c0bb06fa11f21a2c34500350f7e0cb811686df3a6423b401b8b72006a1a2c31b068a01ec1fe81dd057a0dbc30887f716ee16321e6c43d19a23bf4174439d8b5a212a03dc1dd01ae386c73287e700f600ac30886150436394c009810e868b0c6c206834507fa0dbe0ee869507bd0d161e6830d130e0d1424f836f194d0d1618d840d07c60c341fc839d079a261c20281dd068a25b21fcc411087618fa1e6c40309520b141fe831b080610341fc82c507c607741a2888d1b260e742c684111ab6107c26c439d8c2a184c1e6869503ba20846c984130a120e740de441389b2136c2c08c24882307746c7440d83ba18443fb84079ba616321f1c1dd0d2a0f8c1ef83fc880b16b44c844038b5a288a1fec5ad19c90f8e1fc85ad06360f3419c81dd0d2a208433783e3054a0fee0e0821687f316b452143e38d3628c45118a3d0d5e1f143fa43e18056086a1efc2bd06560bbc17981791bee391a1e6c1dd0d2a0bbc78782ed00f61084069861500de0e7665e8367805a3c421a2c45b0d2a0d1427b866906cd0e161c280c5090d0dbe0a98369817611da18dc5ad06350d9e33c86951932162c1c285f10902379c589415f88a6057a1b2c19f0d4d033628680cc84af17bc12b435b88a622ba1a2c4f708b60bbc1798339018a35ea19fc6270c4a01ba193c5e70a650c9634d869d158d0c6e2d98a3e862b114c0578f0508dd0c360e28f3c861310f464942fb89d21f8a175c1e11d250b5e11182d685cb0b040bd8177089e0bda16dc03b0e850a4e3fb82930ee10a7e090845b053d0b5e1e5845b024230b426742b18a2608aa14fc7990e4d0a761118e0285370f1c26f41fd9e821ad46b681fc83ff186c2aa8f5f0d1a07fa066c0cd0d690a6619c8f34852f0f5c777429382fa34f41ab428d80ca353207ac6bb02de03d2143c06700d6068213bc51f00dd09d628986b884e71a3c28f8d8684e30d4c63d426d8016086a0a9c66702a509ae10b8f2f043509a626a80b7002211f2044c08900a1099e160834d05bd098e28383d709b9097e24d86fc84bb182c7a18b0b046e19841448f4084b71a440c5424d8c1637c435a86630cc21a4426d83271d5506363058507030a06346f886630d223aac1938ed6849704c426e415f82be156c2b0873e848f141c0c589d50cc61412114c6650cd23d046b68eaa844f0ce4742422599a2356403c42098c1618fa103c7d70fba24743c987b106da13220ffcd5b15b507f676387a683f73abc0f4863e83e3182c31f8eaf1b4a174c13186611e8107a63488ae704c61ad20eac5550c36176a0e8c549188506be02283f2835b0044006847a835700440078b6e83230d1c26c418d8a0e199c33084d90b9e06120c5c507019a06120c3c19f15c1053e30d814e830b141c35a4183834a2ff20b6c61b0fe105a6283853e82cf025c715416588a63daa0b1c5e10e5d0586335847a82bf28e437e415988a61cfa0abc1ff166d05360a681518b4a16c4560414d921a166448941458cd219942c78e011e2505062e985d9051608da09fc37b16a504f61aa8ee8825b0d347a041278b52280a092cac3158a16a4569411d9dc216b424485b91215044e1d18f148217127450e41038ce219cc54441018cfa271a07dc9a9144e0c0446e40f1817611e2075c9af14820c0447140e7893e12c447d40d18a8a05c429e40cf8a9a17cc6f440cd8d7214fc04a853c8197004c05ac0150ad902b6016819f013102a62218644814f1a6c3508a04814b03bc0758b1081432ebc07c8b16813f2cd4194409d82ea0c94098409b94b20ddc532408d8b020752001c0030f3d021e24e8aa0810b1adc57586b881032b3c56a407d887a01e203dc6650cd2162a03cc3f300220fc203bc07714d617bc4a840778bda17ac49f40739c3225442f18ac480b7153439f40558bce1f5a020c6910a0e1ae201fc4a308b6139457b40378e2636240c081128003009c0008a37006e016c0138a2c806f009c02a8a5300e600d40138041143a00dc01f88eb060a214c3728d9e80e7009c5208037004e017e2cc8a4880ab009c01b804b8b3e2922020c04108ce00046d04041807e009c19a8331048201046a881211155010e2a483770e7d010622a84670cea3544455880d125a010c39580411d0a04943bf878904ee1e4c38a8753099603ec0a28f5d09ce13ac2e1818b035a377201fc331004e25e201bc027066225e40008027066a016c01b8693066209046a88a2d146e0ae4090803f125a2874021831b0672012c6dd87970f063684395404b89c6396435c8a5680871d7c3b187830e261e6c39581450a6236ea020c45502421a846c082db0a620a6a01fc0270482354401b805b145a) (q (ReplayFast.packedGroup 6 0x24ac2728aa08c9b25645698a0313b22a3c3b78ad689fb13f4543463794fe0dcc530463392a216a44ac463187060e9a1e0cd1f14e610b455c43b987822e9a0f6c1ed078a0ee41df8b4e876f26b43a28b2a873f18c41cf83a5076e33ba318cce716820eac67144178bf2105c0c7462f8aaa334a0f6c1ed076a0ef45b142eb8c1232a41758d0e8c5706dc12b439f96860e7c5a343c187820eac5ce46279ab6181c15f4625910616a443d44ab9aca12aa30fc21117150f0e68f8a73151e283c55c41f38c6217520f6cd0d07862d420abc15703da2cb40f98c8082af327c0ab8c768c032a341b98a708bfb29e454e849d1519096612c8d52895712ac25d84a310cd12ae43984ab1529038661d80e10d71176e47883cb120517462db859f1225173e4f782231281171e11189428b8b0dcc3ef42f585ea0dec0078c34849709d434880410a0e0614125841d07ad01061a680408b871a440c2418784ea387c1388437030e01ba2e0c28f0d6d16fe05d82f482c3058416a4225887a26cc112437f86fe15b2298c45b0a6116f665e864487bb01f46628a0b083a32f41ee81970a1233d22dac119022a065c07145858cd215aa2bbc4611a562dd202ccd5d00b109de290827685030a040f245638a9a14c22b0c16b1979157e06082f48ab72eec51840038aa2000a172c34b05c9033634780cc829b26ac0a640278cca009a2a3c43d07ed14e634785fc820719bc08141558d3a055229ac69f1e9914ce2f085c68a6319d43644527893e29221f3c5ef07cd147e0068c348a2b3bc4233c3d700d604c423340278cd6009c76b450586ee0dd442b404d809a0062203c7f70c221b8420344999ad2356424c44fb8cd613ea27fc4610a0e3d8c76b44fb81823cfa273c45b09ee35fa265c3031369062e346818a89731a740b2418f845a063c2fc417982f605e435c44b3825e137a18dc67b0635127e4d882fd12e5066610e819903c91246005856e89130de439f4413860622521cec6590ac9006e1ce83310666006a18dc67d0cfe270a00dc01b093e3aa425c401b89960e7418d8489097a006a192c03b0649006e2d085b9003619bc47b88c7111223bc209890f06e61a742f783e9123a1bf41e3890108a6009447e44898636132c2d085ad003619bc54288b71296299449c84b306e62af434e8a6507d21bf41e3848908a6009454b431b8036132c248839d063612f60e3856b0cd23b3218dc5a10b72006c47b84bd118e2224477890f0bde0c6a248c5a10b5a2a1445b8abd14ca124449c831a8997127c51a84b98b4216e400d88e4893f16b400d849e88270efc1dc85a10b72243c34e84e681370dcc04d439d8b42006c4b9801b0b4200c45d2431d8576088c090831c828f046c0a3409d813a26d2013c507004d02761818850804f027435c401b804e3a9401384b9073a3d1400d439d8b5a0e72192c0ab03ad0c6e34e8142804f3a6c01342d785760b5a184c5f10c81009e2d685b3147e316c18d8699004d0406181884a804f009c2d68101066213ea080c031135d009e25c832b004e16b425c810100623824337892f147a3c6c4f14101864a00c408089c113a6248c4de89cf08a6178c20989cb06120cac70443098aee1bf418483731375009e2d985ad147e316c01384ca89fb0dcc53444fb85fa25c21cec031135e0c0c1ce44cf83b6391a265c5ad148612e419585ad099624bc45f85ad147a16b43b789e2899700c42d689ae897316b4258c0311c510e4e30983930b1910460188844868b130c34882750db500c62658345099e00c21d8c0151a8d00c625c8031076107a613a869109862ca4258806e80630d1401884cb097210440e481e90c2e130c348856b1e4219a403783551e4d07a631f81e90c8113e6350869d13cd13d63348f5a89e704f461e84c31e4201ba261c3530c322b9a254cd2905c50a660e4812a80630a641a280311d2e10462d985a1148d0a662dc80310b6623a20e9c5b90b66168448840e781ce10420b9c2870a8100c6018834501d30e042b785690cce31e2018c345006207241a284c300623a5c2b7812b001603a43238641043210ec31940e9868a130c0188e97025603a431f893702df108c29e40e9868a00c415082a90ade130c0588e97001615ac267801500220d1c21d8d4300de2a040748e3f09d605bc0798b0881d32dac0698173091e303a018c0e90062191c1308345006218fc07484b9122a23dc26883470ade15ac095836d1c4a24dc2118331182e12a414c8c930f0239fa018c0e9068a074c32081cb006215ba0e9c0e904c2130c21d80e903a60d1425c84d10ad63cd40bc84c689d7065c08744e78cde16e42d088c711121f7c47740e9868a130c74d83430cd2198426884c709ce191c320844301d20bba273c34509863a6c1a18553098e134479a828309ce1fcc31f44e7888610ec1b544a98b72168425488fc89ab1bb46e085d489a3078c6e08d0a876316841d844c3868a132c75484c2899f0af476744c3868a12e426184cb0162219434d83450b42229450b8a331412050c2f785e11262204452244cd9bf63612265c4b90989131e33484c689930e042b7440986f6102477544c78cc23d6a261c4c3068a28d41a28a29039a232a1a0c3410ad5130e1a2837f098513162dc8e5e89870d146d984b9068a2cec2b780b1039600240098c8f0232034c14681a51ae6) (ReplayFast.packedGroup 6 0xa419885ce81272c74014809306660cac05e80a1000e0b54335847681430cac00d8b3106b20cc419980c1062e0b542da866b1dde037c05084fb053d02f606082d509f60f6a022c0c102c100a60e28028805f0eec1d08b42805307cc0c1832b01261554198833301de0b543358665028200bc1e883d3026e00a401580451a82007c0cb819f0179007e00f854080531c0401480ff03b6085c005821f0d7a352c31280db01e5085e2aa8b9f06b2011465d80051bd61cc4370863281ff1c042aa835901fe004400582150d7a09fc6a580db01e61aaa07fc7010aaa16ec2b8835903ce01146508005089a08dc1458ec080531c042aa835906da011401480ff173e17542bf8123091e0e8c67840ff9d821c3c10b402f86560cc42aa80ef05aa05040f9818301260d6419981e7070603fc380802f0aaa2e7c2ea861d0afe1b6c76c84490b0e3c7a017c32b066215543328141005e356c2c7402f8cca0ccc783802f1d3e35242c740ff870615542dd835906061c041bf80ff173e17542bf86db17021b84124863281ff15c465080ff046e019403684491d2a0f5207fcc8519761134791808919b103be19880ef002a155400380ff03b60abc10f40ff800e18bc07f40ef817203ba226c2490fb232ea077c1f303060e0c198833306561c04168855506b20c0c1bf869301de19b45cf85d90baa1874710437f891e33a2077c55503ce1a4c3368007001a118c10a81370d7a09fc7488d4b01b60924077854e86071bc418185b309f90c0e2828375060507ce0e3812a8307030438840ff855e03b60038214813b27ec11189508127071404e809305aa19a41bf80ed01260b5404e84fb157e0cac00d8331163a119a076c3330662027404982d501fe13ec195866902820f4c09b812b01d903fe002800b00521132076c70106b2011400880ed02320a346a5821e81db068c42e80fe808b0f4400c80450d3202f6037827f043d024e05e809306560d6419880ed00362804537862901022cc457f80a50fae1c7c69486c114ad03b60958093157d02f6049809d0abe2afa049c09d06560cc41998b1d03e602f42e78a77163a1c040768093000a00b400a844c812712ac0c18bfd0126087a255c6bd043d03b61ac81a301be1fa462f8c0d01da1aa205ec32b06b20ccc05e81a30956037c3808c5f181a03b43548ef107a61b4a0f9c32b163a0b441ac83310666030438081f30b9f006c233c6ef0b5219320f9c6930aaa19b42318137017207ca157c00d055e025c1fb41f383462174003800d01ff03fc364409d86560d64198809d05aa19ac0f9801b047a2cc43908b1d08ee173a1edc46707b5173e2e7864c83e7027416a866b06560d640f9812b0e0211dc53b87148c5f09fc10a41f386560cc404e82d50cd21994335844506b218bc36681f304fe11dc09186370e021bfa31bcf3100560852317c32b0662027416a86690cd605041e3844506b20ccc58e870108ee0e0c081862f014e1bc46738d1f16ae23041f48a728c5f2c74195809d05aa19ac380847706b218da04ec32b06b2027400d8b310c5e1c8600d84450c5202041e08cfe8c5f0cac00d8b31088a0d641988b1d01820e0c32686f11a3e339a04ec62f02560cac1ac809d14ee1c0438ac3830c6e1bc4674409d86560ccc05e81a30956037c04e46ff87061b6a317c62f02562afa317c71505a20cac1ac8b1d0c5e18dc37f471586562cc438a85a1129d1c5658e87008dbb220442c887b14ce2182052ca8d15222a2c36e894281430294050430386062692124ccbb190a09245ca44cb951e059454f409d8996027442944cb86b2132c38a8c0c89972cc470485a709951c7e4fe8953159a2b443b789d68b8f2a342e389f08db71b6c67183b519dd1c760e38b6e8ddf27ec56589d112a21bbc54444698efa0b6437e87b908d11c6e70c86e88e2b03b462f470f850a0aba223c4470ece00b408c46cb805a067c08b43ad8d3628821d4c5a10b5a2a12089c3ad022634341d48d068a9f2d045ca86cb0a9d1c2e2d48a9e8e0b17942f58a728e0338242d68b308dff0e0c22286ff0de31bc437b8a888dff0f0467346fb8b5a16643788b9514da254c01d88bc8dd3006c59886e8824b180c09246f98b52294a140c21f0502086a362c6610d891ba64fd89d1158a0aec37446018b32180c56645cf8706111468f8ce7197e180437886f70b9d18de22283831b4233a467e85ad09fa10cc31b46f786e60ddc53546f186ea0ddc52d46ef8ede2b12376c9f31bf22512374c9fb0db2254236fc6df1285027604e81008dc7104c0c4c189146d02762d3809c8db70ea41d18ce68c4b1b6c31246e18b66027236fca8d0db227c21decce9077a2d2236dc5b30b5a21e21d5ccfd16920eac67840ff969203fc62f46d790ba209441f883711022bf478d46d38036214a077c0ef01fe03b458b40ef97ee03bc59046d1929e166470446cd872e38946ae806d08b91b2638288128d8f343c2aa8ca90c122e12080c87b020220d2362ce730ba51af60348063055d1aae37888128827104c45543a596920e94678427980d2018c11b8d0f0baa079413c82148d53148c4318d008d3301a4157821e853f220440e886710de20fc43d8859053e209233fc68f0c42384a33ec69f0d4227da0f9c23703e519ee4fc82d914f62a444598a7d09ce27c233cc5e90bda2b2232eccfb16f6))) (q (q (ReplayFast.packedGroup 6 0x1a4415e833102020c3c0e3800f034e0ea206fc0df01ee04041318175866234cc051800d02e9037e198828901ee04041c58d3304c6068c1c884a705e229041d08325000a037a178c101038e0b54334856d00160dfa131c28901ee098a16bc69105e23ca435c42d18662040416b4289874612f407b82d1057a1a4414443a381820b4416dc1c5061d0b46080833101ee0b5a10bc6710745058600a856e81ef03dc168816101ee0cc41148abf066204040d583a882c303dc15e8665059e0b440b0828704d903de1dd821705b60ebc55f833101ed0ebe1dd82d506620eba16dc1c71d961c7210bc3310b92085c16d81011c890eee06085c8877307cc55f43af801e04041d443ab872e0eda1d4c32510a50e962cc8ab4873f0e7c43d43a1906e20fc15d83a08747357c30043a1906e216443e886710c21a242a4845309110a1e0f28f590b81098e0b482871d6e098a16bc935115626dc5068a2713d628b416b8a4e864b24d44558a0d064a28720bac1a302e90e7e5448a99180612847b5438d8a260d5a1c5c6a10d3a27fa11dcd3504761ada1bfc1a301be20fc439881d10b22184350814281bf037c2538af8845b063c116850d00d637520bac17512690b6e00a871c82eb22ac506809b05b504d609a817502ee1ae21a9c5ef0bd229ca080c33102010c0e77181410cfe0f5215ac12b0035040600d81f3020212d400d8c5b003e0a7e34a81dd10410a3625f8078808b011406ac2a901a90a2e2ab87ec8513155c5b0427f8352175213cc6050c8109be107864084bb175c69f863e83fb0af41798e0b03f9093679484da8493341410f42479c6214b40de8404847f2e7c74880ec844b30946c884da842f182c10b80f90c8a19847488eaa81ef0974126838b01ed085e07c8d3f0d8907f615e82ef061e0cac6fb80ec83b71a441a98de483ab09d4286840a834f155c22541a1802e0e320ccc5551e15040601881008313091c00f41058d1a186c2aa87f11bea04142fc85130b260d5c6ad828903a9040600d832b003e04040c1c68d0c3615542c58105973e3bda080cf090b4e167451d40ff88c20fe207ec60b0d1e371c0fe40f98c1607f207bc383000e0eda06dc0db0bd217b451f40db9266179449740d59cda02a2068cc6f1d7502f634d869f155d02ae395847306f2297a050c497091d026e42981891155024e33c89590bca2542017c477062e198c711402987861bc4686402187722c3200fc4bd012600ac01480930136007c010832b06620284380835900a200bc1c181c5002a03dc24a40518c0e242431f4021803e0cac19983310052024c050809b0e02040c1ac8f0700a20e0c0108005005a02ac36686db087602f40d48640817b0a84717863d1b6e175a010c383005e07b40cc8021088632da028c225087a1514668819f0a1606a42de401f803e002419583590052024c050809b06621c0436380bd003e001400382d5056a08fc0288a0b00fa356c30f40519402006c08183590de20e0c37486df1976092473a8945034e12740af401f838a0cac01480930142026c19983310e0202e436382d51e42086c11f8051087a331403e801f032e20ba028c01b06b21bc41c18051049224d205ec33106561b1c00d82251e0e1bc41c18ce9078a0efc5a08ce7005a10ec65e845881370284198832b017a026c081870101a2006c37780db06560cc40688a010142006c01480bd0136040c38d87750f061c043778093038a026c081833106560b5415a86690dbe2fd4376826f0056087c06a8cbc81a30cac1988029017a034404986c7038a03de16a866902820f440158279197a08546938ea103c9036e05285990e3d0346049802b06560ccc1988029017a026c05087010706024c1ac80d10232045401784b7051a13345b586cd1a4103461c183590d8e006c59886f116820f141de40bd8172024a055c6fb0dd102867a280928137071c06d40938136024c0058017050101460078f2100a1026e6a380ab0142024c014832b06b20cc419980bd0da2026c21e8cb31aba1b6a04dc6d1017a0d6406880050df6026c5e98ce901fa0402068c6d106b200bc010839681371bc41d485a1013502f61ac81a30da221745eb8ce918be03dc2ad8377108502ae23e80a1800e0b4c140809380520cac1ac833106661b1c00d8b31030603fc0498015038a002c3638b1d05aa0e0c3358665014201f2049c32b06660cc401486c7030603fc00d8b3106b2351c081871b020a024c00285470012006c59883590de22f4c08182d5056a08fc36f80d10156104a049cd4706620cac3638093036203e421e80bd07e103e637880f90db9024e6a3833106561b1c19982d5043e08fc0d08089087a024c1f841a18a8e1bc406880f9968203e45e941059a8e0cc419586c705a6001c11e80a3140200342a386f101a22d0465d810505b2171a07fc01b16620d640d1885d0dae1b8c62f40d1904a21ec42c83750491011606881a10a8900be07f802f074900a602281c700522afa07fcce316820ebc67440ef9cde2ff2022c029008a2afc00a80db8b0a0b52022c02906560d64198804501b6006c3148081166233ac11e8cc30b8e0dcc0778cf310d62832077c3a11a05036e014871d157d00a60e28028817b1b6c628800f07ed028679280a11ab6123c1d540a19e4a3a54614849881270e7c6b48e951ab500a60498b1d0656) (ReplayFast.packedGroup 6 0x9c12d8053004e07f415e86910182090c0bf82db8aaa1fa45b0424b85b6009a0fec33105c2090c06080530146007c156800d173e3bdc49d81fd094e093c46282f104b907f601382bd04860b845cf8ef700a60304051801f0496119423589f51276006c47581fd073d0bc6185882285c30cc417040b58aa202d2170c0270486014c0608691057a007c15681f505c2001c0ab42e184ea037438641f5846e35b40fa42db8d220af413a80d483eb07d417b423b802a2dba0fac06901b903060608053865608ec0fa82431dee009c08e87f70ee2014c1aa80dd05b60b840d184a7052600240078af90b5e006c40e411d85ae007c08e42e183ea009c12d846485b7009c014830e85af07341494243804e1a4415e801f1d121f4c16b41f5804e07b4149801705b507b61498009002e07b20abc4a70346055c0fa88c5189e315c1218c5885b70af40048ef505b60b9c16b42db857a1a442c183b680c7018c6b142d59b821f4c35b42af9e962e042a24293861e009a11dc3310656009c14980270d2208ea149cd6d046e188c573428b989a2a320f6c3b71a8607b2013c32b004d0a2646982fe84bb255c4a284b91285094e0f08a52847f283452783cb145908c671a88ea8453188c310806e842f088c0aac6d90e6a05520c3cc6f1d79009e0c38c5b004d07ce2d88a40830f07cc0c38a5283e7061c00f85b711d5078614a8934830f061c0f9801f0036155430d8cf90c36078477c4187830e294c0c3801f0ba1083e11083c705c107ce19881f283ff2a2445d8a9906b621ea0f9c027080e009c0ff81f314a6007c2db80fe83ff060c00d41fd8b56294a0f9c183004d074e2a681210a65009e198802682a305444e2868713ad0546344868b1535009e0e9801f02a2074c0138229018d074e01382cf0b0907161c382f48283154c1e981408313006c5274187803e074a06cc49d02c9009e00f814d004e02e406c802705a604aa013c0270205054600d815101fd040e00f814c81cf039c48388ff093623e2080c07f1df903fe00d88ea81db0d4c49f85e712b1036600f801b05fd031e00f85a28053005c23e4027839a0b5200fc32b003e03fc0638027057a1a4c0ee8c111da20cc408081c5018207f40ee80ed0e1a03640ed827318b601bc00a8d4b012e0abc64d802881ff0b6c00fc4bd003e031c013810101fe1be452040ff8fee1dc42908f0106ad031e01380c7003e077418682bd0e1a1a5472e40c7818e0c3406382bd030e009a063c331004e101c08080c703e629bc1c584bd1482287408187750f060ddc6b5870a81c318e412940c781fe03840c480e1061a031a0f9c1ff004d038601381f301c2007a0f9c027018e0af40c3c1dd1de9031e063802705260ccc08080c7030e12f433e8a4f14a6177452086710fae1e4c4f588ab144e28dc7438a2c830f009c19881fe826b170c0c3861b0495031e063830d018e009c070c695057a077474440c78666009c00f833102023b44063818b020607fc1c5840701261a8c3b28935115626dc4f58a2d063a293a063cf45004e007c34680e1066207fc27f8135020208ec49a88ab10a626dc51389eb145a293c09080c682db186c77c816d1bea08c41c641c7933a177c5e3418f841e282a0c4c30d003d05fe00a851e8263182c25f85bc8157182c7a083550155035606e82f2815712fc31f40278202062451a8026813b12bc16c4057980611c2022c06f04ee0d540bf40278666009a014c383088a2174014402786560114013801f013a02ac02b82bd0515015e00f82bd0fda118c34b81c703fa0764764822500ae0d8a055c027003e0cc4022809d0202063c23180a703e601dc14486cd1d3e2a04098409d804e007c186809c814b106c65e409d804e04040538331031e123c17883830de201dc04e80a30732341c16c80a194f60e245454045804e007c1868101004e0bc418186f1047e2afc520801f0662097434b82bd00ee040c04e80a313f2085c0d881fd03b20a2406a80451a8610ec03787dd0a1e03643c38363014202ac19c80a486072e1c12ec101031e08fc0138331013a028c1788d3304ba040c52089f90cf616641df88bd14da1f7c4a942f18762027212eca4106ea09262cc8a6c842f24e44fc8217148108fe04e82d3066202740c781f30202001c11f86cd07063914124825c85a31664568424984920e9a04ec027013908b63388daa831f009c060809c82e713dc1d6409d85b6007a013c331004e3b8c0808173004e03f425e805f013905ce0808173031e24ec1c5822d051322ac5068a3702862872116c027157e117c060838108f5063e013818f020206220c7c5530605062602f8a4082e7009c28683b9045a063c20b8539183e05ca0bac57900dd037e2cc8a8a804f037c05c80df061a009a04ec93914d62b144fd88bb154e027409083cb06bd02b63488275165232f403784430159009e0c4817505120b4428a810302020e2c198893907061bc40138a7705e206c411e8cc70b8e11a404ec09d15890bc606f817505a214541c182d50cca146c1cd84470225009e14480270b910626080817505120b4428a8189034d0b461b8866b0cca3bbc1eb8dd9083a1ad2144c17505a1098e54d8a8b09362ad20d3c38314ee1114014417587720cc411485c881ef17642e98623046d037e14480f701be092c0d3810102e9069e14480f701be)) (q (ReplayFast.packedGroup 6 0x29c13a8e1f005d029e03b82e1000e007c01880a7143a049c2d4899f153e2b5c15c849d0d06057a045c077000e156408681a10d2209d42618b29015a32f4037808b016600b464d8f110736282c31841a18062001c03b810d00be0b840cc8a1d144e029c229849d144a28320ccc1dd198a282c3098cbd01a6065c176817d19e905d600f8978821b156455f8031000e01dc17085a9143a1564049801f0ce2043454f8e41016f127405b411d88a6121a05fc69b1d45029620f82e280ef02fc0008077017e01ec0528031003e16643388ab512a6265c1bb84af0bda02da05fc11d006201dc05f82a500be00ac78840bf800e01dc01880a502ea103405f4175803e00c40ba829f017f007c2cc89530bda02fa0baca770ab201cc6ed867100c21f744c689890dd62682052c007014905be229889d02c904b618a88c2824b24b40b2407780ee0476003803106ee2872086c377151d034622986870e7d02fe338899704c602de23486530caa1cec2b240a58062287203bc5a90ab22afc0188ab9000e2a3c257801f133e156402780610126071c00081dd0d2a2a7c0b681991ad62b5c2f884a90efd018633882d9059611a2027c69b0d422b5c7798a02809b12bc22984ef1b0500a634882bc800f0f8c014804d00620d145c38007054a328c030807703b20774027822b09c619042f8867105a206741d685eb049101de152802b0439018621d816f0c89001e014804d068a2e1c00381d903ba01842308399017600ac16d811d009d01860188029009a001c0ee8559170e01dc13482af003e0d14338847708ea005c0528061042204342a2853f084a138c1b680b7033a0c241d640b79186256c3ef8a7480c3018410f82a904a232f2030c0d307bd013e2968174800f2e1c1a2804f000e018423a80170435018623083b301a6041c136404f88fa005c1f0402f854609c41b3806e805302ec017804f005e01840e080bf005204b419682a500621a4475780d10ce20b9c230851b052d0186017804f0ab22afc030812d00621c142ac867103ba3bcc1c5877d07221ee40d08361016e0dd40924061825a156455f816d0c3601841c88ec71dc904b6018812d005e017c0e0c2a503ba0fea096c3e3018e00bc01886710e0a0e4405e877d0f7204b40d081dd038200ac00c8265042906860ee855906da049609281b107c104b61c880310e0a1a540ee8d8b0ce206642f8865d14ae0eb43418a26805f0f8c01740f98d2204b407c40c78ab22afa05bca5d14e6298c52f8d1f0a6900be05d8559006201dc0178391016e02fe0638360816f19c417340a58d36230c4d0895b03fa29d2017c02f002e0292026c0bb0ab2013400b8abf014b054c23d404d8ab22afc017c1dd07c100a619a80310ab200a403b802f0d22386404984c3065e3d0430582d506aa1ad4052845c805f00a401780b70ab200c403b8d7d0bda251400f8671123e25244ad80bf09de0e644a9854907120684291894717be0b2401f402f816e1564018802900ee35f42f68945003e19c405f8e9d123e25241cc8953128e152401f8389058e0b245e04029806200bc014804c85cf1664173402f9d3a35f43388599005e0b9e1d28aa914da2a6c2168534805302dc014404d816e00ac1be804c817f054c05f426d8a8a393429f402f816e0774017417184da108410d404f8382013a01cc35d1b2201ac01c40ff9dca03fc0b880091da502ae34884c30155013e015804e85c31a5c06b8d2d092614346c542db81a613aa123c24719e9044e08c84cd096e0e6c08942d780da0a445f8404f809e02ec1be801885ab182c37a8f410d6a05f425f42bd869a2e3a090c1210e0d0a5621e860917f2343a149c549007d09fe000833684e70e24683425384ea1a4411486b515ce1444201424b86f211c20b6c6910c3607740cc414f829e05b2121c96b05fa26a211dc55505d507fe34d877483fb06e44aa41f5852a18aa0f6c2b916a9078630d85f881a31564068415f8ce6057a0efc6831ed100fe34f803e83ab186c6fa41cd858224f4235417f87020ffa0abc507037d0536472830712e504de7028d94823b10ec5914115846a09fa07fc45f0d2e035c29440d58922087a063c0d70183002c08a40b9898e15aa05ac60b1d6102660cb819f0351014e30485550c823c6464a8456804f094c475400d86660cac0068c5b003e02d40a6400d86620264013800d0d22007c02980090172005c08a83b705ce37b435b40b5839a0262029c053003e026464680fe8133009c79e800c80a7003405c801f05ae168a022c1cd061d003619580c118b60cc40298ee3023a04dc00f8027055a030406381df00a609cc05a81a3000e003406a80990089035608e800d0182031c5cf8ef7002a30d405a8444818f0cc40608c5b00a60304063801f01aa03fe15680091c6a03fa063c3310182316c149801f00a6030406380d58aaa186c67c40c1804e0304348801f05a903060f680c100a6001c00a8c3d0755030619881ed05a603040f6801f018f0ab400381ef01fd03060f6823b018d02d601381d500a70cac02982d3004e02d4261801f0182316c0f140c18662092c06080270d220af40fa802700a61a4415e801f000e055c6ff80d4816b014c1698331004e1a4402980c1048607f405a82bd05b6028c0bf801f094e2534156801b11d60e2c12e81ff099606dc0f08c8082ff) (ReplayFast.packedGroup 6 0x19d40f3865d0a4600e449a8c211cf601ec3f5837b0b7e2d140048a4907320e240238b590aa613540fb8cac808f02ec0e24039860a19d40598867110a01ec2048858805f02bc1178120805b25e4023802f11d6037c01684630a2e013c02c87c8805b037c05b840d14ee00e405a80df098602dc348851b081a026c19b8c07197a01bc323802d1e42004c00b8441022500e6348851b081a0e6c53b8675000e2a645608a8907121a1c582803900e6024c562403989861a443058f410d6a0d5427181310dee35ba017c0470152001c01c89191192243448d80b10d36222c05588f9095e00bc231809f11e20374160846b026d0376464867511ae050448b85e304461f5c24381290f82196408d829b0b99027e2f78142805f23e448d869b000e243433a88ff005e01ec37585e311e21ff448b809f05c502ae003890d02fe011a03dc4a30bde10b405f4039808e02b405b80ab01be02c404d807b01621a5c01c8c07039200ac6d980d5002a0aa40d281188137217404d403988c6035c0e4802b01aa3bfc01c8e48815702b405480ab016229dc7458ddb146a34cc5138125143902ae53b867515ae2a7c0558a8f0d361bac3fe87dd05c6027c53740b79d5202b2055c67515ae2a7c1e080ed017d011e4bc804711d5023e07e82d5011e3b4a023c0b7015a037c0238ea90986217453b813d187a035c65e806f0c8e19040168b67022d011e51680b7015a037c75480e718b61a4433a8be1023a03fc4a280ab09c6318463286b5067227cc305804681572db452e80ab01ba178c54e40ff89ca2db407f895314da02ac08680dc823b1a7c5458a7b0d0e0e2427284810f1a07ec14587b2821b178c56640ff8d0e0e2457a83b51add039e0e484f2816b292449a84c3144e0e64197838913d608dc05a8ccb0446293a04dc1a30366030c04d8bbe81bf02a452940dd88aa1a7c10340b7816e23aa05ec0ff163a1b9205bc0b7015a02f47548a7701a3035c00181c90ad502f652b80bd146a031e7458d32817b28b433a80bd0f661eb42748cb1146a283205bc0a914a602dc25d8852816f001c52080b11576398451684e9126a02f405b85ef146a210205bc6751a62214a059c91f060a2092054c5b7006223ac01880a8815b001c52040a9800e290474b804a814f19d44bc409f8be2154c585404d895e13bc375804d15ea1ff43c6878f086a10ac17186af0f021ebc2ff84290a6e02bc36140938a9a05ba030c6730cea260a02fc32d11ad011e15c86ec800f001c01885b111d5010608d8226805f222c47c80e7023a23fa003c031005e018400380411c86017a003c03100be00c40038093149e00bc0238a1d00c201040ee8393013e28b400f8e610d360ddc2ef8671123a1f741df877b079a0f94420409f9d3e009428183d719ea158450540938062010414f805e80c300c402f8041081a00c40038041053e293c0238a1d144e00bc0308a2d003e398427b85df08a619c469d8841198a17c40494061853e077434a8061013e184c30a80a705823a22053ce7706d60ecc112409f8d2a33142c58e691d1e3b22049c68302e501865258060808f011c053831708be07740098170808f011c018805f000e077445387e70696037203bca490b3e294a023c03100be00c4017804704ea387c138806f0b52294c3088cbd0151011e00381dd0062007c51386711cc2011c5278077145a13dc22d8d3b1082054c0b880131e7d011e018801f000e289c730868303ba1a544f586a1005e19c414f8555008e294c51685e50eea13dc22d8c370f1e0eb419c85f105da0e142c940498092217a03bc1dd08c201841128283099d01861768e8f0499011e0ee86950aaa1fbc335804700d21424112847909b5011e2aa81dd0d2a037417682d706b900be018805f006228dc338802f008e010414f804f149e376c2ef87750f6e1e0c018801f053e293c2ef89790c922872023c02f03ba01041c98047114e0d241a5826b197a00247884047805e0104018801f053e117c0e08046809f07741c9813d0fee18442618cbd04ee190c0488f10808f293c4bc854b0d3a27ac0f68934805f001c00f80310ce2010414f8a4f0bbe013c34e8ef3114e398419c802f008d013e020802f053e00c41c5801f000e293c2ef86710eea1edc3c18979009e21cc3248860805f001c34a81dd005d011e3eb8d29008e013c65c898c809f28743948a26808f21cc3578866808300c437c402f86de19ac744400780ee00bc16080071de600a40ed80c704ea0104160834d013e3194288806f0d223d040568239089e011c0994007805e0cb4027802f058201dc003801f0062018404980d705be1b2c1fe850b087614f2049c0df016617b404940b38b32254a049c3770ce2166454d8997016d0186063804f805e0cb403b82e1000e007c0188559009e0a7c0cc8ddb0de2024c030898912fa127425240619bb6156403986710efa1dd403087b90e9e1e0c2fe860305960342049cddb0ab201cc338898512862a343be81b91c1d013e01788a706920ce434a8c0700ee0b840038031143a05d402780b3086e0ddc2ac80930ce21dd43c1874f01a2018416580af010e08b4188864f1c0e150a059c559012619c43ba87830e9e1bc406880af016503462388c7508a63842027c5a9009d02ce1978310805f00bc053c03100bd022e24e80d0805f022c0e080770116)))) (q (q (ReplayFast.packedGroup 6 0xf3c5be8519126e32f422083ef0c823c3441782190056048a034ca770fba20ac3c38a13152a2fd45594005865a00141e980638472354c5d84005865e0c7c19184dd1caa137c230800507e60fd421e8439088201fc1b68015001601a42f88b9702f6147453b85af022203cc03140058646137472a8dd3000a00441db406989be199c33184dd16161adc57680691cad02fe00389b68127039402240838d0613bc229849b0d3619cc62a8165017e1f741d687e302b6020c3c8840104fa1d2c24140458126011205ec0071331021e2a685fb010d02ee283818505221ae2043c5e304460aec04340b983de370405c820b04022cba05ccb3f040a320a05bc4230d66080a05ac4c11a8102ce26083d4815b051430f83b68157167c4cc40a98d0a0cf417d40a78d3619c40fa40a5800e03aa04fc6751e91026e344868113b5024e00f804c811f001c63f4089800e090c51340618ce20182043c33d063101ee00382f880cb07e41068b3280c7206440b881f014a205202fc337039e0ca202cc00d0d220be2027c007001a0be2026c0070511012648b89130bb61eea022c007027100c60038526805b08dc3028f170479009e03287028047018c6a740218cea3a02003c021000e25fc0114021800e008401380130089009e003802102c20112010c103000f008419a802d000e009c52a8899004100b6003804f004e295402c802700f600840038a5501120e24343802d010e127422980310b4a013445588d106da02bc741877f0f16121406280b903621c9402f402d8042012401640899cfa289a043ce791439020633780a680f705345244077801600242b7405788662bd2027c0271b2901360e5856e8093072c26440478cce2f92016c027000e2952013c0310042009c01a80ac804f00840118f3303860ad403b4023800e00c45204021806200b4024802100461a4413a8047019a09a45138a1d009a1fac01381bf02ae03e42718a2d11ce375c6ba872c804f01240168047126a01343f585ef0042008c1348a1d019a289c0cd802714a6013c2e18ae10be210946eb86cf0f09013e024802d008e28b434f8021004609a450e804d0fd624d42f780cd144e1fac2298086809b00b40108023015a096c0268da280470084024802d009e365406b819b00463b4a027c021015a01240168047016224d46108a2714a61a6c2f4804f04d21fac5ed8a1d0fba1e1c6eb404f8092011c056802101623a6c49a8a530bd2308451386830d36015a023c0491b2900860168021015a01246ca8047026a0cdc160834d005207340ea8c12808f012405680210d220cdc1a6802915ce0a3c03d402180423a6c0564021809202b46ca80210d2e035c7ab84f5009d0086024802d015a365451388ab126a00840238545084a10f43f585ef010228741b98dd71b7e31ca040c43b088610f421280710a7e034c084852d07220ffc051833706da0acc040811b0aed021e1b9849d0df9011e610819d0d3622ac49a82ad004e294c2f48545084a021c3f58b8100762b8c3d982570fa206c4023863a810f24d452985e9144e015e09f8bdb143a12745288d668043012401680ad1b2a308434d88ab126a015c0108425087a1fac0438bdb0b8a2872043c19f032e10ec037853b066e0b041fe80811ece04cc22782ed1496041c23b40818aa60452010c02d0092365402b819f032e289c455893501023d2c3f5803b0c8e3a341558e2b05da292c6ab81070736008423b810a8103067c0cb8079010e3a341558e2f0101021e0cf80790c8a300435380991c76020619b853d16d21f0a02bca530b6e015a03dc1e31e6a0d0417740579226167c48c4049815a3a5c02b802d019a02b403b80571d1600b40588b87092a03440244057815a00b403d81e91d3602b403d80b7005a02c40408089143a015c48f898912fa2684229849d0bde1a6c6f0405797b628740588347010e25145508a5d116a1a6c2f78373007602bc3ee83e904661e1c1e3811b09be015a043cbdb143a024c0438d331bb62c3c5ed808e810f02c45ed812b0362026c34d8657010e04b204dcb0f011e17bc5064093961e28744ad849d0d36031c528408f893a2942044c3dd00fa331409580990c1a0f4c0c7824681030f34024407b815a3a5c03b404d84a610fc6d44049908224d455d80c3036600ec0eb80050112003c10f40478256020201bc69f09ca1d62016c031146e00b4054803714a6316c01cc5a5149100de4bc802d03ce037c05680b11b2a24d461088ab0d3600dc34b80d71e8e287404f87eb188a3d6c1608336806f00b405681e7060a00dc01c8e9b149100e633a8935184239ec03d87eb101e20346ca804d143a11841bd80f0806f25e4054802d007202b434881e714a6130c62d8d95126a28b452481b5008e04f461e826701ae01bc4f584f50dca287401b8193011e239c25687eb08820122047c4c3187a04f403782670d22023a01bcd95115624b40658f5d006e1d42023c6750fb639ec272845b1b061e343ca86d51a2e046c1e3804713d60ae401f854d1ca2239a023c69105820d340148f41089d00e64bc80df015a02c401681e70072011c0498d95184228b44558a1d10e200bc62289eb05823812049c85d00b33d5c06b8003009f15b406580c0808f02c432e852314ee24d449681b517d2004c64b4039805a02b40f38039017a365201cc0ad005a) (q (ReplayFast.packedGroup 6 0x15a4780805101060db40f2846d0efe1e1c3c580a1017627142b18a9c81770e246c18cab09ca15cc32f89c881432a544e68aa301762ada02bcad31572276454f8aad0a9a0adc01f402381a2008c34780f90d1a29240068bdb0d22028455c89d9153e2b2402b8aac814302843478be101f21a3452480f30d2219dc330860b1d56174c69383c70832010c1c480cb160a32ac68a89cd01fa2aca021c9c515262a6415b869f0085032e1c480cb1af22c146558aa7139203f62bd8377056e1cfa050c0f90d1a29240068bdb0d221a3c5098a7b137e29f45448057856e0a4a011c68f01f21a3452480f3001a2f6c3488057142629ec4df8a7d056e008c1498a888047284c53d8a7d09ca18d405086270866344c0118d1080af1a3c006808901e61a3452480c5145a139402b40fb8cc2198c58586b1054d03e6006897881e71a3c53b40bb8a9a02ea078c6b908461ada077c4c5005a23aa075c03500f5039e047801f005a236a072c0dd00de06ec32082830d6d037e754804e81bb185c20a821281a30a640274087801a023a041c01f011d01f6068808280a703446cb4047808e0da201ccef9149100b606e8301005a16dc529402d805a037418081f2805b0374180807d12f20cc406e8301126a003452b802d163a04ac1958a49149e021c4f5402d81ba0c0449a800d14ae079c00380390656014c1ac8b3113d600b452782bb0eda088c579403981ba0c0401c40dd8b7202fa03ec1e700f9035e2f182b9042d005e305801681ab09a402240d38bba3722068c80f000e034440388050602007c40140d1901e001c17e880681971394692845b0d0e0e242518d22818f00342cb85a70172316c05e40c5801a006204dc4b10136263a060c1c300f502ee34f853081172c0c04540858d7e021205bc01f016d02e6003849e816f001c07d40ad800e26e204dc007176d02560038bb480ff0c6c0a8407d800e367a03bc00710d101c634f84e680cb17bc63940638bc20f92030c3c7081d005e00b812a80bf15340b14019800e04ea008c6750bd21f72007c18b02d2001c007805f00220064007405f801a063428381850cc6136476b80450b02066c75b40198c2e0d940224011801e141c35c86bb0cc6185c30c8ed700322f3a007cabf0a0e003c26e84d902d6198c35c8321071d003e283800f030a1aec3318ed7008a004419080f48023066c1a78eb6801f000c20e800f0c5a01140cf81970451003e20e80bb0c4619841eb800f17963c942b4400f801e00442b6404d8a9608b2024c44515d100961c48a9c800701940018049004a0d1c26c800700ee03bc022404980fa01947458dd918d21502005c01b047d002615b808a8007000c032853e8007000c00485131e02002c08486468017000c00485110a2632f2004c0b10092000c0048e8b006a018c00f806502ee05f40bd8337065219a400585688093000c00f8e8b0a1e142c28680b1006a018c024864708860134099807f04fd013600180490c8e01f428584430c82143c03786150be23a2c2868035003e138c04a8d331492026c5c38a5717b60eb2024c0030a16143c65e400380060194026807b001a00240bd8070801338c47138d5480073a2c74d850d0a1624dc03e80010a1a3a2c74d850b00c2138c0048397000601dc0248567076d012615a80b91a660122001ce9b09a2143c0848285012a000a004c0010a1a02c42878e8b1d36142c032856b0012017c320809502ce000a02fc56b0406017c1698119009901862f8863f0be20c2404a843b0886018471580ad000701f42868e8b1bde01ec05b827b09161234001856b059e19b205bc58d149208fc2ba40ad8876013c296406180c237fa04ace8b003501f6174806580ca14ec77e40658a7a019404a853d00ca10ec35f864080cb001c032405f80c6017a032c045032e066c7458cd10a7a02b421d807d016e1aec320825900122e0c1308cbd00be0cac00d8b3100ca23aa02fc13300bd02de03e8e8b0a7a072431e801b00123804118407d80fa01142b586691e750126024891a80fb02dc03e8efc816f14f403ec0450876065c0cf807d00dd02b6634819080fb01ec15080d480f3001c4c540698bde1dd2030c33100f500660cf8044802f09e47584005865601ec002801707a601a200bc07900fa0014196832b146a321c030800f002e002400d801880ff0ff43e14019879e03042a383f7084a138c039801900fe14646ad83b680fb01a40024079800a0cac2c08069802e003c1fa40059452001200acdc3065100160028069002a0cac03d406987a63cdc2eb812f0c1e06a425f81ae802b00540348f0106a20a32034c015000a01f403482a100f212fc21c812f015a137472a852a80d3001400a86410c8e01a40568ebf097d02b60978cc9096501a622081bd0522137409784be8033376c3eb8d2914922364527882b12422a0a00ac00506560f3c2c084d7002a1604332832902fa32f403f80b70c810056002832b0b02135c19783cf065a01a4080807f0a1205f40bd851905ca0ca400c80ad0017005400580c3821e0112056c519072a02b200cc01b0c8e0fbc1f6804500560ffc039801914ee028c127825c80ff11fc65e887480d3155c195858109a60f3c196866d058203041e7893707da125400d84e3186201fc6ed83ff00d1030628e8f0108fd01a60398937084a01a203fc4d309ae) (ReplayFast.packedGroup 6 0x3cc08382c5170e042408382b7010e001400382c5008a01ec06b80ad0d3603c403c80530e9e0b340d881b900b22c74015828081e3021c0028107058a02b434d80d700f6041c00380f0824328d402c40f1946a01640dc800b0245021e0438121020d008e33a87750e9e0b340d88022810f001c06b8087020e0b14056810701e603262f48675058a07fc3a78b87056e042416681b10372016458e80c38b3e0442043c0f301ae041c15b80b9170e021c2f480cd01861a7c0788da1090d030e16285e900322e1c04380af0cea01a408c805b0106046c1e380c900f2022c0c4869d0fae1dd43e0874f0eee0b3408881b10372030a064c03b01920f9a091c6750eea1d3c16682b701e5041e19580fa809b0624083804c82430b1405e411d8d1a044208bc77d02561de40d883e7041e095208ac0bd0227179c03c4017802e01e2072c37301c9017e2f8833f0452044402f8188821f007c009409d813a19b207cc5f7022103c622a8086812f107404b40e5895e247206fc3cb031103761bb805881872c7402c401b8442006c37940b7812a11da058c3c71952044204ec4c108c9025e26083d88097136c025409189be012a046c4e1009502161e9804a80d3118c02540518bd60142029c67500d100d6016805280531a847b6402787c60112012c0050161008e5b7836d0139005e00f80b6802700b404d400b8bda035a002c005000e005a002c1170016013c002802b0089001600280dd0c8e021402780050c8e0aa462d8023050e086c00980c302f20392011c691069a03c4002820918ca0b943238cbd0986316c0f18028800b001c0028c5b050e045c005c02301be044a002cc5b0222001408a8a35009d001600281171bf5001608b800b00da1864716834f0d1e1aec2928005004d002e0058eaf03e2025c6db400b801600d404b8024806b062425f811718b6044400681bb1b6e39ac42785750d6a008c046804b079601e2005c117097e316c0068091037636dc735884f0d6a04440118575011a002a012c21d009d005e0128189002e044a012c035004a178c06b4025804a044a052c115022101ce00680fa804b040c01a8c5b022215342dd800d01be00245ed802501f202940878072804b037c06b8c5b022200345ed8009004900d602780350227016462d81128233145c025411798b6044400181158b320162089c599022100e639680888037006c01c40bf803602fa088c01b1491043e00d899a821b006c1e0410b80362cc2084c01b1259041e00d8dda820b006c4064103803627aa080c01b146d03fe00d8a5281fb006c50640fb803625e207cc01b12bd03ce00d89b681df006c4a140ed8036252206bc01b1269034600d895a8197006c52b40c78036249a05dc01b124902e600d88aa816f006c47840ab80362512052c01b123d028600d88928137006c475409588c2012a045cf530095020e26c804a80ef2dd402540738576055202dcb7d00950166052801f013500fe05b8088801f003c025401b807e16cc05e8059003600fc15a85a100b602e42a98ca90c1209bc749405b882200fe00d801f0b7216cc01f88e880b316b4258801f0149015e08281e102d900e62f885f70071012e025807680a30de41ce824a8097007c01688de80870b746fe403f800e007c11d80ee80630cc407540258a9a035a004c00901f2002401285ad001a25c2012c0230d221a340068003015600c2004c025001202540638008804b00240118003001a1a4434682fd015626c2004c0090cc20d0a004c0250046010c3058cc50d1e1a3401280430cc2182c2e984190d223aac693803f1492021c3788383071232945808d090af6166400440438d1a2afa004c9d100122a62012c68d00360094524800d0b32026a012c0250046000c019c00d0179008e01185ad001a12c401180d10035008e01180258d1a012a011c00d011e01640118025008603ec0288ad30d3a00ca028c0590046009402180fb000a0e2c019404381f61a345248a3500ad00ce07c8043056e008c01280fb01e61a3c33b866100662a740ac836d0ad20ddc562403381f2010c011802501f601643468a4901e600345ed868f0cee198402885df0bc60adc02d845302b2197c1b687870ad211bc03980af0065016e54c8eed1289014615b87bf0ee5009601280438d2226da012c087007e1a345248661004a15a4068836d008615345274025807e03e415b868d149203cc012854907061bc4045404388a603e415b80f30cee1cfc34e8a4e804b00fc07c8025056e1a3452480f3001a2f6c34786610086182c2e9841907061bc4139404388a629240c387731589009634781a70d1a2924012859f151d009601f8043004a03cc22980f9056e1a3452486910d1e19dc028873f073211141e08d111e6215f465a405181e611141e08b06804b03cc01f804308a603e415b868d0d1e19dc524844507820e646888b0700b60092021c03f08a603e415b80590d1a29240068bdb0cc20db475680ed06e61dcc59d8a70807f1a3c006808880471a3c07c868d149203cc348867700a200fc0118599156500fe5f0804314f5008e3468a490046014402b803f0d2216644e840578a921534562403f81f20adc028802315561a3c5f0868d149200345ed865f0f0e00fc53e8bf5154d0146011868f15562f8407c80590d1a2924079800d17b61a44330859f00ae))) (q (q (ReplayFast.packedGroup 6 0xfa00cc1890d3a036200bc00d17b6002c34e80050fba1e1c351875301f60424073810305723d7400381b101e60024238877306da04442c880dc8013003407d80e708a61154004803e802b062434e80050016039c33980cb017217d400c80fb01a61fe400a8017000a1a74084800b065a00ac06c803e8033007c2db809a802b02bc33987dd0f0e3b0c5ec8651022211c41b68b4501e20162002c007065e002c001803702060054085867501fe03cc0658685000a03e47614015806e000c4ca8015066a035a00ac00b006e040c00a81890482060c06140158cea1a843be86e70fae1f04000833501ae00b404d81210372038414e40058d0a1a843eb8ec30eb617c42fa8e63003a0622001c0190006016408780fb004a040c00280cb0d3600545ed800b0f661f5c3fc875b000e042c03d80f319161a141108ec30be200a411686ad009900a6001805903723d3c06b4019817e002c0878bdb01ce00140658025020604040498019007e1a6c3d987f9067a02a40148dd100d2046c271804a804b0014065869b021e03ec073801500160cb4015803f08a60094001825f020100960058059065e021c05f4015821e039c00a80d701d6037200bc0070215005608780fb04820014065869b01ce0db45ed800b002e04243518753002a040c015803f0296059200ac0151eb9005e00b80e68033077c03e401786ee009402c4015836206e42b78058802706dc002859b07d202c4026400b802a002c016801301fe00c402c85eb002d004e01680d70bde005a005c04101f600f4005803b062600cc003810b006a004c02c85df031200640478da1066a0ddc05c8e83005e109c3bf80f3011234a438b808a80830cc4005403d8066032a01ac035002601642ef8189087a0ba402280990c7d00ee01a801300b2177c0c4803b00160a54052400b8026002c02c403b8066004c02c85ed022a03bc0688929018e03b41bb802b0156114c57d84ef0efe001c694878b0176010c3574035802600d406d4033802a00ca01cc10f01f500de19980fa802728d40094035802a0cc405e40158bd2035c00a833101f5005600a82c5022500562f280590bba06242a98bec801319d40048001000a00d40c484f9020600543b286a30bba03fa00ac119002a016a01ac1190115005602086b88003003407d80010a5e00142228033024610c401c8b87001a005418986a1020e19d404f87090fa21e6c01a863b0b3e16a42f8811100b21a342a885890b16356c15f8189175a00dc02383cb1a4a333411180aa806f2e1c6ad80951ba6020a01ac107001a005400086a1024619d43eb875b17221de401c8b870066001c04484a3006e0c9c3ac809509c613c4276810501e6020c03b83c7023607ac7428129048a0cec01a4039801a03ec00a800d17b6041c000852f0d4a00cc002810d0072062403c808f0d421f5c3ad87750f061df43bc80e5095e0dcc19387591d06103c1f58afb0dfa057403a84e3078e0f2428084510f4202346e5811b1df600f201cc00d00f200345ed80010066005418986a10042154c095808f01820dcc03080f6804300cc2d480588003001400680bd004200040628189007601640068c31002a048c00783cb001a1a8402a8ad90f2617c42f985f902221fc427180388077003403c8335001e003400a8189020e00ec088804f008f1544350877d01821de42b6836d085e018a01dc00f0796003400a86a1020e17cc3bb87c717221df4050864b03a50086000800d0032035c0398189001e00541118107001a2e4401087c7067200ec2e58078807717c42f9811d0d6d000600680c50076000403d801500b20c4c02b859502210006006803b18620164062800f000e0054350810701f60ae40a78001022201fc0e880888077031401d8553001e011400380150626033406b8047001a0024161809c8077031400a83130482154c0078b3b01ee02cc05a806d0a22188407a8540802b003400a800f003200cc02480150206041c0068115065e013c3ee87870ef61c4c091802b01ae022405c803b07ce0f1c0288095016e051c0484051811e04242144015802a02e41978102802b001c08a8103005601240838015009e01cc019805d01ae1f743bd877501fa00fc079806500a2116c5a5855d00b1017621880fc809f00340404015801a03ec079800d0032048c02f805d001a045408380490cea1f743cd804f020600ac02280050562038c05e80890d96116c06f806f02220d3c00a86bb02361c6202fc107009e012408a81030056011433a81230efa1f1c15880e30d96017a02ec0490cea041c3be87c700ce01ac288805d0d6a017c091405d801a045408380490cea1f743898663001211dc29f80a30302035c0a4803b00f100561a7801504520a3c04b805d031100561a786bb002a138c11a80cf0311037e3468e1f067e01bc1a786b680a3045c06f83e68093040c00680fb0d3e003c0068019065e02e408a80d7022a048c197812500b200ec34f800f0cae001407f8051086202540d68048824b048c01d869f001e1a740c48005035603fc21880488067001401940b7814602da091c00d00f104561968102820f0014006811481e319c4761865119d902b6000802b865e00aa043c2b7058a19d434d877501ae04243a7874080a7196c1164051858a035c08480e703720de416687bd0ea21e1c028402b800e) (ReplayFast.packedGroup 3 0x1e4c0008b87007e19ac04a8c3709ee002466d811e8013008402c867100022e1c01f80b9019601c40814007804e0002002c0d50001000e33887750e9e11dc23a80a306da014c1664001800603fc00380050016003401c80e7058a0424004800101961a6c06b80f301b2032401f400181ae19d400380f3056e00040088f650f0e1d3c16681b1037201645b7802306da04040ca800e8003000434f80851ebe030a004c0090d420452004c039000e03cc16280050212039c33a800d00161a8c3ee87650f0e0054196800908e20db459d80dc802b032c19681030036398a006c0150312005c006800b000a04240738019015a)) (q (ReplayFast.packedGroup 2 0xe02c800701fa17ac01080cb00022e1c01f867100060cbc08180050202077c05f4005800a000e06b8059000e03f42f5802101961a6c33880b90006007c04d80a701fe0dd4009400381ae03ec02c81b9000202e400380fd0bd60084065869b0ce20954110800300b2001c07e85eb0042032c34d86710fae) (ReplayFast.packedGroup 0 0x80e9000e016400080fd0bd6000c1968005001202541b74005866a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25612 : (runProg 6 (evenMask 217) (s25612,get4 s25612 0) p25612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h66 h94 h96 h100 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s25612 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3997 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z983 52),Z5583,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1987 7),Z7221,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2847⟩,⟨⟨(R u7 Z342 7),(R Z4899 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5772 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,(R Z7518 u108 108),Z2210,Z2210⟩,(R u57 Z3029 57)⟩,⟨⟨Z564,Z5167,Z564,Z564⟩,⟨(R u28 Z1403 28),Z6603,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2427,(R Z7791 u108 108),Z2427,Z2427⟩,Z3430⟩,⟨⟨Z758,Z5375,Z758,Z758⟩,⟨(R u66 Z1758 66),Z6950,(R u66 Z1758 66),(R u66 Z1758 66)⟩,Z2639,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4755 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5618 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z7301,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2865⟩,⟨⟨(R u1 Z405 1),(R (R Z4984 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1215,(R Z5816 u124 124),Z1215,Z1215⟩,⟨Z2246,Z7597,Z2246,Z2246⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,(R (R Z5209 u32 32) u96 96),Z609,Z609⟩,⟨(R u94 Z1476 94),Z6784,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2446,Z3488⟩,⟨⟨(R Z805 u96 96),(R Z5417 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1820 36),(R Z7023 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u52 (R u36 Z2674 36) 52),Z3752⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4827 u32 32) u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1076,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1076,Z1076⟩,⟨Z2072,(R Z7384 u108 108),Z2072,Z2072⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u66 Z486 66),(R Z5054 u124 124),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u121 Z1274 121),(R Z5855 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z7656 u108 108),Z2295,Z2295⟩,Z3319⟩,⟨⟨Z657,Z5271,Z657,Z657⟩,⟨(R Z1574 u32 32),Z6848,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2504 u110 110) u128 128),Z3531⟩,⟨⟨(R u66 Z902 66),Z5475,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨(R u36 Z1836 36),Z7088,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2726,Z3801⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4866 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1113 94),Z5732,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2115 121),Z7462,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z544 u67 67),(R (R Z5120 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1350 28),Z6047,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2347 u125 125),(R Z7727 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z719 7),(R (R Z5327 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1605,Z6873,Z1605,Z1605⟩,(R u52 Z2572 52),Z3594⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5514 u32 32) u96 96),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,(R u62 Z2780 62),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4429 u32 32) u96 96),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R Z5603 u32 32) u96 96),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u7 Z1995 7),(R Z7244 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2852⟩,⟨⟨(R u71 Z363 71),Z4916,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5777 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R Z7535 u108 108),Z2226,Z2226⟩,(R u57 Z3033 57)⟩,⟨⟨Z574,Z5178,Z574,Z574⟩,⟨(R u28 Z1410 28),Z6713,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2431,Z7802,Z2431,Z2431⟩,Z3446⟩,⟨⟨Z771,(R Z5388 u124 124),Z771,Z771⟩,⟨(R u36 Z1773 36),(R Z6967 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2660 u116 116),Z3715⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R Z4786 u32 32) u96 96),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1046,(R (R Z5624 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2033,Z7326,Z2033,Z2033⟩,Z2872⟩,⟨⟨Z452,(R (R Z4988 u32 32) u96 96),Z452,Z452⟩,⟨Z1227,(R Z5830 u124 124),Z1227,Z1227⟩,⟨(R u36 Z2250 36),Z7612,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3231⟩,⟨⟨Z623,(R (R Z5237 u32 32) u96 96),Z623,Z623⟩,⟨(R Z1499 u125 125),Z6795,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2451,Z3498⟩,⟨⟨(R Z810 u96 96),(R (R Z5434 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z7031 u108 108),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u52 (R u36 Z2678 36) 52),Z3757⟩⟩,⟨⟨⟨Z288,(R (R Z4831 u32 32) u96 96),Z288,Z288⟩,⟨Z1082,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1082,Z1082⟩,⟨(R Z2079 u100 100),(R Z7392 u108 108),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2935 57)⟩,⟨⟨Z514,(R Z5071 u124 124),Z514,Z514⟩,⟨(R u28 Z1291 28),(R Z5860 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2316 u46 46),Z7667,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3323⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5296 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,(R Z6852 u108 108),Z1590,Z1590⟩,(R u57 Z2509 57),Z3548⟩,⟨⟨(R u66 Z906 66),(R Z5486 u124 124),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨Z1874,(R Z7103 u108 108),Z1874,Z1874⟩,Z2741,Z3821⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),Z5740,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,Z7474,Z2145,Z2145⟩,(R u121 Z2962 121)⟩,⟨⟨Z548,(R (R Z5124 u32 32) u96 96),Z548,Z548⟩,⟨Z1386,Z6083,Z1386,Z1386⟩,⟨Z2404,(R Z7772 u108 108),Z2404,Z2404⟩,Z3385⟩,⟨⟨(R u7 Z725 7),(R (R Z5342 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z6892,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3608⟩,⟨⟨Z971,(R (R Z5518 u32 32) u96 96),Z971,Z971⟩,⟨(R Z1949 u46 46),(R Z7167 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2787 62),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4737,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1002,(R (R Z5609 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u71 Z2007 71),Z7266,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2856⟩,⟨⟨(R u71 Z367 71),Z4944,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5788 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u108 108),(R Z7553 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z594 u108 108),Z5184,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R u28 Z1419 28) u32 32),Z6739,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2435,(R Z7823 u108 108),Z2435,Z2435⟩,Z3455⟩,⟨⟨(R Z783 u32 32),Z5407,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1791,Z6986,Z1791,Z1791⟩,(R Z2664 u116 116),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z5632 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2044,Z7347,Z2044,Z2044⟩,Z2876⟩,⟨⟨(R Z461 u2 2),Z5017,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R Z1233 u96 96),Z5838,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2254,Z7620,Z2254,Z2254⟩,Z3254⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5242 u32 32) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6807,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2461,Z3505⟩,⟨⟨Z864,(R (R Z5438 u32 32) u96 96),Z864,Z864⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7047,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u52 (R u36 Z2682 36) 52),Z3762⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4835 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1092,(R (R Z5649 u32 32) u96 96),Z1092,Z1092⟩,⟨Z2083,Z7417,Z2083,Z2083⟩,(R u57 Z2940 57)⟩,⟨⟨Z519,(R Z5086 u124 124),Z519,Z519⟩,⟨(R u94 Z1320 94),(R Z5868 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2321,Z7675,Z2321,Z2321⟩,Z3351⟩,⟨⟨(R u94 Z692 94),(R Z5301 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1595,(R Z6859 u108 108),Z1595,Z1595⟩,(R u121 Z2535 121),Z3569⟩,⟨⟨Z938,(R Z5497 u124 124),Z938,Z938⟩,⟨Z1900,(R Z7124 u108 108),Z1900,Z1900⟩,Z2761,Z3827⟩⟩,⟨⟨⟨Z334,Z4882,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5748 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),(R Z7485 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z555,(R Z5146 u124 124),Z555,Z555⟩,⟨(R Z1390 u92 92),(R Z6279 u108 108),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2408,(R Z7778 u108 108),Z2408,Z2408⟩,Z3413⟩,⟨⟨(R u71 Z740 71),(R (R Z5346 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z6911,Z1720,Z1720⟩,Z2613,Z3613⟩,⟨⟨(R u28 Z975 28),(R Z5549 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7182,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2825,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4744,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1019 u116 116),(R (R Z5613 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2016 71),Z7282,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2860⟩,⟨⟨Z386,Z4969,Z386,Z386⟩,⟨Z1205,(R Z5805 u124 124),Z1205,Z1205⟩,⟨Z2241,(R Z7563 u108 108),Z2241,Z2241⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5190 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R Z1469 u30 30),Z6758,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2440,(R Z7837 u108 108),Z2440,Z2440⟩,Z3470⟩,⟨⟨Z795,Z5412,Z795,Z795⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7005 u108 108),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u52 (R u36 Z2669 36) 52),Z3738⟩⟩,⟨⟨⟨Z247,(R (R Z4813 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5637 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2059,(R Z7366 u108 108),Z2059,Z2059⟩,(R u52 Z2885 52)⟩,⟨⟨(R u66 Z480 66),Z5044,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R u57 Z1242 57),(R Z5850 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2259 36),(R Z7639 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5262,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1553,Z6823,Z1553,Z1553⟩,(R (R Z2480 u46 46) u64 64),Z3521⟩,⟨⟨Z882,(R (R Z5442 u32 32) u96 96),Z882,Z882⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z7064 u108 108),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u52 (R u36 Z2686 36) 52),Z3780⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4857 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5712,Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z7440 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z538,(R (R Z5116 u32 32) u96 96),Z538,Z538⟩,⟨(R u28 Z1343 28),Z6005,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7697,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R u7 Z710 7),(R Z5310 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u96 96),Z6866,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2560,Z3585⟩,⟨⟨Z948,(R Z5506 u124 124),Z948,Z948⟩,⟨(R Z1921 u69 69),Z7146,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2770 u118 118) u125 125),Z3837⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4891,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5757,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7506,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z560 28),(R Z5155 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1396 28),Z6577,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2415,Z7784,Z2415,Z2415⟩,Z3424⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z6928 u108 108),Z1729,Z1729⟩,(R u52 Z2623 52),Z3675⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z5565,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1977,Z7196,Z1977,Z1977⟩,Z2831,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4139 u32 32) u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5584 u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u7 Z1990 7),Z7232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2848⟩,⟨⟨(R u7 Z343 7),(R Z4901 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5773,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z7521,Z2212,Z2212⟩,(R u57 Z3030 57)⟩,⟨⟨(R u28 Z565 28),(R Z5170 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1404 28),(R Z6615 u108 108),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2428,(R Z7793 u108 108),Z2428,Z2428⟩,Z3441⟩,⟨⟨Z759,Z5376,Z759,Z759⟩,⟨(R (R Z1759 u97 97) u100 100),Z6953,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,Z2655,Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z4771 u32 32) u96 96),Z141,Z141⟩,⟨Z1032,(R (R Z5619 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z7303 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2866⟩,⟨⟨Z440,(R (R Z4985 u32 32) u96 96),Z440,Z440⟩,⟨Z1220,(R Z5821 u124 124),Z1220,Z1220⟩,⟨(R u36 Z2247 36),Z7599,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z611,Z5216,Z611,Z611⟩,⟨(R u94 Z1481 94),Z6787,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2448,Z3489⟩,⟨⟨(R Z807 u96 96),(R (R Z5418 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7024,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 Z2675 52),Z3753⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4828 u32 32) u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1077,(R (R Z5642 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2076,Z7385,Z2076,Z2076⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z489 u73 73),(R Z5056 u124 124),(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5857,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2306,Z7659,Z2306,Z2306⟩,Z3320⟩,⟨⟨Z663,(R Z5275 u124 124),Z663,Z663⟩,⟨(R Z1577 u32 32),Z6849,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R (R Z2505 u108 108) u128 128),Z3545⟩,⟨⟨Z903,Z5476,Z903,Z903⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7089,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2729,Z3803⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5736 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z7464 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5121 u32 32) u96 96),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1355,Z6057,Z1355,Z1355⟩,⟨Z2401,Z7769,Z2401,Z2401⟩,Z3378⟩,⟨⟨(R u7 Z720 7),Z5330,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z6874 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2576 52),Z3595⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5515 u32 32) u96 96),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1934,(R Z7159 u108 108),Z1934,Z1934⟩,(R u62 Z2781 62),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4431 u32 32) u96 96),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u52 Z989 52),(R (R Z5605 u32 32) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1996 7),Z7259,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2853⟩,⟨⟨(R u71 Z364 71),(R Z4919 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5781 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,Z7540,Z2232,Z2232⟩,(R u57 Z3034 57)⟩,⟨⟨Z577,Z5180,Z577,Z577⟩,⟨(R u28 Z1414 28),Z6725,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2432,Z7803,Z2432,Z2432⟩,Z3447⟩,⟨⟨Z773,Z5397,Z773,Z773⟩,⟨Z1776,Z6976,Z1776,Z1776⟩,(R Z2661 u116 116),Z3716⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4789,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1047,(R (R Z5626 u32 32) u96 96),Z1047,Z1047⟩,⟨(R u36 Z2035 36),(R Z7328 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2873⟩,⟨⟨Z453,(R (R (R Z4989 u32 32) u96 96) u124 124),Z453,Z453⟩,⟨(R Z1229 u96 96),(R Z5833 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u36 Z2251 36),(R Z7614 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R Z3232 u64 64)⟩,⟨⟨Z624,(R (R Z5238 u32 32) u96 96),Z624,Z624⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6800,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2452,Z3500⟩,⟨⟨(R u1 Z814 1),(R (R Z5435 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),(R Z7033 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u52 Z2679 52),Z3758⟩⟩,⟨⟨⟨Z289,(R (R Z4832 u32 32) u96 96),Z289,Z289⟩,⟨Z1083,(R (R Z5646 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2080,(R Z7394 u108 108),Z2080,Z2080⟩,(R u57 Z2936 57)⟩,⟨⟨Z515,(R (R Z5075 u32 32) u96 96),Z515,Z515⟩,⟨(R u28 Z1302 28),(R Z5862 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2318 u46 46),(R Z7669 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3325⟩,⟨⟨(R u94 Z681 94),Z5298,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1591,Z6856,Z1591,Z1591⟩,(R u57 Z2512 57),Z3550⟩,⟨⟨(R u66 Z909 66),Z5488,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1879,Z7112,Z1879,Z1879⟩,Z2743,Z3823⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5741 u124 124),Z1129,Z1129⟩,⟨Z2151,(R Z7475 u108 108),Z2151,Z2151⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1387,Z6269,Z1387,Z1387⟩,⟨Z2405,Z7775,Z2405,Z2405⟩,Z3386⟩,⟨⟨(R u71 Z733 71),(R (R Z5343 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1680,Z6893,Z1680,Z1680⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3609⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1950 u46 46),(R Z7169 u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 Z2789 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4738 u32 32) u96 96),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1008,(R (R Z5610 u32 32) u96 96),Z1008,Z1008⟩,⟨(R u71 Z2010 71),Z7278,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2857⟩,⟨⟨(R u71 Z368 71),(R Z4950 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5794 u124 124),Z1182,Z1182⟩,⟨(R Z2238 u108 108),Z7554,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5185 u124 124),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1447,Z6742,Z1447,Z1447⟩,⟨Z2437,(R Z7827 u108 108),Z2437,Z2437⟩,Z3456⟩,⟨⟨Z785,Z5408,Z785,Z785⟩,⟨Z1808,(R Z6988 u108 108),Z1808,Z1808⟩,Z2665,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4800 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R (R Z5633 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u36 Z2047 36),(R Z7349 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2877⟩,⟨⟨(R Z462 u2 2),(R Z5019 u124 124),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R Z1234 u96 96),(R Z5841 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u36 Z2256 36),Z7622,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3257⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5244 u32 32) u96 96),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6809,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2463,Z3506⟩,⟨⟨Z866,(R (R Z5439 u32 32) u96 96),Z866,Z866⟩,⟨(R u36 Z1829 36),(R Z7049 u108 108),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u52 (R u36 Z2683 36) 52),Z3763⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z7419 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2942 57)⟩,⟨⟨Z525,(R (R Z5089 u32 32) u96 96),Z525,Z525⟩,⟨(R u94 Z1331 94),(R Z5869 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2332,Z7677,Z2332,Z2332⟩,Z3352⟩,⟨⟨(R Z700 u110 110),(R Z5305 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1597,Z6863,Z1597,Z1597⟩,(R u121 Z2538 121),Z3570⟩,⟨⟨Z940,Z5498,Z940,Z940⟩,⟨Z1905,Z7137,Z1905,Z1905⟩,(R (R Z2766 u118 118) u125 125),Z3829⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4887 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5750 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z7490,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z556 28),Z5148,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1391 u92 92),Z6457,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2409,Z7781,Z2409,Z2409⟩,Z3415⟩,⟨⟨(R u71 Z742 71),(R (R Z5347 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1723 36),(R Z6913 u108 108),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 Z2617 52),Z3620⟩,⟨⟨Z976,(R Z5557 u124 124),Z976,Z976⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7184 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2826,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4747,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5614 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7287 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2862⟩,⟨⟨(R u1 Z389 1),(R (R Z4981 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z5809 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z7572,Z2243,Z2243⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z599,(R Z5192 u124 124),Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z6760 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,(R Z7839 u108 108),Z2441,Z2441⟩,Z3471⟩,⟨⟨Z797,(R Z5413 u124 124),Z797,Z797⟩,⟨(R (R Z1816 u67 67) u100 100),Z7016,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u52 Z2670 52),Z3739⟩⟩,⟨⟨⟨Z267,Z4816,Z267,Z267⟩,⟨(R Z1073 u69 69),(R (R Z5638 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2064,Z7367,Z2064,Z2064⟩,(R Z2902 u64 64)⟩,⟨⟨(R u66 Z481 66),(R Z5045 u124 124),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R u57 Z1248 57),(R Z5852 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2260 36),Z7652,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z652,Z5264,Z652,Z652⟩,⟨Z1564,Z6833,Z1564,Z1564⟩,Z2489,Z3522⟩,⟨⟨(R Z885 u2 2),Z5458,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u36 Z1833 36),Z7073,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2719,Z3782⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1104 94),(R Z5715 u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2095 57),Z7453,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z5117 u32 32) u96 96),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u28 Z1346 28),Z6007,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7699,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u7 Z713 7),(R Z5312 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u96 96),Z6869,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u52 Z2561 52),Z3589⟩,⟨⟨Z950,(R Z5508 u124 124),Z950,Z950⟩,⟨(R (R Z1922 u69 69) u97 97),Z7152,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2771 u125 125),Z3839⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4892 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5759 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7508 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z561,Z5158,Z561,Z561⟩,⟨(R u28 Z1397 28),Z6579,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2417,Z7786,Z2417,Z2417⟩,Z3425⟩,⟨⟨(R u71 Z749 71),(R (R Z5351 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6937,Z1755,Z1755⟩,Z2626,Z3677⟩,⟨⟨(R u52 Z980 52),(R Z5575 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1981 7),(R Z7198 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2836,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4263 u32 32) u96 96),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u52 Z986 52),(R Z5586 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1992 7),(R Z7234 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2849⟩,⟨⟨(R u7 Z344 7),(R Z4903 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5774,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z7531,Z2213,Z2213⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z566 28),Z5173,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1408 28),(R Z6639 u108 108),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2429,Z7798,Z2429,Z2429⟩,Z3443⟩,⟨⟨Z762,(R Z5380 u124 124),Z762,Z762⟩,⟨Z1765,(R Z6955 u108 108),Z1765,Z1765⟩,Z2658,Z3712⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4782 u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1041,(R (R Z5621 u32 32) u96 96),Z1041,Z1041⟩,⟨Z2030,Z7314,Z2030,Z2030⟩,Z2868⟩,⟨⟨Z441,(R (R Z4986 u32 32) u96 96),Z441,Z441⟩,⟨Z1221,Z5823,Z1221,Z1221⟩,⟨Z2248,Z7605,Z2248,Z2248⟩,Z3211⟩,⟨⟨Z620,(R Z5220 u124 124),Z620,Z620⟩,⟨Z1485,(R Z6789 u108 108),Z1485,Z1485⟩,Z2449,Z3491⟩,⟨⟨(R Z808 u96 96),(R (R Z5432 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1822 36),Z7026,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 (R u36 Z2676 36) 52),Z3754⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z4829 u32 32) u96 96),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1079,(R (R Z5643 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z2077 u100 100),Z7387,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z493,(R (R Z5060 u32 32) u96 96),Z493,Z493⟩,⟨Z1288,(R Z5858 u124 124),Z1288,Z1288⟩,⟨Z2308,Z7661,Z2308,Z2308⟩,Z3321⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5283 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1578 u32 32),Z6850,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3546⟩,⟨⟨(R u66 Z904 66),(R Z5479 u124 124),(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z7091 u108 108),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2735,Z3805⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4869,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1116 94),Z5738,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7468,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u121 Z2957 121)⟩,⟨⟨Z546,(R (R Z5122 u32 32) u96 96),Z546,Z546⟩,⟨Z1358,Z6077,Z1358,Z1358⟩,⟨Z2402,Z7770,Z2402,Z2402⟩,Z3382⟩,⟨⟨(R u7 Z722 7),(R Z5338 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6878 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2585,Z3596⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5516 u32 32) u96 96),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1945 u46 46),Z7162,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 Z2783 62),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u7 Z1997 7),(R Z7261 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2854⟩,⟨⟨(R u71 Z365 71),(R (R Z4924 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5784 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z7546,Z2233,Z2233⟩,(R u121 Z3055 121)⟩,⟨⟨Z583,(R Z5181 u124 124),Z583,Z583⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z6727 u108 108),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2433,(R Z7808 u108 108),Z2433,Z2433⟩,Z3451⟩,⟨⟨(R Z779 u32 32),(R Z5401 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1777,(R Z6978 u108 108),Z1777,Z1777⟩,(R Z2662 u116 116),Z3718⟩⟩,⟨⟨⟨Z184,Z4791,Z184,Z184⟩,⟨Z1048,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1048,Z1048⟩,⟨(R u36 Z2041 36),Z7337,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2874⟩,⟨⟨Z456,(R (R Z4990 u32 32) u96 96),Z456,Z456⟩,⟨(R Z1230 u96 96),(R Z5835 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2252,Z7615,Z2252,Z2252⟩,(R Z3233 u64 64)⟩,⟨⟨Z625,(R (R Z5240 u32 32) u96 96),Z625,Z625⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6802 u108 108),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2453,Z3501⟩,⟨⟨(R u1 Z817 1),(R (R Z5436 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7038,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u52 (R u36 Z2680 36) 52),Z3759⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z4833 u32 32) u96 96),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1086,(R (R Z5647 u32 32) u96 96),Z1086,Z1086⟩,⟨(R Z2081 u100 100),Z7405,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2938 57)⟩,⟨⟨Z517,Z5083,Z517,Z517⟩,⟨(R Z1313 u30 30),(R Z5864 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2319 u46 46),Z7673,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3326⟩,⟨⟨Z689,Z5299,Z689,Z689⟩,⟨Z1592,Z6857,Z1592,Z1592⟩,(R u57 Z2518 57),Z3563⟩,⟨⟨(R u66 Z910 66),(R Z5492 u124 124),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1885,(R Z7114 u108 108),Z1885,Z1885⟩,Z2744,Z3824⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4879,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5745 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z7476,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z552 28),(R (R Z5126 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1388 u92 92),Z6271,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2406,Z7776,Z2406,Z2406⟩,Z3388⟩,⟨⟨(R u71 Z736 71),(R (R Z5344 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6895,Z1712,Z1712⟩,(R (R Z2611 u118 118) u122 122),Z3610⟩,⟨⟨Z973,(R (R Z5520 u32 32) u96 96),Z973,Z973⟩,⟨Z1951,Z7176,Z1951,Z1951⟩,(R u62 Z2790 62),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4741,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1017 u92 92),(R (R Z5611 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2012 71),(R Z7279 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2858⟩,⟨⟨(R u71 Z369 71),(R (R Z4953 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,(R Z5800 u124 124),Z1195,Z1195⟩,⟨(R Z2239 u108 108),Z7556,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5186,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1461,(R Z6744 u108 108),Z1461,Z1461⟩,⟨Z2438,(R Z7829 u108 108),Z2438,Z2438⟩,Z3458⟩,⟨⟨Z788,Z5409,Z788,Z788⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z7001,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R u52 Z2667 52),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4807,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R (R Z5634 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u36 Z2048 36),Z7362,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2878⟩,⟨⟨(R Z464 u2 2),(R Z5027 u124 124),(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1235,(R Z5845 u124 124),Z1235,Z1235⟩,⟨(R u36 Z2257 36),(R Z7623 u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6812,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2475 u46 46) u64 64),Z3517⟩,⟨⟨Z875,(R (R Z5440 u32 32) u96 96),Z875,Z875⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7059,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u52 Z2684 52),Z3764⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4837 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R (R Z5651 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z7428,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2943 57)⟩,⟨⟨Z526,(R (R Z5102 u32 32) u96 96),Z526,Z526⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5871 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2334,(R Z7682 u108 108),Z2334,Z2334⟩,Z3353⟩,⟨⟨Z705,Z5307,Z705,Z705⟩,⟨Z1598,Z6864,Z1598,Z1598⟩,(R u121 Z2544 121),Z3581⟩,⟨⟨Z942,Z5500,Z942,Z942⟩,⟨(R (R Z1919 u69 69) u97 97),Z7139,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2767 u118 118) u125 125),Z3830⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4888,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5752 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7495,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z557,Z5150,Z557,Z557⟩,⟨(R Z1392 u92 92),Z6469,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2412,Z7782,Z2412,Z2412⟩,Z3418⟩,⟨⟨(R u71 Z745 71),(R (R Z5348 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1724 36),Z6923,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 Z2619 52),Z3627⟩,⟨⟨(R u52 Z977 52),Z5562,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7185,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2827,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4749 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5615 u32 32) u96 96) u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7289 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863⟩,⟨⟨(R u1 Z392 1),(R (R Z4982 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1209,(R Z5812 u124 124),Z1209,Z1209⟩,⟨(R u36 Z2244 36),Z7582,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z602,(R (R Z5195 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1472 u30 30),Z6773,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2443,(R Z7850 u108 108),Z2443,Z2443⟩,Z3472⟩,⟨⟨Z799,Z5414,Z799,Z799⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7018 u108 108),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u52 Z2671 52),Z3741⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4822,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5639 u32 32) u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2070,Z7371,Z2070,Z2070⟩,Z2914⟩,⟨⟨Z482,(R Z5049 u124 124),Z482,Z482⟩,⟨(R u121 Z1265 121),Z5853,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z7654,Z2261,Z2261⟩,Z3317⟩,⟨⟨Z653,Z5265,Z653,Z653⟩,⟨Z1566,(R Z6835 u108 108),Z1566,Z1566⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3524⟩,⟨⟨(R Z887 u2 2),Z5467,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7076,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2722,Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1107 94),(R Z5723 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2100 57),Z7455,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z5118 u32 32) u96 96),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1347 28),Z6041,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7701 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u7 Z714 7),(R (R Z5314 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u96 96),(R Z6870 u108 108),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u52 Z2563 52),Z3591⟩,⟨⟨Z952,(R (R Z5511 u32 32) u96 96),Z952,Z952⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7154 u108 108),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u62 Z2774 62),Z3840⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4896 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5766 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7513,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z562 28),Z5160,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1398 28),(R Z6585 u108 108),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2423,(R Z7787 u108 108),Z2423,Z2423⟩,Z3427⟩,⟨⟨(R u71 Z751 71),(R Z5371 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u66 Z1756 66),Z6940,(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2629,Z3682⟩,⟨⟨(R u28 Z981 28),(R Z5579 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z7209,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2842,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4319 u32 32) u96 96),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u28 Z987 28),(R (R Z5602 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z7242,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2851⟩,⟨⟨(R u71 Z362 71),(R (R Z4908 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5776,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z7533,Z2215,Z2215⟩,(R u57 Z3032 57)⟩,⟨⟨Z573,(R Z5176 u124 124),Z573,Z573⟩,⟨(R u28 Z1409 28),(R Z6675 u108 108),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2430,(R Z7799 u108 108),Z2430,Z2430⟩,Z3445⟩,⟨⟨Z769,Z5384,Z769,Z769⟩,⟨(R u36 Z1768 36),Z6965,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2659,Z3713⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4785,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1044,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1044,Z1044⟩,⟨Z2032,(R Z7316 u108 108),Z2032,Z2032⟩,Z2869⟩,⟨⟨Z446,(R (R Z4987 u32 32) u96 96),Z446,Z446⟩,⟨Z1224,(R Z5826 u124 124),Z1224,Z1224⟩,⟨Z2249,Z7606,Z2249,Z2249⟩,Z3228⟩,⟨⟨Z621,(R Z5233 u124 124),Z621,Z621⟩,⟨Z1487,Z6793,Z1487,Z1487⟩,Z2450,Z3495⟩,⟨⟨(R Z809 u96 96),(R (R Z5433 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1823 36),(R Z7027 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u52 Z2677 52),Z3756⟩⟩,⟨⟨⟨Z287,(R (R Z4830 u32 32) u96 96),Z287,Z287⟩,⟨Z1080,(R (R Z5644 u32 32) u96 96),Z1080,Z1080⟩,⟨(R Z2078 u100 100),(R Z7388 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨(R u28 Z1290 28),Z5859,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,(R Z7663 u108 108),Z2310,Z2310⟩,Z3322⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5290 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,Z6851,Z1579,Z1579⟩,Z2507,Z3547⟩,⟨⟨Z905,Z5480,Z905,Z905⟩,⟨Z1871,Z7101,Z1871,Z1871⟩,Z2740,Z3806⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4874 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1119 94),Z5739,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2136,(R Z7470 u108 108),Z2136,Z2136⟩,(R u121 Z2961 121)⟩,⟨⟨Z547,(R (R Z5123 u32 32) u96 96),Z547,Z547⟩,⟨Z1384,Z6079,Z1384,Z1384⟩,⟨Z2403,Z7771,Z2403,Z2403⟩,Z3384⟩,⟨⟨(R u7 Z723 7),(R (R Z5341 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z6880 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2596,Z3606⟩,⟨⟨Z970,(R (R Z5517 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1948 u46 46),(R Z7163 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2786 62),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z997,(R (R Z5608 u32 32) u96 96),Z997,Z997⟩,⟨Z1998,Z7262,Z1998,Z1998⟩,Z2855⟩,⟨⟨(R u71 Z366 71),(R (R Z4939 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5786 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u108 108),Z7552,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z593 u92 92),Z5183,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1418 28),Z6731,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2434,Z7822,Z2434,Z2434⟩,Z3454⟩,⟨⟨Z780,(R Z5406 u124 124),Z780,Z780⟩,⟨Z1782,Z6983,Z1782,Z1782⟩,(R Z2663 u116 116),Z3719⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4795,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1049,(R (R Z5631 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u36 Z2042 36),(R Z7339 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2875⟩,⟨⟨Z459,Z5013,Z459,Z459⟩,⟨(R Z1232 u96 96),(R Z5837 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u36 Z2253 36),(R Z7619 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R Z3234 u64 64)⟩,⟨⟨Z641,(R (R Z5241 u32 32) u96 96),Z641,Z641⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6805,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2454,Z3503⟩,⟨⟨(R u1 Z823 1),(R (R Z5437 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),Z7044,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u52 Z2681 52),Z3760⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z4834 u32 32) u96 96),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1088,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨(R Z2082 u100 100),(R Z7407 u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z518,Z5085,Z518,Z518⟩,⟨(R u94 Z1319 94),(R Z5866 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2320 u46 46),(R Z7674 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3335⟩,⟨⟨(R u94 Z690 94),Z5300,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1594,Z6858,Z1594,Z1594⟩,(R u57 Z2521 57),Z3566⟩,⟨⟨(R Z912 u81 81),Z5495,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1899,Z7122,Z1899,Z1899⟩,Z2757,Z3825⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4881 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1135 7),Z5747,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z7478,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z554 28),Z5143,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1389 u92 92),(R Z6277 u108 108),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,Z7777,Z2407,Z2407⟩,Z3412⟩,⟨⟨(R u71 Z739 71),(R (R Z5345 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1717,(R Z6897 u108 108),Z1717,Z1717⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3611⟩,⟨⟨(R u52 Z974 52),Z5545,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1954,Z7179,Z1954,Z1954⟩,(R u62 Z2792 62),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4742,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5612 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2013 71),Z7280,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2859⟩,⟨⟨(R u71 Z370 71),(R (R Z4966 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u32 32),Z5802,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u108 108),(R Z7561 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5188 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1464,Z6755,Z1464,Z1464⟩,⟨Z2439,(R Z7833 u108 108),Z2439,Z2439⟩,Z3469⟩,⟨⟨Z791,(R Z5410 u124 124),Z791,Z791⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7003,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R u52 Z2668 52),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4811 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z5636 u32 32) u96 96) u124 124),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2058,Z7364,Z2058,Z2058⟩,(R u52 Z2884 52)⟩,⟨⟨Z479,Z5042,Z479,Z479⟩,⟨(R u57 Z1239 57),(R Z5848 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z7637,Z2258,Z2258⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z5246 u32 32) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6814 u108 108),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2477 u46 46) u64 64),Z3519⟩,⟨⟨Z877,(R (R (R Z5441 u32 32) u96 96) u124 124),Z877,Z877⟩,⟨(R u36 Z1831 36),Z7062,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u52 (R u36 Z2685 36) 52),Z3778⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4849,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5652 u32 32) u96 96) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2091 57),(R Z7430 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z529,(R Z5113 u124 124),Z529,Z529⟩,⟨Z1341,(R Z5872 u124 124),Z1341,Z1341⟩,⟨Z2336,(R Z7684 u108 108),Z2336,Z2336⟩,Z3355⟩,⟨⟨(R u7 Z707 7),(R Z5308 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R Z6865 u108 108),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2556 u81 81) u97 97),Z3583⟩,⟨⟨Z943,(R Z5501 u124 124),Z943,Z943⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7141 u108 108),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z2769 u118 118) u125 125),Z3833⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4890,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5754,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7497 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3018⟩,⟨⟨(R u28 Z558 28),Z5152,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1393,Z6471,Z1393,Z1393⟩,⟨Z2413,(R Z7783 u108 108),Z2413,Z2413⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R (R Z5349 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1726 36),Z6926,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 Z2620 52),Z3651⟩,⟨⟨(R u28 Z978 28),(R Z5564 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7193,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2830,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5616 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z7298,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2864⟩,⟨⟨(R u1 Z398 1),(R (R Z4983 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5814 u124 124),Z1212,Z1212⟩,⟨Z2245,(R Z7584 u108 108),Z2245,Z2245⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z605,(R Z5206 u124 124),Z605,Z605⟩,⟨(R u94 Z1475 94),(R Z6775 u108 108),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2444,Z3473⟩,⟨⟨Z802,(R Z5415 u124 124),Z802,Z802⟩,⟨(R u36 Z1819 36),Z7022,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 (R u36 Z2672 36) 52),Z3750⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4824 u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5640 u32 32) u96 96),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2071,(R Z7379 u108 108),Z2071,Z2071⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u66 Z484 66),(R Z5052 u124 124),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u121 Z1268 121),Z5854,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2262 36),Z7655,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3318⟩,⟨⟨Z654,(R Z5266 u124 124),Z654,Z654⟩,⟨Z1568,Z6838,Z1568,Z1568⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3527⟩,⟨⟨(R Z888 u2 2),(R Z5471 u124 124),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z7078 u108 108),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,Z2723,Z3787⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4864,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1110 94),(R Z5730 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2112 121),(R Z7457 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5119 u32 32) u96 96),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1349 28),Z6043,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7719 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u7 Z716 7),(R Z5325 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u96 96),Z6871,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2567,Z3593⟩,⟨⟨Z961,(R (R Z5513 u32 32) u96 96),Z961,Z961⟩,⟨Z1924,Z7155,Z1924,Z1924⟩,(R u62 Z2777 62),Z3854⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4898,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5768,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z7516,Z2189,Z2189⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z563 28),(R Z5163 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1402 28),Z6597,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2426,Z7790,Z2426,Z2426⟩,Z3428⟩,⟨⟨Z754,Z5374,Z754,Z754⟩,⟨(R u66 Z1757 66),(R Z6942 u108 108),(R u66 Z1757 66),(R u66 Z1757 66)⟩,Z2632,Z3707⟩,⟨⟨Z982,(R Z5582 u124 124),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z7211 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2843,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25612 ok25612)
