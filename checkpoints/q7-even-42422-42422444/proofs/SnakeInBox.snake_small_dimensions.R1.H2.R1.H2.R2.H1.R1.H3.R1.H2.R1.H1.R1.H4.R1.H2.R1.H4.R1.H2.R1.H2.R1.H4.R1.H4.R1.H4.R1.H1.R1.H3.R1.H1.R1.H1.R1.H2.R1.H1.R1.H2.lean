import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919677798285323) (lf 7453250308979743342630) (lf 90117)) (node (lf 58827831894059) (lf 9371999926323713490988) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 138002266128458) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000834017453136196747268) (lf 1117004865827602456) (lf 8781623064364780814404) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1144014369366736950) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1103483073708097556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1810621) (lf 6051198665889813790732) (lf 1810621) (lf 1810621))) (node (node (lf 12282159251) (lf 981870487116922908) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1144030862041055296) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558295504352788506) (lf 1103478676466827296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 720657311219318804) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 136352864600136) (lf 1826977) (lf 1826977)) (node (lf 117111747289283) (lf 9371999943915899535436) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 7969903249436533407766) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 1053928081825431576) (lf 7969930279830390702118) (lf 1597587)) (node (lf 26941055082509) (lf 1144013269854847028) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1103496267042521096) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124990128) (lf 134706147213416) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 131948912312344) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 900822186498523194) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 1130493676490096662) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1040449) (lf 6272568601973985820684) (lf 1040449) (lf 1040449))) (node (node (lf 31337759285257) (lf 116559775957036) (lf 31337759285257) (lf 31337759285257)) (node (lf 851282596235411612) (lf 126450683084864) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832804045) (lf 134700912672800) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 8781623037976501747732) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516209168) (lf 136353804124246) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8412670172895966150788) (lf 9371927891819419615318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243913) (lf 1130514568956166192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 7969759136447480545306) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 17046683672) (lf 8781623050071129653290) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9371999930721760002100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1130493675819008012) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 666607518621007880) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 6715425576528734748700) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1080966172667281466) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1103503964563554326) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 6789149493632830849036) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 112162400469046) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 1117024657037197376) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357382577635406) (lf 1103500666968145956) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3359031) (lf 7453223278585886048278) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1144034160576036954) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 1103503966845255736) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539307) (lf 7010591498306157215776) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205143286557491204) (lf 112155286831128) (lf 7453367412465659838520) (lf 9740205143286557491204)) (node (lf 11216124835161333678096) (lf 1053942375476887606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 1130525561656688652) (lf 6107619411) (lf 6107619411)) (node (lf 8120901689) (lf 6493974564656153624584) (lf 8120901689) (lf 8120901689))) (node (node (lf 99516339626117) (lf 837755299040804892) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 1117002666804314176) (lf 35737953542169) (lf 35737953542169)) (node (lf 103972048137830297584074776) (lf 1130507970409906202) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260687) (lf 7674521155976508391444) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 14227767360) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1144024264971386952) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1103492970520854566) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 7453277321781414592534) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682631049348) (lf 981879282807078956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829174317131) (lf 1144042956669141088) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676909) (lf 1130534361105285182) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 6789194542823244169252) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 954865381221548043) (lf 7969786164642314584102) (lf 286727)) (node (lf 90068884532267569981440010) (lf 819754094670823476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1130493675550572552) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268774) (lf 1130525566220091472) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112160656171140) (lf 1026937269984591896) (lf 8191327257303536304202) (lf 112160656171140)) (node (lf 1482805) (lf 9372026953419035902006) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1103489670777962516) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735103) (lf 6789068428839538032652) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143619768341) (lf 1080949679992864796) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 1053959967663112256) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1103486373048336416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7674593213570546450452) (lf 3211553) (lf 3211553))) (node (node (lf 1564823) (lf 13690994764) (lf 1564823) (lf 1564823)) (node (lf 125907840344261) (lf 8412679184486756958292) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1103500667370799146) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 936831192845123606) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 12080021528) (lf 7969786166841337839658) (lf 872488965)) (node (lf 103915460059301) (lf 8412634130898297126964) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 1130525561388253192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1144040757645852696) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 8486421110491804434490) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1130500273559961622) (lf 119311441748119) (lf 119311441748119)) (node (lf 925793) (lf 7453160222693544607756) (lf 925793) (lf 925793))) (node (node (lf 48930482233353) (lf 128654404042796) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956091) (lf 139646433230912) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 6125039690877872898070) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (node (lf 15503909059) (lf 1080981565830070358) (lf 15503909059) (lf 15503909059)) (node (lf 66528037642313) (lf 1103503966308384816) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 7969903251635556663322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 819754091852234776) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 7449485359) (lf 8043618185729653817398) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 1130496974353940492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040053) (lf 6272568599774962565128) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 8412526031313100505116) (lf 14161240211) (lf 14161240211)) (node (lf 855785096552530086) (lf 8634112156672061128762) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426882121) (lf 1103512760656707606) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 7969849200743446724620) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592305) (lf 9371864833728054919240) (lf 4362592305) (lf 4362592305)) (node (lf 17114587351) (lf 134701181108260) (lf 17114587351) (lf 17114587351)) (node (lf 3440955) (lf 6789149499130388987926) (lf 3440955) (lf 3440955))) (node (node (lf 10773348927598900822020) (lf 131957099724906) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399365) (lf 9371999951612480929882) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234498250) (lf 1103489673596534846) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342703) (lf 7674728328156437577760) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13422895236) (lf 125351036977176) (lf 909828286778523704) (lf 13422895236)) (node (lf 16107577516) (lf 900819987475267638) (lf 16107577516) (lf 16107577516)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 7674566185375712411656) (lf 2089211) (lf 2089211))) (node (node (lf 810733704834072708) (lf 1116978477548437532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 112156629106752) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 1130517866014703642) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 5903651739295679725588) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638229) (lf 15301640256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1859779) (lf 8412670172889455689804) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 1103500667102363686) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 7453313350578433622038) (lf 3195211) (lf 3195211))) (node (node (lf 10847144907794593103878) (lf 1144008871808335916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 9150639028225121796196) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 1103500669115629636) (lf 62129856929895) (lf 62129856929895)) (node (lf 810733698323546123) (lf 7674674287159932289060) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 7674674288259443916838) (lf 286739)) (node (lf 128654404575394) (lf 918833285130879028) (lf 128654404575394) (lf 128654404575394)) (node (lf 121510062301387) (lf 1103478674856214536) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856913489) (lf 1130534362313244752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139271) (lf 981902372551442456) (lf 139271) (lf 139271)) (node (lf 1387139475112869908) (lf 981886979388473402) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 1103503964429336596) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773386943) (lf 7674512144379207122956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619768329) (lf 8855473069064303984668) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 119853210615872) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1103492970118201376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 7969786154746709934100) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 136353133035596) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1080980466318442580) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 1130534359763107882) (lf 16040911075) (lf 16040911075)) (node (lf 3342681) (lf 8781650060673777647638) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409392645) (lf 13422362648) (lf 7674701312056231444522) (lf 1409392645)) (node (lf 97318390243469) (lf 8412670159695316156468) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1666396739890462770) (lf 5903624711100845686792) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 954865382027067450) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 1130507970141470742) (lf 14967038163) (lf 14967038163)) (node (lf 3187075) (lf 6789095450437302304780) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 12080119860) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1144039658134208576) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 1130500274499485732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 7231844335302459260950) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 15435874400) (lf 11476967587) (lf 11476967587)) (node (lf 15436792008) (lf 9371972927815693402198) (lf 15436792008) (lf 15436792008)) (node (lf 1925227) (lf 1103486374658949176) (lf 1925227) (lf 1925227)) (node (lf 3506533) (lf 6789140497428692369440) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 1026919677798285336) (lf 7674755358550294872112) (lf 188423)) (node (lf 4228243495) (lf 8855274924974350483510) (lf 4228243495) (lf 4228243495)) (node (lf 131955422757064) (lf 1103486371706159116) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121147479) (lf 7674521149379438624776) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 819740898383806492) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 9371999934020294885434) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332377) (lf 1130493676758532122) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 972854492306014220) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 12483035194) (lf 1286173) (lf 1286173)) (node (lf 11806208975238511067168) (lf 963880277863219272) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332689952801) (lf 1130496976098770982) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 6494019608349008805910) (lf 3211583) (lf 3211583))) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 1080989262411497568) (lf 14027399305) (lf 14027399305)) (node (lf 16175177963) (lf 1103496270666399806) (lf 16175177963) (lf 16175177963)) (node (lf 3424627) (lf 7969903254934091546656) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 139646432968728) (lf 8781587028970692018232) (lf 221195)) (node (lf 3959857203) (lf 963870382258569270) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1130491477332590612) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 6493992579054663139336) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957683957892) (lf 8633995046589074866204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16644513974) (lf 1117004865827602496) (lf 16644513974) (lf 16644513974)) (node (lf 1117012018962530504) (lf 137999044902938) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 6125039689778361270292) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 16643981376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 1080976068271931468) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 137999850209318) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 7231979443291280621590) (lf 3440973) (lf 3440973))) (node (node (lf 127005875298467) (lf 954857685445673004) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 9372026979807314968678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 1103512763743715396) (lf 69826572574823) (lf 69826572574823)) (node (lf 524299) (lf 7674728330355460833316) (lf 524299) (lf 524299))))) (node (node (node (node (lf 1204357) (lf 10469212184) (lf 8781478932684030279718) (lf 1204357)) (node (lf 1417261) (lf 1026919677798383668) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 1103512765085892696) (lf 7584161841) (lf 7584161841))) (node (node (lf 647215) (lf 119853210615832) (lf 647215) (lf 647215)) (node (lf 101716973740197) (lf 1080966172667019322) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130488178931875862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555359906676926) (lf 8781316788803793485836) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48929945346057) (lf 9372062967922403770396) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 1080983764853276736) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1103500666699710496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 126458065109076) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167502018) (lf 9372062998708729348180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243941) (lf 1130507971886301232) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473755) (lf 6789140494130157486106) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 786456) (lf 7969903260431649685546) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 1053941275965521972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1130488178260787212) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 6789068426640514777096) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 981886979791339578) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1103496267982045206) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7231844329804901122060) (lf 3252619) (lf 3252619))) (node (node (lf 10404224881745549475850) (lf 125356405981236) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11732696719070832541742) (lf 1144040757645852736) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825364418639) (lf 1103489671851704356) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 720658410730946582) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 17046683744) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1035947767908532314) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 1130514569493037112) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 6789167519026456641568) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40133852274697) (lf 102258876825624) (lf 8781623053369664536624) (lf 40133852274697)) (node (lf 62126769446957) (lf 918834384642506806) (lf 62126769446957) (lf 62126769446957)) (node (lf 16107839688) (lf 1130514566540247052) (lf 16107839688) (lf 16107839688)) (node (lf 7986798679) (lf 5903651732698609958920) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 9371765730346996776988) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 981894675969933376) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 1130500273828397082) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 6493929535256949604372) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 136351925076026) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 9371927884122838220872) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738332016672) (lf 1130504672680280102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 7674611229068567592982) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 8043618180232095678508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502109321) (lf 1117019159478976608) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 1103503967247908926) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 6789149506826970382372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 1117002666804314136) (lf 7969903271426765963326) (lf 42334217805837)) (node (lf 12148170915) (lf 8634058111277509328950) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 7969822176946659196936) (lf 2007261) (lf 2007261))) (node (node (lf 10256632912558071889926) (lf 8634031075386093895708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414164371814629418) (lf 1026937269984591936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 1103473178908606496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7231844334202947633172) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615890572) (lf 13422559304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 8855464088253328293964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1130504672948715562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 7674728322658879438870) (lf 3178833) (lf 3178833))) (node (node (lf 15436529831) (lf 1144008871808598060) (lf 15436529831) (lf 15436529831)) (node (lf 128656552321218) (lf 1130480481410842632) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438324303) (lf 1103500669518282826) (lf 69826438324303) (lf 69826438324303)) (node (lf 837764092583575559) (lf 7969930278730879074340) (lf 837764092583575559) (lf 837764092583575559)))))) (node (node (node (node (node (lf 155653) (lf 1053941275965161483) (lf 7674611237864660615206) (lf 155653)) (node (lf 90067113590792198824411146) (lf 9372026947921477763116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 1103512764146368586) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 1144026463994478616) (lf 7969930299621600002122) (lf 112711552835717)) (node (lf 12550824099) (lf 8634112154473037873206) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1130504671472320532) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1126034063100707004) (lf 6124985642184786214924) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118209782145171) (lf 8634058096983858167836) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 981902372551442496) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350227) (lf 1130500274231050272) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490077) (lf 6272631656766815633428) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 139651399532616) (lf 1269911) (lf 1269911)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 1130514568553513002) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424597) (lf 909809595080851478) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 1116978477548142616) (lf 936839988938145830) (lf 1597603)) (node (lf 97318390292645) (lf 7822320306140008218676) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1130517864806744072) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367919390896) (lf 138004682096744) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957261) (lf 136347495694360) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8633977048683239768122) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991345) (lf 6493929530858903093260) (lf 991345) (lf 991345))) (node (node (lf 48929945329673) (lf 119858310889516) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 128649974775872) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 137999447556128) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 5903651740395191353366) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516176400) (lf 139652339056726) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8412670172896167501956) (lf 1026938369496318038) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 1130517867491098672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375457) (lf 7969786158045244817434) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 954857684640038936) (lf 7453313364872084783152) (lf 11074117765)) (node (lf 3288719403) (lf 837769590544482358) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 1103473177566429196) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 6862999529118679597084) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1116994970223116346) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 1130525562327777302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 116560447045686) (lf 12550643867) (lf 12550643867)) (node (lf 139650796044470) (lf 1144046255204073536) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612375) (lf 1130522264732368932) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408183) (lf 7674584207470803320854) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 9371972930014716657754) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 1130525564609478712) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244399) (lf 7453313356075991760928) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205143287027277830) (lf 117653516058648) (lf 7674728341350577111096) (lf 9740205143287027277830)) (node (lf 1450156) (lf 1080963973643763766) (lf 1450156) (lf 1450156)) (node (lf 14430150867) (lf 134699570495500) (lf 14430150867) (lf 14430150867)) (node (lf 16712106200) (lf 6789122469836043321352) (lf 16712106200) (lf 16712106200))) (node (node (lf 117108525670533) (lf 8633913981795782049820) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 1144024264971190336) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441764553) (lf 1103489671180615706) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 14362001472) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 8634103157169387765832) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7674638250666331865110) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 94564442964012) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1117024657037197408) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 1103492972534120516) (lf 15906480301) (lf 15906480301)) (node (lf 3506559) (lf 7969786163542802956324) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548871) (lf 102261024309259) (lf 7010591501604692099110) (lf 548871)) (node (lf 129205167038635) (lf 837768491032854580) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 1103473177297993736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 139654084813034) (lf 134704133898320) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 112161729912964) (lf 1053958868151468056) (lf 8781623067663315697738) (lf 112161729912964)) (node (lf 29140480991253) (lf 9372062982216054931510) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1130514567077117972) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523604031) (lf 7010429357724455305228) (lf 8523604031) (lf 8523604031))) (node (node (lf 13745439023113) (lf 1116978477548699676) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 1080981565829988416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 1130507970812559392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 6494019607249497178132) (lf 3244321) (lf 3244321))) (node (node (lf 1826967) (lf 125358016593996) (lf 1826967) (lf 1826967)) (node (lf 125908377215173) (lf 9150548947436481200212) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820014244) (lf 1130522265135022122) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359063) (lf 8781587010278994346006) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 12214255640) (lf 7674674290458467172394) (lf 1409359877)) (node (lf 95119232770189) (lf 9150503893848021368884) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 134699302060040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 6493884492663606050824) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1144042956669141016) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 8633995063081749282874) (lf 1499191) (lf 1499191)) (node (lf 14967054551) (lf 1103483073842315286) (lf 14967054551) (lf 14967054551)) (node (lf 925761) (lf 7674521151578461880332) (lf 925761) (lf 925761))) (node (node (lf 48932092911641) (lf 136350985551916) (lf 48932092911641) (lf 48932092911641)) (node (lf 35738356211759) (lf 1053967664244621376) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 1130494776941264932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 6272613643467817746454) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 14362935490) (lf 1117010363385905238) (lf 14362935490) (lf 14362935490)) (node (lf 13282196222757368004680) (lf 1130525564072607792) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375461) (lf 7969930273233320935450) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 98960341893144) (lf 7969849220534656024624) (lf 13221798021)) (node (lf 3154468903) (lf 837769592691966006) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 1130500272888872972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007269) (lf 6493929528659879837704) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 9150395794262824747036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530070) (lf 8855473085556978401338) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526426882073) (lf 1130534358420930582) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 7969876222341210996748) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 136351656640566) (lf 14698373275) (lf 14698373275)) (node (lf 4362592289) (lf 954873078608461896) (lf 4362592289) (lf 4362592289)) (node (lf 139652943790294) (lf 1103512761596231716) (lf 139652943790294) (lf 139652943790294)) (node (lf 3473723) (lf 7674593214670058078230) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 136355146301546) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 9372026973210245202010) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234498218) (lf 1130511271360757822) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 8191237162221244547104) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13422895236) (lf 128649974513688) (lf 8781560007372927746104) (lf 13422895236)) (node (lf 1966257) (lf 8043699250522946633782) (lf 1966257) (lf 1966257)) (node (lf 14698602707) (lf 1130485979774369812) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 7969714090555602108424) (lf 2056427) (lf 2056427))) (node (node (lf 954848892909928580) (lf 1144000075715313692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630964) (lf 1026932871938015296) (lf 12416630964) (lf 12416630964)) (node (lf 1117012018962530504) (lf 1103500666297057306) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 15435874368) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 981896875395989580) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1130522264866586662) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 7674674279463350894614) (lf 3244363) (lf 3244363))) (node (node (lf 10847144912192639614982) (lf 900814489917128748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 9371999957110039068772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1103503967650562116) (lf 69826572574827) (lf 69826572574827)) (node (lf 1053928081825431563) (lf 7969822192339821985828) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 548883) (lf 1053958868151468043) (lf 7969822193439333613606) (lf 548883)) (node (lf 128655344107691) (lf 954862082686713908) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306155323595) (lf 1130500272620437512) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913457) (lf 1103503968992739416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385041) (lf 117654187327512) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 102261024358458) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 1130525562193559572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204511707358) (lf 7969660049559096819724) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 31338296188951) (lf 9371981903129110954012) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227823600260169882) (lf 1026940568519524416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1130514567882424352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 7969822183543728963604) (lf 3309861) (lf 3309861))) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 1117009263874277460) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 1103483075587145776) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 1071939182069088278) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 13690830872) (lf 7969849217236121141290) (lf 2483134469)) (node (lf 103915728511117) (lf 9150539922645040398388) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1103464381473275916) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 6124985639985762959368) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 10469507100) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 8043744288718243676218) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 1103489670912180246) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 7231817308207136849932) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893935570990) (lf 1053968763756265536) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 52232909938767) (lf 1103483074781839396) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 7453205264187376533526) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 15704342624) (lf 12013838499) (lf 12013838499)) (node (lf 15436792002) (lf 9371999949413457674326) (lf 15436792002) (lf 15436792002)) (node (lf 61030076604459) (lf 1130507972423172152) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 7969732118148251156512) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 1116991671687872536) (lf 7969903263730184568880) (lf 319495)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 14027423944) (lf 1130507969470382092) (lf 14027423944) (lf 14027423944)) (node (lf 8121147447) (lf 7969669054559328321544) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 7527091322972686172188) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1130494776270176282) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 8781623033578455236620) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9150548940839411433544) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1103478676869480486) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 6789167513528898502678) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565637) (lf 8043600165833586163756) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 1117018059967332448) (lf 14564270217) (lf 14564270217)) (node (lf 15906726117) (lf 1130517868430622782) (lf 15906726117) (lf 15906726117)) (node (lf 3506547) (lf 7969930276531855818784) (lf 3506547) (lf 3506547)))) (node (node (node (lf 352267) (lf 954873077803057176) (lf 8781623057767711047736) (lf 352267)) (node (lf 3959873587) (lf 9371909859828724056118) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248516) (lf 9371864809538799108124) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16644513972) (lf 1144026463994478656) (lf 16644513972) (lf 16644513972)) (node (lf 136354006221000) (lf 1130534358689366042) (lf 136354006221000) (lf 136354006221000)) (node (lf 3408153) (lf 6272613642368306118676) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939732) (lf 17046683712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55530505183301) (lf 1117004865827766348) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7674701301061115166742) (lf 3457357) (lf 3457357))) (node (node (lf 12215181474) (lf 9150539918246993887276) (lf 12215181474) (lf 12215181474)) (node (lf 120410282221763) (lf 9372063010803357253738) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574799) (lf 1130534361507938372) (lf 69826572574799) (lf 69826572574799)) (node (lf 786443) (lf 882795693897973796) (lf 786443) (lf 786443))))) (node (node (node (node (lf 1335429) (lf 819740897712504856) (lf 7674701309857208188966) (lf 1335429)) (node (lf 26941055131685) (lf 1053941275965259828) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1130507969201946632) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 134705073422430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105863934033926) (lf 1053962166686400536) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973740181) (lf 1116994970222854202) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1103469879702585366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040505) (lf 5903633720499123699724) (lf 1040505) (lf 1040505))) (node (node (lf 48932092846103) (lf 98967589650476) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 1117012562409111616) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 1130522264463933472) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7969903248337021779988) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 136353669906516) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 981902372954128470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 1103489672657010736) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 6789149501329412243482) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 15301640216) (lf 7969930282029413957674) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1080962874132398132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1103469879031496716) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7010429355525432049672) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 774704902110019612) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 8634058113476532584506) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1130517865746268182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 7969714092754625363980) (lf 3260675) (lf 3260675))) (node (node (lf 10404368996933625331722) (lf 136351522422836) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819325111) (lf 1080992560946430016) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520526) (lf 1103492970386636836) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3473717) (lf 6272631657866327261206) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1053962166686449754) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 1103496270263746616) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 7969759139746015428640) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9739988966106397196292) (lf 1053944574500093976) (lf 7453340390867895566392) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 981884780365217846) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1103496267310956556) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6051252706886319079432) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 837755296893321244) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 109957605818432) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 1103483074110750746) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 6789077440436839301140) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 139650460008506) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6644392003) (lf 1053952271081799752) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 1103486373450989606) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7969759134248457289750) (lf 3408193) (lf 3408193))) (node (node (lf 1026915284114751620) (lf 8633913990591875072044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 1144040757645852768) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177933) (lf 1130525565012131902) (lf 16175177933) (lf 16175177933)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 80999653353768227677749252) (lf 954875276826345496) (lf 7969930293024530235454) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 9371927874227233570870) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 1130496974890811412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 5534689831825006821388) (lf 2007229) (lf 2007229))) (node (node (lf 10256777027746147745798) (lf 9150539909450900865052) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414164371814629402) (lf 1053958868151468096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1130494776672829472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 7453205263087864905748) (lf 3277083) (lf 3277083))) (node (node (lf 1319067) (lf 125357748158536) (lf 1319067) (lf 1319067)) (node (lf 97926681115943860034904068) (lf 9150611993433217990732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339076) (lf 1103486373719425066) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 7969876227838769135638) (lf 3211601) (lf 3211601))) (node (node (lf 126456052375714) (lf 9150611975841031946284) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491853515) (lf 1103463281693196296) (lf 128657491853515) (lf 128657491853515)) (node (lf 110620845065368920025317422) (lf 1130522267282505802) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 94562295316487) (lf 936838889426518052) (lf 94562295316487) (lf 94562295316487)))))) (node (node (node (node (node (lf 286725) (lf 100059853537291) (lf 6789194543922755797030) (lf 286725)) (node (lf 90068884478223274941366282) (lf 9372062976718496792620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1130491476527284232) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735783) (lf 1130534361910591562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552966797) (lf 963886874261880856) (lf 936859780147445834) (lf 112711552966797)) (node (lf 12550824083) (lf 8855491097756464660534) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237843) (lf 1103486372243030036) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089087) (lf 6272559594774731063308) (lf 2089087) (lf 2089087))) (node (node (lf 14429905047) (lf 9371927859933582409756) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 117654187327552) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1103483074513403936) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 6493992585651732906004) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 116561923440716) (lf 1564827) (lf 1564827)) (node (lf 125908377182403) (lf 9372062994310682837068) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 1103496269324222506) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473749) (lf 7969930271034297679894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106663500726404) (lf 1144000075715018776) (lf 8781623047872106397734) (lf 106663500726404)) (node (lf 103915728511147) (lf 900818887963639860) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 1103500665089097736) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506990543024) (lf 5460866824533992112136) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214731785) (lf 139646433230872) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759956) (lf 9371846811632964010042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110882003) (lf 1130496975025029142) (lf 122610110882003) (lf 122610110882003)) (node (lf 991329) (lf 6789077436038792790028) (lf 991329) (lf 991329))) (node (node (lf 48932092846101) (lf 11543511084) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738356244535) (lf 131948912312384) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 1103512761327796256) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7674539171474529533974) (lf 3244331) (lf 3244331))) (node (node (lf 1319068) (lf 14630518874) (lf 1319068) (lf 1319068)) (node (lf 15503794371) (lf 1035945568885276758) (lf 15503794371) (lf 15503794371)) (node (lf 62129454227529) (lf 1103500667773452336) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408225) (lf 7674728324857902694426) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 94564442800152) (lf 7674674293757002055728) (lf 13221601413)) (node (lf 3288719399) (lf 7379535399074901999670) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 1130494775330652172) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 5903633718300100444168) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 810733699129049116) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1144016568389992506) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 134700241584150) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 119858981978166) (lf 14698127515) (lf 14698127515)) (node (lf 35738356228129) (lf 1144050653250650176) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070935) (lf 1103503965503078436) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418740527108) (lf 131956831289446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 8855473103149164445786) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 134702523285560) (lf 131407411765419) (lf 131407411765419)) (node (lf 3285391) (lf 7969822190140798730272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122436) (lf 119852807749656) (lf 7674755362948341383224) (lf 1122436)) (node (lf 16107577516) (lf 1116992771199598646) (lf 16107577516) (lf 16107577516)) (node (lf 14698586323) (lf 1103512759985618956) (lf 14698586323) (lf 14698586323)) (node (lf 16712106168) (lf 7010483398720960593928) (lf 16712106168) (lf 16712106168))) (node (node (lf 117110136348821) (lf 981870486714056732) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279119897) (lf 963882476215304256) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043093) (lf 1130511268944838682) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 675621314945531924) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230805) (lf 14630469696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 9150611991234194735176) (lf 1663171) (lf 1663171)) (node (lf 15772459235) (lf 1103496269055787046) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 7969786155846221561878) (lf 3490121) (lf 3490121))) (node (node (lf 56628540203047) (lf 1053936877918748716) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1144046255204073568) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855504637150434525356) (lf 1130514570298343492) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539327) (lf 7010591500505180471332) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 1053944574500093963) (lf 7231952430489609371686) (lf 155659)) (node (lf 129205167022243) (lf 837768493180338228) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 1130494775062216712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139654017663206) (lf 138002668781648) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112161730035853) (lf 1117009263874179096) (lf 8781623070961850581072) (lf 112161730035853)) (node (lf 31339638464533) (lf 954865381221597242) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 1103496267847827476) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 31337759301653) (lf 1144000075715575836) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 1117010363385823296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1103489671583268896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7969759133148945661972) (lf 3277089) (lf 3277089))) (node (node (lf 1827007) (lf 126457528238156) (lf 1827007) (lf 1827007)) (node (lf 117111478853765) (lf 9371909876321398472788) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 972859989864153110) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 12482723864) (lf 7969822195638356869162) (lf 2483101701)) (node (lf 103915460059277) (lf 9371864822732938641460) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1144050653250650136) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 9371864826031473524794) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130504671606538262) (lf 122610110881943) (lf 122610110881943)) (node (lf 794689) (lf 7969669056758351577100) (lf 794689) (lf 794689))) (node (node (lf 48932092846089) (lf 139649520484396) (lf 48932092846089) (lf 48932092846089)) (node (lf 69823350956087) (lf 1080989262411497536) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1103475378200330276) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 6493974572352735019030) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 139652607492186) (lf 2886000675) (lf 2886000675)) (node (lf 15436677314) (lf 1144031961552781398) (lf 15436677314) (lf 15436677314)) (node (lf 13282196226605860044872) (lf 134701986414640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424613) (lf 936833391868379162) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7231862348606289805445) (lf 918833285130780696) (lf 7674728336952530599984) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 8486340043499488362550) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461164236816) (lf 1103483073171226636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007253) (lf 6789077433839769534472) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 9371756723147742019612) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 9371981919621785370682) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287332425) (lf 1130491477735243802) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 7969903243938975268876) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 139650191573046) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953509409) (lf 8634031099575349706824) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690018385) (lf 1130534359360454692) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 7969741119849947774998) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 9372063002007264231514) (lf 13490495625) (lf 13490495625)) (node (lf 9224435015574619766954) (lf 1103492972131467326) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359091) (lf 882793494874718240) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1638537) (lf 131948912050200) (lf 7969930289725995352120) (lf 1638537)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130488178797658132) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 720650714149552136) (lf 2056411) (lf 2056411))) (node (node (lf 954862087519248530) (lf 900805693824106524) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136351858475188) (lf 1053954470104891456) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311374647496) (lf 1130522264061280282) (lf 119311374647496) (lf 119311374647496)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 15704342592) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 9371927886321861476428) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1130525563401519142) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 7969822184643240591382) (lf 3260747) (lf 3260747))) (node (node (lf 10847144912193109417990) (lf 9150485875051465343020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 9372026978707803340900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1130525565414785092) (lf 62129856929871) (lf 62129856929871)) (node (lf 11543085063) (lf 7969849213937586257956) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 548899) (lf 125351037239307) (lf 8191183122324250886182) (lf 548899)) (node (lf 1053944578930204834) (lf 981883680853590068) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082829) (lf 1103483072902791176) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210993) (lf 1130525566756962392) (lf 7584210993) (lf 7584210993))) (node (node (lf 647185) (lf 1117010363385823256) (lf 647185) (lf 647185)) (node (lf 1387139475112755220) (lf 1026922976333267002) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406036) (lf 134700107366420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204511707326) (lf 8191020978444014092300) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 48930482233367) (lf 9371999917527620468764) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107381) (lf 1035947767908483136) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1103496268653133856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 14227865684) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 1144030862041153620) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 1130504673351368752) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 6789122479731647971354) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 14227767320) (lf 7674728333653995716650) (lf 4630618117)) (node (lf 103915460010125) (lf 981883681256456244) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130485979237498892) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 6272559592575707807752) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 963872581281824826) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1103492969447112726) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 7969687071156861091852) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719620923932718) (lf 1080990361923141696) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 69825364451415) (lf 1103486373316771876) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 7674566193072293806102) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 16107044960) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 1103489673193881656) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309929) (lf 6789149504627947126816) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 954863182198259736) (lf 7969930285327948841008) (lf 1122313)) (node (lf 7449600047) (lf 9371783759039157452854) (lf 7449600047) (lf 7449600047)) (node (lf 131955422757064) (lf 1103489670241091596) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800663) (lf 675614717875765256) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 8043600157037493141532) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 9372062984415078187066) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 1130496975293464602) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 6051207677487115059220) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 126456320278586) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 981894676372734024) (lf 5033730115) (lf 5033730115)) (node (lf 6510288977) (lf 1130500274633703462) (lf 6510288977) (lf 6510288977)) (node (lf 3277119) (lf 7231889371298733047830) (lf 3277119) (lf 3277119))) (node (node (lf 125906229436549) (lf 837764092986343468) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013061) (lf 1144039658134208608) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 1103500668712976446) (lf 15906726093) (lf 15906726093)) (node (lf 3539315) (lf 936836690403262496) (lf 3539315) (lf 3539315)))) (node (node (node (lf 614411) (lf 963880277192015896) (lf 7674728344649111994430) (lf 614411)) (node (lf 12282405043) (lf 981884780768084022) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1130493676355878932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056381) (lf 6789149491433807593480) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 954848889352650780) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 981901273039798336) (lf 1531963) (lf 1531963)) (node (lf 136354006204616) (lf 1103472079396962336) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162395) (lf 6493974571253223391252) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939724) (lf 112163608428616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042054213) (lf 1144026463994642508) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 1130500274902138922) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490125) (lf 855766399552307222) (lf 3490125) (lf 3490125))) (node (node (lf 15436406946) (lf 8634058105779951190060) (lf 15436406946) (lf 15436406946)) (node (lf 129207314784459) (lf 9372063014101892137072) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 1103496271471706186) (lf 69826438324327) (lf 69826438324327)) (node (lf 15301640199) (lf 7969903257133114802212) (lf 15301640199) (lf 15301640199))))) (node (node (node (node (lf 1597573) (lf 85768349646872) (lf 7674728331454972461094) (lf 1597573)) (node (lf 26941055131661) (lf 1080962874132135988) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1103489669972656136) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 138003608305758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 1144034160575987736) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447589) (lf 1144016568389730362) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1130491477466808342) (lf 1761367) (lf 1761367)) (node (lf 1040497) (lf 6051207673089068548108) (lf 1040497) (lf 1040497))) (node (node (lf 18143619751945) (lf 102266124582956) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058205) (lf 1144034160575987776) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 1103503965234642976) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7969930269934786052116) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976674545680) (lf 119861129461846) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 8412634141899923931268) (lf 8412697199984778100822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1130511270421233712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 7674593216869081333786) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 15704342552) (lf 936842187961401386) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1116991671688233012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1130491476795719692) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9371927876426256826426) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1103500666028621846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3285391) (lf 6789140486433576091660) (lf 3285391) (lf 3285391))) (node (node (lf 10404369013426366930954) (lf 102266795671606) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 140200551866551) (lf 1117021358502264896) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932669026382) (lf 1130514568150859812) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3506485) (lf 6493992586751244533782) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1080983764853325914) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245323) (lf 1130517868027969592) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 6789194540624220913696) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760533807327459983364) (lf 1144016568389681176) (lf 855785091249979448) (lf 79791760533807327459983364)) (node (lf 11216124826914795126800) (lf 100062001102902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1103500665357533196) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 6125039683181291503624) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 7527109337371195686940) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 1026930672914726976) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769369) (lf 1130504671874973722) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 7231799298206673846292) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 13422362688) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1614019) (lf 1080973869248675912) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 765694407004733462) (lf 3440961) (lf 3440961))) (node (node (lf 1026919682161262724) (lf 9371783753541599313964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 1080992560946430048) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 134702925938750) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 6789167521225479897124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000833945388945089052676) (lf 112156629106712) (lf 936853183077679166) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 1080963973644025910) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1103478675661520916) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 5682263784414951669772) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044238889312262) (lf 9371900838335818137628) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1414164371814563866) (lf 1080980466318344256) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 1103475377931894816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 7674566191972782178324) (lf 3293467) (lf 3293467))) (node (node (lf 1319063) (lf 126457259802696) (lf 1319063) (lf 1319063)) (node (lf 117111478853827) (lf 8855473095452583051340) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 1130507971483648042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 8781532967083465801750) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 8855473077860397006892) (lf 1400875) (lf 1400875)) (node (lf 1053962173263995074) (lf 1130484879457419272) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 110621361578709332567638062) (lf 1130525565817438282) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 837768490630152203) (lf 8781623046772594769956) (lf 837768490630152203) (lf 837768490630152203)))))) (node (node (node (node (node (lf 548869) (lf 102258876825611) (lf 7674638259462424887334) (lf 548869)) (node (lf 90068884532267570048622602) (lf 819754092523339828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374758) (lf 1103500669920936016) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 94568470126724) (lf 116554675683352) (lf 8781587038866296668234) (lf 94568470126724)) (node (lf 6863008549520194945170) (lf 9371999931821271629878) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 1130507970007253012) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 6493920523659648335884) (lf 8523735135) (lf 8523735135))) (node (node (lf 117659959222418) (lf 1053928081825988636) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276715) (lf 1026938369496236096) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1130504672277626912) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 6789149498030877360148) (lf 3178785) (lf 3178785))) (node (node (lf 1826971) (lf 119860458373196) (lf 1826971) (lf 1826971)) (node (lf 117111747322053) (lf 963886874932985940) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 1130517867088445482) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 8191291199919214952470) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 11543085080) (lf 7674638261661448142890) (lf 1089541)) (node (lf 97318390292621) (lf 9150485879449511854132) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 6051162634893771505672) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 1144039658134208536) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 8043699252721969889338) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 1103478675795738646) (lf 14564384979) (lf 14564384979)) (node (lf 991297) (lf 7231799293808627335180) (lf 991297) (lf 991297))) (node (node (lf 31338296188937) (lf 126455380754476) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738356244527) (lf 136347495694400) (lf 35738356244527) (lf 35738356244527)) (node (lf 995415378645057692) (lf 1130534359092019232) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3260715) (lf 6051252714582900473878) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (node (lf 15503909065) (lf 1053959967663194198) (lf 15503909065) (lf 15503909065)) (node (lf 66527500738633) (lf 1130522265537675312) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440993) (lf 882790196339834906) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1116987273641295896) (lf 7969822198936891752496) (lf 11074183301)) (node (lf 4228259887) (lf 7527109351664846848054) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1103475376589717516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126034062429536434) (lf 6124994647185017716744) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013756563) (lf 810733701276532764) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 137998776467478) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 7969822179145682452492) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 12214599734) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 8633995070778330677320) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587355) (lf 1130525563267301412) (lf 17114587355) (lf 17114587355)) (node (lf 3391803) (lf 6494001593950499291158) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 136354877866086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535098593321028) (lf 8855491117547673960538) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 129207851638955) (lf 1130534360702631992) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309935) (lf 7231979448788838760480) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13422895236) (lf 6442975256) (lf 7969903268128231079992) (lf 13422895236)) (node (lf 16107577516) (lf 1144014369366474806) (lf 16107577516) (lf 16107577516)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 136905573990584) (lf 7231844327605877866504) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117110136283269) (lf 85768349941788) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023577) (lf 981896874993221696) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043081) (lf 1130514567479771162) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162391) (lf 8781325800401094754324) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 786496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 9371999941716876279880) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 1130517866820010022) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 792716004769005590) (lf 3162443) (lf 3162443))) (node (node (lf 10846928735012479320070) (lf 1116987273641459756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1144050653250650208) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1103496271069052996) (lf 1957999) (lf 1957999)) (node (lf 196619) (lf 7453313358275015016484) (lf 196619) (lf 196619))))) (node (node (node (node (lf 286731) (lf 139646432968715) (lf 7453313359374526644262) (lf 286731)) (node (lf 102266125508770) (lf 900818886352961588) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1103512764549021776) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707908) (lf 1144030862041055256) (lf 1071975465952804952) (lf 918828892453707908)) (node (lf 1387139475112869924) (lf 963872580610555962) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510599237781) (lf 1103500665894404116) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884494345342271550) (lf 7453151215494289850380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 48929945346069) (lf 9371972895929856196636) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 1144031961552699456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1130511269347491872) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 7010555462912068419604) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619568790) (lf 131955086458956) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125907571875973) (lf 1053958868151566420) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 138000118644778) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 8781623039076013375510) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 524312) (lf 7453340383171314171946) (lf 4630585349)) (node (lf 103915728511141) (lf 954862083492184116) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 8043735281518988918842) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384919) (lf 1103486372377247766) (lf 14564384919) (lf 14564384919)) (node (lf 3162371) (lf 675616916899020812) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210772) (lf 100067638165556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576148527) (lf 1117018059967332416) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 1130496975964553252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 6789122477532624715798) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 15301640288) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129730) (lf 9150611998930776129622) (lf 126458200129730) (lf 126458200129730)) (node (lf 13282196226605860028488) (lf 1130534360165761072) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457381) (lf 8781623041275036631066) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 98962489376792) (lf 7969876242132420296752) (lf 73735)) (node (lf 7449468971) (lf 8633913996089433210934) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579145) (lf 1130504670935449612) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 7010438362724686807048) (lf 2007221) (lf 2007221))) (node (node (lf 15944596496403) (lf 6863008536317934354460) (lf 15944596496403) (lf 15944596496403)) (node (lf 855785096552431766) (lf 8855491099955487916090) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769429) (lf 1103472078994309146) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7969930265536739541004) (lf 3178765) (lf 3178765))) (node (node (lf 981886983818403986) (lf 12482773050) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362477601) (lf 9150539933640156676168) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018337) (lf 1103475378334548006) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 8781397859094644441110) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436579) (lf 136355548954736) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 1053967664244621408) (lf 14564335817) (lf 14564335817)) (node (lf 9224444022773874507946) (lf 1130514569895690302) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391859) (lf 7674755349754201849888) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 136347495432216) (lf 936849884542795832) (lf 106507)) (node (lf 3691421747) (lf 9371864823832450269238) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1103469879568367636) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 6272631650169745866760) (lf 2056379) (lf 2056379))) (node (node (lf 954862087049461892) (lf 9371846795140289593372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 1080976068271767616) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221012) (lf 1130525562596212762) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293463) (lf 6051252713483388846100) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 16107044928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 1053954470105055308) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 134701315325990) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 8781478923887937257494) (lf 3293515) (lf 3293515))) (node (node (lf 88859811120685952352403462) (lf 8043699245025388494892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 9371999958209550696550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 134703328591940) (lf 62129856929839) (lf 62129856929839)) (node (lf 11543085067) (lf 7453367401470543560740) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974775819) (lf 828753597881057318) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 98962489475124) (lf 128655344099490) (lf 128655344099490)) (node (lf 121509793849541) (lf 1130504670667014152) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 134704670769240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385035) (lf 1144031961552699416) (lf 385035) (lf 385035)) (node (lf 103916265447603) (lf 1053944574500143162) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 1130534358286712852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204511576254) (lf 666609717644263436) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 31337759301641) (lf 9372026939125384740892) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 1053962166686400576) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130517866417356832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 882786897804951572) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704486) (lf 1103486374122078256) (lf 130857387704486) (lf 130857387704486)) (node (lf 3440987) (lf 7231844337501482516506) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 14630469656) (lf 7969876238833885413418) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1026919677798645812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1103466580496564236) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 6493920521460625080328) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 10469769244) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 9371909862027747311674) (lf 105015777091763) (lf 105015777091763)) (node (lf 999917878962176150) (lf 1130514567211335702) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227907) (lf 6789122472035066576908) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 12080382004) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719620923899950) (lf 1117019159478976576) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825364451407) (lf 1130507971080994852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 7969714098252183502870) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 16643981408) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 1026940568519573594) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098538) (lf 1103492971728814136) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342697) (lf 7674593220167616217120) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271621) (lf 1116992771199516696) (lf 972874283515314224) (lf 13745036271621)) (node (lf 1450033) (lf 900819985864589366) (lf 1450033) (lf 1450033)) (node (lf 16107839692) (lf 1103492968776024076) (lf 16107839692) (lf 16107839692)) (node (lf 8523800631) (lf 8781325793804024987656) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 8633895967397272535068) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 918844280247222336) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 1103478676064174106) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 6272568606372032331796) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 131953878499386) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 8634058121173113978952) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 1103483074916057126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 7453250300183650320406) (lf 3309887) (lf 3309887))) (node (node (lf 810742502000967812) (lf 7527109346167288709164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455598217) (lf 1053968763756265568) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1130522266477199422) (lf 15906726061) (lf 15906726061)) (node (lf 3252619) (lf 8781623044573571514400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 109957605818392) (lf 7674755366246876266558) (lf 1155085)) (node (lf 12550840499) (lf 8486484158687564480566) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1103473178103300116) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 47832447000599) (lf 8412670146501176623132) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 116554675683392) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1130493677161185312) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 6789122476433113088020) (lf 3195163) (lf 3195163))) (node (node (lf 8117414155484147122316) (lf 116561655005256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8486529206778466173004) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1103483075184492586) (lf 1876069) (lf 1876069)) (node (lf 3539277) (lf 7453367393773962166294) (lf 3539277) (lf 3539277))) (node (node (lf 126456052375714) (lf 1116987273641721900) (lf 126456052375714) (lf 126456052375714)) (node (lf 119860459299010) (lf 1103458883646619656) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030076833871) (lf 1130517869235929162) (lf 61030076833871) (lf 61030076833871)) (node (lf 17046683659) (lf 8191264186018032074788) (lf 17046683659) (lf 17046683659))))) (node (node (node (node (lf 1335443) (lf 1026906483658555416) (lf 7674755353052736733222) (lf 1335443)) (node (lf 24741897609229) (lf 1116991671687970868) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124990160) (lf 1130534363252768862) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2214731789) (lf 125351037239320) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 8043681238323460374586) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1103472078725873686) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040481) (lf 6124994649384040972300) (lf 1040481) (lf 1040481))) (node (node (lf 48930482233365) (lf 11543248940) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 125351037239360) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 1130525562998865952) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 936830093333495828) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164750401552) (lf 14362083414) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412670170696942895236) (lf 8634058128869695373398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 1103492971191943216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277151) (lf 7674611231267590848538) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 16643981336) (lf 972870984980430890) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1144013269855109172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 8633850931400998748188) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1053944574500405306) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1130522263792844822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 7969732107153134878732) (lf 3293443) (lf 3293443))) (node (node (lf 10404369013426299748362) (lf 12214337590) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325179) (lf 1144042956669141056) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932668993614) (lf 1103496268921569316) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3522869) (lf 6789140491931134230550) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 131956697071716) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1117012562409160794) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407546245291) (lf 1103500668310323256) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 7969786161343779700768) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205138888510980100) (lf 109955995140120) (lf 8781505964177399201848) (lf 9740205138888510980100)) (node (lf 91882494649641645491191824) (lf 1026920777310011446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 1103503963892465676) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 6272613635771236352008) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 8043618171436002656284) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136281) (lf 1080973869248479296) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426767385) (lf 1103486372645683226) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7453160227091591118868) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 13690830912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1117002666804510792) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130511269750145062) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 918828887084367916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1117021358502264928) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 138001460822078) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 7969759141945038684196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017446539126980612) (lf 1026932871938015256) (lf 7674755369545411149892) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1116992771199860790) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1130500273425743892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941693) (lf 5903624713299868942348) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238822162438) (lf 9371909845535072895004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414162721943142426) (lf 1117009263874179136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 1130496975696117792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 8191075026037589147668) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 131954818023496) (lf 1564833) (lf 1564833)) (node (lf 125907571876035) (lf 9150621000632472748108) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497681061) (lf 1103489672254357546) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342673) (lf 7674755344256643710998) (lf 3342673) (lf 3342673))) (node (node (lf 58827831877675) (lf 8855491092258906521644) (lf 58827831877675) (lf 58827831877675)) (node (lf 128657491845314) (lf 1103464381204840456) (lf 128657491845314) (lf 128657491845314)) (node (lf 110621361578709332299202606) (lf 134703731245130) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 98960341893131) (lf 6789167522324991524902) (lf 98960341893131) (lf 98960341893131)))))))
set_option maxRecDepth 524288 in
private def p29936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de468947fb849e01cc33489550e5a1ac436d8721040a270c1a687fb13d217e404d49c3995a370c028843d01352556127866d0cd6096c12e834d0c2e32b46de805103e244b46dc492782fe06140c4818d0cde19a46ba8cd5194a363467f824900e202dc028843d0156026c36f86b90dd61bec6bc834302260aac07c46fb857a07ca35ac7c50df507c612780730cda19ac21d85b313ea081439186b50dba026c0558ccd09f2347a005c01b0cea19c41468239038a442c16381f10eda25544938ca501161004011866d0cd60ffc0c2828d0036021c0a8818d02fe002a4aac023003619c43358669138627342f889c90c46022c22783ac924f19bc33481ff12b617d44aa476d8cd619a4494892d0bea249a005ccff1aea33546c68d830156092403880b7087a13e4005428d8cde19ac10041c58cea19c4337866b224e45248a981c5047208060db8216838b19bc3348343224e08643b691491a9a089c6c881ab22a645546e382ab058e332c028817f1a4e044c8ac80f90dce1ac438781c50dd21ad43598073040238448ad828d006e00b48808df2851b19b433581c7002e15dc1a983fd1c0a0d546f983c9073907160138041038a0a3464b515b835601cc20f84151be6381401b8355002d08061559153058e332c028817f1a4e45546e3811322b203e437586b90dbe449c3b682271b2201cc337866b015a063470f910f0aa2026c4d9820112a1456605b818519e5455e01c8068a2ab19bc33482bd0685454e6b991531b5e4554893876d044e3644125807300a619bc334818d1c3e443c04d86df0d721c648a751558eda05fc69380a5224a30b28a9d1491a9a35cc0d4818519e601c48a99151015605fc6935153a21e063470f5151848a014c337866901361b7c35c83430e320aac0f351498eda449c3378669045608c46c88daf00e6090c0c6818902fe387c6658d27221e0144055809b0dbe1ae438c91491ae6453e88e914d85560d0a8a4c76d224e08ac6c88073046236bc121818d1c3e443c0c48ccb00a205fc69380ab01361b7c35c86eb030a33cc05b81af03e60aac15e80f90226371a899d1330e29078688d910f03c144f63ed87148edb319c893817f1a4e027c03786750ce619c48a48d91047e1db40c68189030a387c6658cf302ea055489e81110212453289ec0b700a2443c3358669227a026c1258d7303e60aac07c86e70dd21ac435a87070dee067c09d81390a5a080448a514d992e30b402380648edb319c893817f1a4e061467981552292364433a8671047e06bc6b9824b00a6008c04f806f0cda19ac0c6818907fe387c6658e05221e02dc27c876ca2971f7437b514998ce449c8a3817f1a4e027c03782190cde19b43358223042e35340118033030a33cc0aa807b0d9e1ac437a818d03120ffc70f8ccb1c0a02dc27c813aa28f19d4338866f0cd608f48a2c241228706c410b51418cda19ac5bc476d8276026c37b86bd8fba1b72005c13b0dee1bec35a86bd0dba1db404d800b07d544f605b80512279449e0bf912704c636ba893d12f1b22449c10d8d4d043a319c0218d27227630b48a08151010d450602780ab048601cc0c68189030a387c6658cf3221e044489fc0b7013644f636d86dd0dbe1ac435a86b90e0e1bdc375819f027614ac07d513b8086019289cc6ed0f8a1c6a89bc0f900b644d637391338fb61b0a898c03d00c944be337866b042544b620a83faa2571b0438e512989f24432893c669125a1a8448f512580720192891c71d01361b0437151218a5a24920f0c1811c3d07660ec801b03c1447e3378669057e0d0a88ec1ad03cd446e12d911981361cb488bc7db0db54456336866b015e096c39686b10db6026c219910ca22705440a98155192e319c888c041010d443e336866b087244365bc8e04a21719bc3348342a2133534883c1af03e544160d781f4a20700fc034510187ae30b287fc01d21fb008c0eb50fb8cd619a430646958c0a1a521c3c64d070e148424946678c9a139433350f9837206ec32350f78c9213a433150f5826a056a39bc7df0e6d43c632790f0a1e7196425050f184ea0a92877d0bf004943b6324846309ca039424a47418fc21d02875c45f08f90ad607b82b48fa31f4431847018e021e0e3ec8782a1d319a434a50e78c921992872c78121c71f843c950e18c92198a86fc6310f2e1f643e8478b8fc21e2a86ec66f061a0c3c1418210a1b71c0439cc7d90e71436600f80210ae9435e0df8210a1ab197426380f70945434e25e90d188ba11ea867c01900420e6a866cecb0442413a5c1c1b3036243125bfd0c516fb06c41084b7b86ca0fda5bcc36507fd2dde5bb8b790b32168c5bf4b799706166c5be4b7796f62de42cf8b76a1970974864c715218f1f6c39643118cde0c5c18850c58cde0c42861c7c50dd9430618a8277054542fe0d981b50c8d42f615080e8a1770f6c03350b987b2019a3cdc7db0f3542de4f48317153942d63248666a16719a4335866f15a142c63ed8778a15f307c27c8c28a15b0f24855c35d075942a61e883ac87af0f5c03350a787a20eaa852c1d5039e0092851c5e30c7a18dc850c525063e1a0a84fc5250d0542760db820ea1370f9428050958b2a425284cc46708d200922f7c5ed0bde026a84bc273064a0be284ac1b703f5424e295846109f50f1e2618441078d4246221844516e5) (q (ReplayFast.packedGroup 6 0x183c29b891b01ca248422f879308fa1e1c3c087a90fc21f8c890868f0c521d123c9c4b909ae438449547458e8a1e4c17c84fb04860f9c88c453784e20a4439f87350ebe1f843e087e50e8a0be412191190a6e0f9c34786270b6931b67068c6d1862054c61c4c6d82b205546364e0d98e233340ab8c3c9a8702ac61e41f19c1a07c40bf82570cea19cc319863d00ca00e401d803f22f606140ba84990156209c8978d43115e248406a8c7aa19718943054e0d831244bc0f8817f22ce350c6078cff194a04444134d43848a014c334866b0c1a182c2c6860f219627f235ec2a103ad07c612b81f08d73081404d86bd0e451ac63ed872083e307148b880530492453c05586b922a245f403a809b0db61ac43bc81f0922345fc8b08c4883e301940c891710016071433a8673007200ec0c2817903e201b4338863b07a218842cb916b19d238342c7891083e300e48a3803f007a02ac00581c50ce218ec21f86170c4601b41da83d3089611242cb8557080607c48668d42a2fb1ae48a781c522e2002c420806d0cd619b45bc863b07a6165c7008dfb0b1e155c4d85151886e10ec420c66d0cd62de46fb87e787a201b235cd14f038a45c488f86b90fce10ec8ba47e7838a45c488f914f0d7202ac3f38c0f00e645f23f3c66f0cd6085c0d3818522a201c460146b9815619bc33586b9042e008c0c28841230a01c43f3811119312106336866b087610f41ff818d1bf91ae63358669230e1ae421d9141196e044442085f910794626336866b16f2360a8c3c0730fce044465246b98156014c124866b0cd2026c36d86df0d621ae4361871922fa3294088805b108220f400285f503d145f60d69150a29f45c40e2866d0cd645f40bf916712aa014c12480750876026c36f86b90e32453c67f91858cde19ac10b81a722a1453e02982490cde19a48a75183805201f28c0c7d70e311db631d85970ed945fe110821d1a5d45f60bf806522f719d43398039007a00ec0c29147187a05d467b8c71199a055c11088aea2f31c2c8bbc7d70d8d45d6336866b16f2307a8b8d11f001645a48b89174a2d301c48b451758016328c02881c522ea092404d86df0d721bac8bb817f19f545de8bb8111021204546068c791ad600ec1e9806aa2ef45bc028866f0cd2453407c51758cda19ac21d917396f2358a893c0510136449c07f5171814e02846069125188945be05b9168a2db1f843a2516b8c2e184c7065169830a334a8b3c0ab014e30128b2cb3d0d362cfa8b1c66b0cd22ccc59a85f1167d2e7e24f8b9ea2c3086c6204a858cd619a45438a850be22a0a8afc7dd0da1446688c825c8d0f1a1c5e4515d8086021a89dc7dd0e45445e88b8718a25b014c4fe4dc782aa026c03e8dc38db61f6c3674acd8072021a564c66f0cd619a456685eb15912446337866d178a2b2c09a89109b2b019c6bcc6750ce600e401d817694071b7c04d49ff834e085a4fec1ad03d12726336866b2259270e33786690c7e0b341a142c78cda19ac21d8b791b4107c6335866913fa27fc2fa8a028017002c8a3912f038a45540f88c4902fe0b1a45dc6eb01f1199605b818519a90b1e6ba80a100de09246bc866f0cd233fc1a182c7031a06146528d8d0cca33520f8c1c5001645548a386750ce619bc3348073049e36540bf834305560b1c0c6818502ea272410e8dc3087a07c46568d071386371c08480650076320a0f8c0a1043a07c464e8c99069a22ea6e1cd1f19de370c45dc155117507c6028824f00e6026c36f86b90dd607c4086811318e2452489d41f180a219b433580f9002202dc0f88c4f96f2339a4e4cc4f187a30d46308c3901560144089843d016e44024abc9c903fe255a8acc05b000603e212fc25f013536560e2800b22aa312c0bf8d94a2a712742a55149807601926cacd95049e01cc33786691a060d0c04f82c7031a06146548dab19b21996089843d02aa36e2005c00b035e1bec00581c50cde19a40c68189030a05fc1a182ab0cc944fe893809aa27701446668c05016e029c08b9101a202026a6f9c7d70dd52cd6335866916862cec2fa8b348ccb0a340218df3227619926e3cd07182e04444e14dc39a3e0d346e1466598ea19c4336866b0c422de433289c319ba0d3467f8d231a26184c6e34cdd8cd619a44b689730bd625ba332c6330cca33746568d070222305a66eccdd0c2625bc17389ce99bb331c0898d22938709246568d0719ba014405b80ab01f2270c893c6eb222f1f5c36f51018dc2430c07c4df398ea340c66c8d75195236546d5824f00a202dc089843d01f21bac35c86df013602940568c131b461cce1e8806884bf1b8c12f86c18d821cca6e3c5b313910026124866d0cd6096c88d872d001201443588ca50e422de41028dbd8b6632da63ac07100e63352493c167222102463ed86e68017002c33a8671051a08e40e2818d031206140bf892700e6093c0488d311942334467b8d47015610f46de8db90212044463a8c09008201926dec15102a6021c0208c7481230714146800b124e093c039817f031206340488d03195236ac21e8c97224a304a6dcc051227d325e028802d014a04444fac05b0ff7026c88b86c281230714146800b124e06ac0bf81850312063433a86710472086c37d87fb0cda19ac04880ab015e07c468b912d1a251fee336866b0ff6327402881f112ab) (ReplayFast.packedGroup 6 0x19b43358b791a79477e14691071a5d47668ed828d0556475c0bd81850cda19ac0f9802307fe344c6e78d8300e647628edc28d0556475c857817b030a01d48ed85b31afa33fc12a910723bb325c69751db8556476c8ee859522130aac88451dd8cd219ac0fd860d035e35328edc075051a475c0bd81850cd219ac8c28de11a4e36448ecc24d192d475e40290af0306328c1468ca5228232dc2d98ccb238b19a433591858b2a18328a7c5510895251634685ff100f183c135480582f6061c0c28183009e201c4a28c9d1962330c0528251238220148e2809b0dbe1f5c38c89ff8cd619bc88e81e713fe3292402c183030a2514658825102f6327405288070c7e078c16890af009e32a41a38805229d25160bd8055128a46148e7c0a522ce340a8c2c80702f6061c0c1804f239e094488b917b022231c468f876d187a01bc89b871d0f42461289bc66b0cde44740f389ff19fd445e02791590f421c740f38011000a44da4a2c80702f6061c027866b0cde473c1289117128a347c08891590f421c7488e81e723ab27fc6c65159809e1b2c3779158a22f473c128880702f6013c052809d187a1db48d68c7119fe042c059911d227203e24a2d1cf04a2201c02786690cd625143e286e10e36079c0f6800f0b1a026c3068a69887a443a4a2d1cf100e060c0c2863f03c60b44334894523a229a44a64d23a22e07b2534c8070306061431f81e305a205ec334866b0d1a14d42968d270c1a182c30d8d231a2e0f0c53883a714d125164038183030a18fc0f182d10cda25128e7c8070306061431f81e305a205ec0c3804f0cda19a433787931a16376c052811100b61b0c36386c90fb61f5c3e286e70e16474407c80fd14f602c429791cea3a719b4334866f14f60ca452451d18e1a1bb4027866d0cde044407c80fd016214ac8e7c14f02a2067a8e5c09b066e471e37091bf8f8a1d528dec04f0cda19bc08880f9033a02c48df4807a37a42bc0bd81850306013c334866f193a32c40528251238e46e41a3914f100e0cc4407514f830605ec64e818519620d1c0c38cc3238219a4337809b22361b6c10c87db225e1cb4652826103fe183c8a78a9ca38f060c0c38cc323820614658825102f6327405290af009e19b4334866b0cde471404d86db0fb61b3c8e38c350052472c8bd8c6b0176053c0a8807d00f6100410c83fb225e32dc65284050b66473665d90cd1995472e0c191c7186a00a40c38cc323820614658825102f63274052804f238a27d28e4c21904c5471e0c18187198647040c28cb104a205ec64e80a5009e471404d86db0fb61b0c3b68c6b0056047402d51c580e601bc65291c3a35a30d28e0c66d0cd610e45bc8cb6a37b05ec0c2804f0cda19ac33782b10f26342c052811100b61b0c36287db0fba1b6c36891bd012e09141258d991afa44bc8d682170432314c00f807b237f05440a751bd830a05ec68580a5030e376c027866d0cd62de46e780750872026a8ddc4390fd946e66cc82b1195146de12581ad00e619a433586e10e36026c0f7858d0bee18348878e1ea36b37cc37c51b392362a5a8d8c6e304061ca63d08728a28719ac3378d31228635d28d7d1af19e5467e0d8919ea35f0bdc6c851ab80e246aa3b1c7d70ec546b6335866f044e084a8d5c33302721d5c3d086fc9b87370c04d51a98362075a858c09b089642c436d51a7814a05ec67d51a5816a02cc66981831945468e6ba82f71b3146861bf90a4a33f19ac3378223042945ee085917a997f45e40ce46fb835e1bea613ccbf184d466e027809d23354676052809d1a0633dc4458c3ca33701ec02e9199a2ee1b4a8cbc0b701f1465617b8202a3270bcc165519188c214ac27e518f8a562f528c6c0730405462e33a86730cda19bc00c80470086053c500c17b02f1279650086a113c9461e33a86710cd619bc863c217047d29068638a40a30b1b8c04d84392282344a3a3c7df0e8d45fe02780a5033a03e48becdf30e1545ee08e8c9ca2d71ca48b0c7a10dad23e61188262911708c48ae48219042034c06b88f89043222c06c8820a2a31ca400b87a10d7d453e0c186690cd6061c3058cc30d1a332a890c179029d346e3e286e0997f32fc64e8129180132fe08c81151809309e65f8d1b0222309a866c61b0c15431e34f8a388f2b1f7c3ca50af8cd619a44e6d0af139942ce6708183196142be34f89b29c1b09c414842fb84e20bea494c2171af9246e335866f1252246c85947218e42431c12d4acd8cd619bc4948a96950f014c335866f223a079c4ff8cd4925319a43358929064a0cc459f49298cd219ac543832914c1246e1968a4e8fdf09c414747eda282373a3f2cdcf087637823f1c6a717e51db6336866f0ed91e4e336866f005200ac6298c870edb02ec0b1814e83e3095c0f881c500161db23a2ccd50b66339a347d0af180507c60f886690cd606243068595138518a612182451aa114de21c917283e3209c0f881850cda248c337891d02fe19d43398173115e04d46368acd0c5107c6413866d124619bc48e817f0cea19cc0c281f1007601043148175026a22ba0f8c66d124619bc48e81f104ae45c4413818500ca18a409a88af0cd219ac29b860a8c5305fc6018ccd0222062464c453784ae07c48b8817f00ca459c06687ed104e1fbc33589290cda248c337891d0cd224b42f382d30646))) (q (q (ReplayFast.packedGroup 6 0x19bc0aa819d0e4e1c3417b87c51aa21b541098219005201ea393c0b700e245ec09c4629832203d4195818f02220294027866d0cd20ac467080b70c52054489f819c8c530cac1588ce100e2029407a804f230646f46e98727004e00a4016802f18a634dc6e580870112222c10c84192372373c122843322350c9e08880a501ea0cac02786690cde0c9c15583430c520ac46708071234a460c8de8dd30e4e009c014802d005e314c69b8dcb0112222c20c91b91b9e091421987fb00c51c9e1958ce1016e064407a818f02220294027866d0cd21c9a8ded1830656338405b819101ea063c08880a5009e19b433491b70e4f017436187db0dce1c9a8dbc027005200bc62991d11b9524a6335866f034e06b44945183832203d4195818f0cda19a41da91b71ba6460c6e583bb1bae12ac2a551b7878246dc8de51838656338405b8071032203d40c78111014a013c8e780fb0dce1f6c36791d708a6100420f918318a5475e0a98155190e314c02091d1883e02228e7c66d0cd2454a8d2c32b0cde19a415583430562338405b819101ea063c08880a5009e19b40a891a5033e44fe89f870aa37b0ed41dc8dcb234f0d741d551a58cea19cc0c8832b02ea19bc33482ab06860ac467080b701ea063c088804f0cda152c24e80fb0dce1f6c36191a5234e46de2558dd6a34f0ed42ab8dd30776114c20f8dcaa34b0444052918b809e018a8bdc66d0cd21be489fc7d70dd61c9e8a980fa8c5319bc334832705560d0c0888d5d064a0cb442e43278222029407a832b009e0c9c3688cd300e2465c37386ed0fb61f1436186e10e4e026c3148d2b18e300b402d4629814a013c02d80270052311444580871aaa08ac314480580522012393c66d0c7e19ac29b8d6d031a0b446ae91d312360f9c8b946d18222029419587930da233643938cd1233e335412591168e4f0444052832b009e19a433581a9222e456412987a119e61c7463846d18f261b4408880a5009e465c37387db0d861c9c625802900b51e4e08880a5048a445a393c04f0222465c37687c50e361b9c3ed86c3014a19a43358727222e016c1298005005a1e4c638c1eb11771634306480582aa01ea3c9cd91233e3532393c04f0222465c37687c50e4e1c6c3708071014a19a433581ad0496026c0f7858d04c6183410c8205040646dc2fb82f7031a3782193c3270cea19cc0c8832b02ea1b4602781110da2465c37387db0d861bb43e2871b0222029402786690cd6445c02d82450496094c002802d228607ac8d6858d0c1a3642368c111014a0cac88b8245049633648d68cd4864f0cac0a88111014a03d4027866d0cd6334c03880b7232e1bb437587c50fae1b8437c8139027645cc038863f09f235b40c682d11aba246c19383e701350cae336863f0cd619bc0c18185030e05ec40291d706561b4416891a71aba35b467d91eb23da354489782170432007c011814f07fe05446b180750f260d1c8e98d5523a246b43e28c450daa01ea3c9c11123d6469c0ce917f0e1a46943e28c790daa1db403d8c448da319a4335828d23e21e4c8f386d08f2701cc03a91888da30a3419591d702f6061402786d11afa33fc052811118e2026c36f87930fae000c45d4c71851a19a43358255230a36423c9d1d702f60a3467f8111014a06146be832b009e19b433786db0dbe1f6c3eb86cf0e0e1bac07c91bd01620d1c0a78d7502a2098c8fb821900f51b468eb817b030a060c027866d0cde473c368811722f604446838d0b23ea31c412680290176026c0a786db02a21f6c367807b0432087c8c58cf68da3473c19591d7030a013c36880030f2603e4126913e8da3473c19591d7030a013c336866f0da2053c00f80b101f21bb43e286e10136093412781f50b2a37828e7c17b00aa02948b3809d23c6340a368c17b00aa47cc8e7818523e647e40a891f10656475c857817b009e026c36d86df0dc247dc3ed87d70f8a1b4438386eb0eaa08740ff80fd1a0636640cf852f067147e612682431b3147ce0a88185009e19a433591f323c647dc04d824d049e46146f051f78656475c0bd804f0db61b7c3ed87d70e0e1bac07c80b323ea46f4356819ea3eb30f43b68c70a3c742bc0bd86690cd602940548d17187a27248f18d12a3e705448e486d0a31706bc8c586bc8da3027419591d7030a013c03d919b0da61b441da87d70fba1bac36e80fd01361274126824f1bc216541d851f1851a0cac8eb817b030e0614027866d0cde376c68f8d8d014a0444039824d23e2026c36d86df0fb61f5c36787070dd646f407c83470162000c0598dab029e324c13181510eda086403d8c60a3e3061c336866b23b10cae8eb880502f6061c0c2866d0cd60aac1958d6d1bb6347c1468d8d00e609348838d47192e47668ec91ef96f237f28ecc6690cd610ec8c28e1e8e1316cc6fe432ba3ae20140bd8185009e19b4335866f23b2469c6ae8cfb022214dc8f591ed1aa244bc10b8219003e008c0a783ff02a2358c03a832b0fba1b4403d8c45235a35541a3824722350cae36e870901360cac0ce51ed900a47ac29b91d702f633ec08881851aba469c0278073049a27d28f5c029005631143b68c78a3d3013c01783bd00b914de336866b0a6d4766334866b23b2479e21e9185221d479612a8d90a3c716cc8668d26a3b70d1c13051d98556476c8ec910723c3) (ReplayFast.packedGroup 6 0x13c0f0871d0f421b8c04d83e7228232da0f0c2510cd219bc0f38325065a256a031c0570316328c157832b193201c40c68cb104a2060464e80a50c7e0b44027866d0cd219ac03181e90b1a17bc3068ca919962de465b843b01361b6c36e87db0fba1b3c39181e1194a0bdc2d982088bdf0abc1958c9900e232740528cb1009e2b343ad8ccb0bee1f3a157c66b0cde069c0d682171949018e027805703160634658832b1932328c0c08c9d014a018c03882510c7e0b44334866b0e3a1c543d087db0dc61cb415791b904c22b3430785ef0c16332a157c18b00ae060464e80a5065632640388ca3031a32c4128804f0e3a1e84371809b0e321f5c3a987250dae19b4334866b03c232940d682f7066a08242fc8ccb0c16186c65d8b79086632da0f0c32b031632640388181193a0294335866f042646b410c88051869018e03882510cda19a4335866f13fe1c7438a87190f421f6c3eb86e30e5a1d4c04d833305ee329410b8213004608641ff825b196e32a421d84332399015e31f80f500c618a415786b306460b4402b81e08da319b438e87190f421f5c377875301fe0cdc297853514e9078615889410da21f7c0f046ed8cda19ac21d895483c319bc6d5870b1ad6290a02bc0630c520abc35982b101ea18fc19182d11282094402780a70d7e015c36881e11c3d1b4615886ed1281078603882510cde07846c682f712790786336866b0cde085c109802304320ffc88d843b1bf9015e02782510562029c35f894100e20cac02b86d103c21a3421e91ca984f471c04d41e18cd619bc0f091af150f086410946bf8cd219ac306860b0b1a183c35f81ec9283094419586690cd6292c543871d0e2a1c643d087db0fae1b8c365872d0ea60cdc3468cf30c16183c4a08cd9014e09824a0c66b0cd2182c195804f0c3633a467880a9086a0f0c04d800100bd1f7e334870b14ce14b452e46d18cda19bc3688a488d670cac3598ce100c60acc89f82af0cda19ac5bc8dcf09f225923e7c253009e029c04d86db0dbe1f6c3eb872d0e3209840f4860f0bd216348b1475b848a19a4335860d0c16163430781e90d7f432413046b380c60acc89f832b02fe309c666435b842e33fa157c0630656442c15982af19c205fc66642b38302063468542af81ea018c885913f0c5219cc336863f0cd219c4335866f184e0b444a082af048a092c12991b91afa378410b91ad0c16008c629861b07fe374c2168dcf080a13e44c342af925202dc038804f0cda19ac1578dd3015210d404d86db0dba1b7c3ed87dd0fae1b0c35986f70ed21c640f4858d16f2373c27c813b02a20acc1a9800706b30eb41da805e8567013c00b83eb004e00a4200808918a50abe4a082ad05660abc49480b7009e0d6c0f4871d0f4245046e7843909f20d621adc6690cd616343068de10b1e377a1acc071009e1b8c35f86fd013604ec0538151236e0d4400b875b06b20d6c3ef87cf0c61250649480b7009e19b4334866b1282079c38e87a10dde03fc5bc8dcf09f229ec2978a74928319cc33686690ce219ac33782450496094c6cc8d7d1bc2085c8d6860b0046314c30d83ff1ba610b46e784051281309e31480630ce619b433486710cd619bc0bf83430556450468984f900ae091412582531a0633fc69391ad0c1630f430d8d17085a10144c34057809e02dc8a08d1309f210e403880f500aa44dc38e87a10dc61afc37786fd0136465c07f813b22ce02a402b8c27093a054468b919d079e06a41d58353002d44fe6ed817f1a3d442e31480f50c7e0c8c15882d1129935ae0388251009e19ac33782f7026a363410b8213235a069c10c8c6103ce0274014807b22c21c724a6c6690cde25346afc32912791bb615882510dd931e610c82028ddb060405b804f0cda19a42a5849d01fe1bb43e2871b226d292e677818119991b46334866f14aa14b4525462980c603d4195866d0c7e19ac6698cfb02fe06041688d5d1ada1b4431489c38cda19a433791d3064a0cb455e46d180c633ec0c08d6d01ea05fc6ae863f05a20cac669866d0cd619bc3688d51042e008c1ff8d6309f21c2e33686690cde296c58e833115211b460318cfb030235b40bf8d5d0656334c336866b0cde0bdc548862989f245ca193c4f91639018e334866f0c52453403183270c521b440c68d6d0a6e45bc8b4832b19a60444052804f0cd219ac8cb917f0dce1bb40aa87db0f8a311438386e1235a068c04d8d510aa2093c6b390cd1ae5018e314818d064e1b446b6916f0222029407a804f0cd219c43358d55138645c43058d710c4a1c2c031805b23d20ed41e28027005200ac6af8d6b188a31e420f835d09220e6a385c6c30d8e1f6c3eb86e70e1603ec88581a2a17b011c85e510b8cda19a4295852f13591b4636882ab221534ae0278c708c5334ac31486d09a5718a40c880f50656063c1938111014a013c6698d5d016e465c89f917f0dd631140a881530fae31e43a991111a5635448bdc24d10b30bdc1994629832203d4195818f064e0444052866f0c52334c6ae913f188a45ec0a8815318f244446958d5105ee2162695c219009e46b41158d551a56091c016825b00b646968bb872ea2f744fc622832b19a60c9c08880a5009e19ac337819d0e4e1c3419782f70f8a35443988213235a086412d8d54a27f0cac6698071064e0444052804f0cd6)) (q (ReplayFast.packedGroup 6 0x19a433585ed0be62cfa4a0c66b0cd2182c12c894119ba37824a0c2590cde253c12c866b0cd2182c1958057051a33748d747cf80ae19ac334835b0c16002c146832b0cda19bc3e7894116862c6454c8b3b03fe364466a8d7d0d1a04dc09a83311b1a062c652811122fd2506146866b0cde0d1c4ab8d7c8f9f015c146866b0cd20d6c305800b064e0cac02787cf18ea19a4335866f04be2d0c54c8b3b0bf246bc6f047cf868e37843e7843b0fd91f3e1958057051a31d402791188daf376c0c58cb08bef1b6c04d4537868e0bdc4ea435b8ce2018c3104327a3f2091c6be4063a38a015e195804f0cd219ac03185f7031205f4193860b0c1e1b5c02b8cd319f635746b6853700e2029404d86db0fb61cb41ad91db1aa90d6e2fb817d00ae33ec052832b19a601c436b804f00c635b429b809b0db61f6c3bc866b0cd20c9c305860f0c3635c46b385510786112a02bc6d70cd219ac193860d0b1a17dc0be80630656013c337805706b633bc68f8071014a25044ff8dab068e1d6c0d381ad0f9d27fe33586690c1619b430d8e0912b72de42198dfc9283026c36f87d70e3219ac337868713fa47523e7c2171b190d6e36b86690cd60c9c306858d0bee05f4195804f0cda19bc1ad8ccd014a1f3c49e82170046069c1ff868700ea339a49ecc7519aa06b434347cf8cda19ac21c8c4e86b71b5c334866b064e18342c6860b0bee05f4027866d00e21f3c1ad88050d0e10e44aa4805814e02a4681861b1a2d0d6e335866f034e06b41ad47cf80e2015c36b86690cd60c9c306858d0c16013c336866f014a2de43e781a7002200140d68217231210e427c809b0db61b7436f86e10fb61f743eb87c50d861bdc38c879f00b604fc09d81ed0662065429e47cf8c1e1a1c0f4843508721c546fb87db0c361cb48ed8da080af1b5c334866b064e18342c685f702fa06240318057009e42cc68589291bb601c405291bb0d0d1b5e3358669064e182c2fb817d0312018c02b832b0cea19cc3e78251048a092c8598d0b1bb635f46cc91ad0c3605d462986d71ba51f3e3358669064e182c2fb817d0312018c19586750ce6334c67d8d5d1ada09341238d511aaa46b430d8175188a359c36bc1550aa222da193c5f703120c9c1acc35904a609546ae43599ae609446f043278dae17dc0be818900c60cac027866b0cde0c9c6b98cf31a4e378470f910f00e2026c36d87db0d861c3c1ac8d91042e084c0d381b104323534016868700be071c2ce8e2286b30cac6798071009e443c04d86dd0fba1c8c37b866d0cd60bdc0d682030432444c894813c864f1b5c2fb818900c60cac336866b064e35b46ed8cef06b2363417b87cf087647ba3e7c3591b1a06b41958cef00e2013c336866b01361b743ee8723041216cc8f74359865633bc038804f0cda19ac33782170046069c0d883ff1a8e37f4016843b06b10c9e36b85f702fa06243368669100a24f44ad89410f9e33ec6ae8d631aaa1a3419347cf8f9e06240be866d0cd219ac33781a7035224a410b91430d1a33fc6c18327868e0c9a3e7c43d009e01c404d86e10f8a1e7c36f87d70e321b6c3ed872d031205f434381e70556310434689ff0f9e344c27c89c29883163421e866b0cde373c6be8d9909f2085c109802304320ecc12e849d0be215024ffc68d0f9e0d1c4ff89c28f9f01c421e866d0cd22c743e789ff89f236824adc5f7031205f421e832b0cd219ac3378cd319c2333466c8cd50d1a0d1c10b880f034e1f3a49ec5f7031205f4402843d065601cc49e8cd319c2333466c81ad068e1f3a402c43d0dae0cac336866b100a42bc669895b16f21d124adc32b009e19ac3378217235a008c0d38c3900de00a41acc09b0d0e1b6c2c687db0d860d62402c43d0dae17dc0be8189009e19ac337807101361b7c37087d70f8a1c643cf893d1282201467d8d0b1a2633fc34684f9042e150400f9137093a0aac0834805887a1b5c0278071013624f44a086e10f8a1e7c36d87db0d861b3c2fb81890cd619bc4ff868d12b613e46c18213235a08644028c5893ff01c4335866f1afa084c8d68219100a314a4adc6d70bee05f431d85410a7a12742a7855112b6362c6c383cf0b2e0ec24adc32b0cea19cc3368669235a467c0ba8905032a05546958c40928319b4335866f07ba0ffc0118217231124f621e86d7009e01c404d86e10f8a1d542fb817d031219b43358b790cda19a433586b3127a17bc6e7493d8d1a0bdc1a583348d6719b4335866f0d66342a3efc5b315751b5e2fb817d0312018c195866d0cd619bc05280a7013a02a46668d0b1a3e349c6818c3d1a2e46b44e48cff0d67344c314c2f70b6613e455d45f780c6015c195804f1932328c6618071055e47042fb8ca50c52332c12986b30d0e029c04e91c319511ace2c78cc68c53015c1958c9900c6330c336866b0cde17dc652821700460ffc65b84f9194647041578071009e19a4306860b0b1a18a43438251048a32c4654817f0c36327465d855113491a1e89181e88bef015c0318cc32382328c157832b193201c402786690cd6092c2fb8ccb0c1a182c2c681e90e3a1e84371809b0c53029c0548ca90c3632ea2fbc05700c6330c1958c990cda19a43359141196e17be27c81e18b661a1a031c0570316328c0c68cb10302327431f82d100c6246c4e182af065632640388251014a) (ReplayFast.packedGroup 6 0x1b743ee87690e461bdc63a866d0cd60f7c09e813b00261b9417b8de116f20fc46e746e58dc21f143cf86dd0fba1da46be918919fe36346c883eb0d1a100429e85510a9e361c6c583ef879e114a1efc66d0cd605441ef86d70dca342c5bc815302aa373c6438c530b6601041f7840101111b9633686690cd619bc17b8abd15762de434687088daf349c6f0911305ee086409f801104050f7e33686691afa33fc6c68d910d1a14f40ca889c866b1b9404d41338656015c1468c75009e19b4335813302fe06046638333195a33bc04d86e10dc61f143d087550f8e018c5bc813705ee0d246fe868d066a0ce415586ab03f216342ff434985ee19a4335866f0691081e66184f9196d04de70f84f919b904ce02b866d0cd621740c6818b02660ccc09b83df16f247143f282f70d8e0fa410346c7999610ec65b43e9809e0fa21efc28d238a3102199c333049a093c8e28de086670a346be91c50dd904de099885d03160cac02b828d18ea013c336866b01361b743ee86f70e462de48e2819d026e04e400880b7041236f4665413790ba04cc0ce86df0fae1bac0c685290cda19a409b82f70dae342a0cec6df0fae1bac36d87db0e0e063402b828d1afa067467f413390ba062c4ea80630266081e1998d268267015c1468c41013204cc09a815100120cac63a804f02a60554103843b228232dc6458c590222222c8888d3d043200b40d582030e4a1f5c35b86c70dd6005c02e895706a60ed424e83aa840f055404c8133026a19ac3378cdd2226319c21983e707be08641188e111556081c6a6915b0e4a1f5c35b4c41a31210ec6c849d590ba063402b828d00c627543768ca093ab21740c6818b00c604d40a8832b00ae0a3463a804f0cda19ac04d86dd0dbe1f743eb86f70e461da4375872716f2275469382b31a2600542d983ed040e100403c8219011a30f24eac133026a05440c580090656015c1468c750cda19a40a9815518f631ac61a888b13a91c9e1958057051a31d4027809b0dbe1f5c37586db0fb61c1c0048d7d231233fc6528d910e4e255644591dc90bb0cac02b828d18ea013c334866f195a33bc42e818f00c60714127809b0dbe1f5c3758955198631e468f495592aa015c1468cad065621740c78063038a093c6778c750cda19ac27c8b791a2632dc0888db892ab0cac02b828d18ea33bc0278cad10ba063c03181c5049e026c36e87dd0e4619b43358151026a324c09a81510656015c1468c75001233bc0278cad10ba063c03181c5049e026c36e87dd0e4619b433584f916f2344c0a981551916316444591110432310242ec05719de0a34656832b18ea013c0c48cc705ee093404d885d0dba1f7437b872312a933be336866b238a29a48ec485d82a2015c1468cad0312331c12682f7065631d4027866d0cd6026c36e86e10fba1f14391875500c6217470f8c939a3e2de40a981551bfa324c63085b322220864103485d998e093417b866d0cd613e466e868d066a21745bc86b290bb19a4337819310b93376336866b2219331e336866b1bb62de427c8dce995b462427c8d8c995316cc6e74ca19afa093c6f046d78dae31ee8a9895698f30444638d14d232d313e0278cad186a049c4458c71194131061958057051a31d41018207035635342d991e092ab255409c49dd892213d24aac01112a927566528c35194244440d58c7892af013c08880fa92ab080c10c826300111fb602b828d06561d16857874519e50fc62d983f0833b0cac02b828d19aa013c0ce472780ae0a3467f832b19aa013c33a8673189205d40aa87cf1b1a06760c58ca50222465c393832503391f3e33686690d1a13e448246ed849a47922f9c0eb18d917be15581f287d30444393435b8aa242c2005c2b3227d002602b800906b636648e2800a86b7015c14680091aea0cac66c82f70cda19a4335866f16f236848e28daf069316cc3448ad0802b093417b8013002a04fc1f482088013015c334866b230a0d6c1958057051a19b4334866b001600241598ce11bc235f46ed85ef0fd900261a48057051a002c193835b065619a4335866f12aa0ccc0048ccd19fe0bdc54e8a970b661f3a199c43b0dd900260c0835b00ae002c1468327069225541958c75009e026c36d86e10fb61f14396875500121a345258d8d05ee0ccc15591070be6351a004c32b00ae0a3463a800b064e013c04d86e10f8a1d540be8349066a002465282f7193100261958057051a31d40058327009e026c37087c50eaa0d2419b82ab066a1b6c3ed872d0d8605f41ad89550cea19c400491df220e00b411c825b00b62444085892718f500261958057051a31d485781ff001125561958057051a31d40278d271b2246bc0c08e1f221e026c36d86e10fb61f143968755066644242f9c21b04b50d26195805706b6002c1a485f28f9f19b4335868d0f9e06044aa47cf8cda19ac8f746ed8cda19ac376843d0f9d250610d89dc8f9f06048f745f3851a19b4334866b056633846f08d7d1bb61fb42d984f90bdb1a845e4435b80ae19a4335835b0c16002c3e785ed068e37843098dde8bdb0d6c02b866b0cd2182c00586750f9e25041468327065631d4027866d0ce219bc2f985ed19e636448d7853715222a5c11e911b222a0f9c70889c91c0917b61958057051a31d402785ec8be70cac02b828d18ea013c6f085eda236)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c3eb86eb0bde03e24aac9551995256e6d08d750b6636ba496c91f123a0ca44964327a3f20c9c6ba49558b66329244dc2511aa121761a38a9090b708744ec42c7858e36ba385c9c30e15201617b82b114911fb61098d7c8fbf19b4334866b17962f1c2fa8bc48f9f19b4334866f05ee1a3455e479d8cda19ac3378d8d1c3e2de417b87df1bf91da68be81a283c319b4334866f03c22af2393cd2301351c26125911c8df319a433590cc8ddb05543e746e78b2e0eca372c7dd0ed11b5e336866b086a256a363c04f01361b6c3ed86c300be001434346bd9aa246b462246b798a646b46be46b3880a2daa332c6690ce219ac86545f18cda19ac1ff45418c1e19a4335866f15a217c43378ac9159514de339867100ee101421686690cd619bc5558aad0bea2aa21f8c2b107d316cc52743e39b2246b463343e1868e2a5a1efc49d224d0d4e15891168667091c1288d54838b07146f0419d8cd219ac0ce432b805201fa0cec917122a17a448941339bee19a43378d130aa22b1202bd1770e490026004809a802b316411e800b843a14da004c6df22ee017a003c6690cd60cac00380a7013a02a40048cd9187233a44e490cd0fd9002602b866d0cd619bc005817f0302450400a91c5026600246ed8dfd1c3e0bdc3ef4009826600548a0800b02fe19b4334866b0cde067455d8abd00121a3465440098cd20054337866d033a2af400481e1956614bc55c40098656015c1468c75002a002c0be817f0266001c05491c500121be43eb86eb199602dc7088181009e19b4337863d093a12dc07d83cf00b22a7a0cec13300ae471400a9141001606040bf817d0cda19ac31e82f7196237846e785b3033a12dc5cf8dd6833b002c0bf8057000e02a48e2813305ee378404e91411b9e16cc6298dd3002a19b433583cf16ae114c20f8dcb077a377a099c057000e02a48e28015001606040bf817d051a19b43348d7d194a36346c88d870d1a04cc5d0849f1b160f3c5ac83ab06ba36041de8d8e8267015c00380a9238a0a346c8800b02fe35f40c08d8d0d1a05f465280b71b0e005404a804f0cda19a431e849d096e15041e7879d16b21f5c02c86eb01f50056003809d01524504005818102fe05f402b828d0cd219bc31e8cc7195a005417b91c5026e04cc6fe868d033a12dc6fd849f156d0676005818100ae001c04e80a9238a04dc0bf8cc7228204cc6fe868d18b237dc1468cad05ee19a433783cf154a114c20f8de5077a3802099c00b0302015c003809d0152471409b828d195a05fc66382f702fa0054335866f09f216cc0998e150232216a099c00701520604704809d18c219ac33783cf1546114c20f8ded077a387200ac207186a272465d400b800e02a404e80a500ae0a34336866b19fe30f468b89c91a26005469385b302660c8c8aa81890016341c64e84f9022e226a099c007014a027461e80a91a2e27246898057051a33fc00a8d270b6619b4335866f1a1604cc17b83551576343c1f1841f155504ce00380a5013a30f40548d171392344c02b828d19fe005469385b3014e340c049832b18ea19d4339863f1a161acc17b8d1f0316327405b8133233a33dc0b981af0462010c88386bd059504ce027802d035645441044015800e0294334866b100a182a003c0570cda19ac0038b79238a1fb2003c32b00ae0a3463a804f0266001c0be817f03020ccc677809b0dba1b843ee87c50dee1c8c3b4879f238a19ac3368b790cd206740048015016e04fc17b8ddb03c2373a004cccb001237820cec66d0cd235f46c68d910d1a14f4031c6ad1639002605b82f7027d001e099832b00ae0a3463a804f0cda19a4335866f001206340c5833300c6001c5bc819d06a61bdc3ee86dd01361b1c3f282f7157a2aec1f485f91a4d0d4e09d813d016e0bdc658419d80ae0634199832b051a31d40278c41033a026a003c0630012062c0c681330656015c1468c75009e19b4334866b0cde05441a9800716f21b1c3f280b705ee2af455d813f0bf21be46938cdd0fae0554088843307c21adc3758c67232e3844553915b2211001e0a8835300c6015c004818d0666062c099832b051a31d4027866d0cd6026c36d86dd0fb61f7436186f70e461da436b8b79002a02dc09f82f71a16373c8c1811107e2001c02e4015996232dc00a83f086a7018c02b8009031a0ccc0c5828d18821c9a004c1330656015c1468c75009e19a4337806306a60ccc0c481c5049e33fc65286650222002409d86f90fae1bac638400980ae0a341a98063066607141278cff031232940888009009e19a4337815102aa31244458d2f005a016c36187db0dce31c21a9c06300ae33bc099832b051a31d4027866d0cd6026c36e87dd0dee1da41ef9155031207141a9813b002602dc6528b790dd90d4e1958057051a31d4027809b0dba1f743b48133001219b433586e516f20d4c00980b70ddb0fc465b43538cd619b45bc80090dca0cac02b828d18ea013c04d86df0fae1bac36e87dd0ed21b6c3ed86c302661bb464e8d071a26045c1f880fb093a0d4a376c66b0cda2de40a8832b00ae0a3463a804f01361b7c3eb86eb0dba1f743b486db0fb61b0c099800902aa313c4ab8111093a0d4c1f88c591116325c69e4353809e0d4c00383ab076a0172372c1510656015c1468c7519fe32940aa895518910f7e37087c50f3e) (ReplayFast.packedGroup 6 0x18cc31d86710cd619bc37c8dd31bbe06740fe919f235a085c35b8d370b0a10b400d840500d2262c1e685791b95067644d81330cd219ac306858d0df2374c6ae8dcf000e306c0ce912518a50676219892900a601c409bc0a30d0d04ce31f81371ac623440f081371c0a001c60f866b0cde05f40c58dfd0d1a04cc17b8a831b0504ce6fe8007183e04cc21f8840826f07841ac86750ce618fc31d866b0cde04dc16883bf03020f8c8cf91ad042e05d4011819d0dce01c4003866d0cd630346008c2d180a30245fc8053056210ec0198155013e235c6e383e511a90676337866b07c6085c011801f0036084c10c86750ce60efc0c091ad02ea467c0fe863f026e0b440f080710c6618ec338863d14ee10b430f85970b0a0eb41e983cd0cc6124c1f885e9033a234c1588d670a6e1af20cec6750ce605d419885f303390fc6338861f1c22319c711840516ed0f8e1df81810c7e04dc16881e107e20f8c1e891570c7e0b441f886750ce619ac33781750a820bdc35985b311c6452463646b38cde35cc6938c6719960ac42d0c155119d15063348d911aa231246528cff0562055434488d887c70fc40c0863b0ce219ac33787df0c3e165c53582f70a8218ec2cb86710c3e19cc3378d731996388c1588a4d148e294421385a1079a29121dfc63f026e0b440f0863b0cd619bc1df81fd235a085c01183e30d661b9e2cb90a88d67001c3368669181a3004616868f18520ac456443e38c76165c1f143bf877e0bdc5ac89fe877f36446a88ca505622b2a09bc1e10cd619bc0be818b077e1acc1e88d9500d2006c01c82170cda19bc37382f7026e1e743e788df1576349a09bc66b0cde13e409b8d1f18c216cc0aa88e293ff19b4335866f149e2924376c5b3026d1b9e6c88c4919fe1bb46c646b3800e19d43398c2d0d1e30a460287cf181e46b40ba86ed17f10efe0c5817d03c219ac33786e7077e2a0c3598ab709f21f3c55543bf820a0efa373c0070cda19a4616868f1852308c602868d0aa22f021dfc63b00ca007437341e180e218fc334866b0df2182c30781e11ac638040298251077e23461688cb70562253449f46d7856202dc12880530cda19a433782f7035a292452a81ef0a6a2dac38e43bf9bee05f40c58d13155237f436b809b0db61f6c3bc914f076a0edc1df8de51bf61bde1ae8611895e0eaa0f0c66b0df2001c33a86730c7e19c433781e105a218448d68217085a006c38586f7030205d446889ff00ca30324ffc2b1193a30d44698155064a22ca468c70b148e04d446846f789f219a4335860d0b1a1be40388bbb18c22d5c4ff8d6d1c12014412880a30e4d184631f81e105a21be403880070ce619c444d861103021f7c53582f714da328c6068d6719f6014405b8039086602b404d86dd0fba1bdc09c815115a20222536c181000e29b41589125180129b60d680530cd219ac306858d0df219cc33686710cde291c5278a4903de109c1f3871d008a1e84371809b159e2a8a535c007224a303a3efc6750ce619c4337842d02ea1f7c17b8a4711a60ac46b38cfb150a3112469c66f193a32ec5428c348fbf361c67f8d511892329420281550562234a308c63f03c20b4437c80070ce619c431e86110e161a3c6568b5700720bdc5238427079a0d7485c84b7075518463398671177610b430882f716b2291a308c66d1b0e35446248cad080a0ac453541e18cd61be4337817d031607848cf91ad042e006c0328071000e30345fc8c29184630145518c0900a6094421c84050c2107860c586f902fa1f7c0f086b305ee449453646b38cda19a43378d8719fe32b46c6855114ea2f041988ab883c3062c37c867302fa19ac334860d0cea19c421681750d660bdc5368a8909f2078454fc3a700d92a263378c611a3e3824542c155080a2372536c0070cda19bc3478c29184630142a88ab8948f19b4335866f149e29241f28a468fbf226c0c586f90ce605f4334866b0c1a163433882ab020a29b4892842d0fbe1acc6b682f709f20782536c0070d1e30a460782f703c11f7e02980710ce619c421686b305ee06b40f7871d0e321e843eb86fd0e4a472454f46b38cda361c67f8c49195a36342a886b287d30bdc1f443f1800e303c17b83f08c2300cc6e343e38ce2187c339842d17760f8c2f48b5705621f7c6b386111ae117a63348a6d150a17d42f48a8887c735cc158866d1c220f8c09b840514d52a0e5d0821694ef001c616843b181a014c5cf4a6d8cda19ac53b8a8307ca29b2468c6690cde2364467832911a12eee3388673085a19b4334866f040e32ec61a8405154e2db41988a6a9743006c0324b9f800e30346118c0917f20944019840501462af66e1807e9207001c60d866d0cd6331c55e83d100d200ec01c8d7918da240a5b5c7a10dde03fa5acc70b16af13e410382b11ad90fc6003866b0cde303460083f118592b462138acf879a01a2565c66d0cd236346568ac98d1a29ea402c63f05a2001c336866f181a300460d868f10092af66ed8d0b0cda19ac6e9855117752aee0aa8c669557387c5558e108a8316cc2a08ace956f0d2470f4aab8cda19bc17b87cf157215446934aa99bee02b46894aa59ba602b46854aa3800e30140568c229137226c126824b1ab9226e44d8d7c953f080c00881ad027e358c27c8d6c9393013c4e4809a93ab185c22449c9809e)) (q (ReplayFast.packedGroup 6 0x7840c08ddb09f2001c60d913104be366469b86750cda19c46be82390436248a0f0c00b0266342c0f081c51b3218ec33886210b2e377c309834f166907866cc8d0b015635741228053000e306c334866b0cde19941e881e11a6e06a422c860f0c1a16340f487150fb61cb412e821904361fb20f0c03d00d1002e0f08181001604cc00382c7183e38146fe868d04be001c60f913105590b1e0f08007058e0ccc614825f8cd619bc898825f00c90b1e00581e106b218fc1f08d8d05ee16cc1f882c712350f860f083338c7e0cca1ebc007181e1a3c3e78c2886b318fc70f833389f21c2c163c17d05a10ab669e8da10cea19a4338866f1b0608e417b894084bf006c01c9187042907860058133066601c431f86690cd619bc0f08d631b4238146898053068e02ac1f18dfd03160b4465b8acd0562290c53382f70bf217ac6c18a8704bd0786099800b0c7e19ac33781e103160b44156821306b233ec6938c9d056225341634359843218fc168870b066601c41ac834701562b341f383e107ae328c028861504bd0f866b983d780a6446a1acc63f05a235546d791b906960b1e33483d6855b18fc16883330cd619bc15682c719f633fc6938c9d05620fa2163c70b00e219a41a380ab159a0f9c4aa805101361b843e28755058e16cc1f08d50858f35cc6c882b110b10ab6335866f12b6468c8d941e18266002c0f083591aaa340c1638daf1b56014c15643f18cda19ac3378a910dda2a5a1f1c007183e344c70280710cda19a43378a690d1a026c58e8a9d0db604d43ed88eb0e0e35e40d085510a9e37dc85d8dfa87c30ac41ebc68914cd0d66099800b06b24494003866d0cd230b4602868f18520d1c3468b1c870f055434488ea86b319d4338866b0cde451410942ad866601c4336866909f21a3458e889d0336066429e809b1a361e7a101c69f11d50676003866b0cde30b46078c050b660bdc1f0400b8ce204cc335800b0cde085c0ce81a70046006c199863f0cd218f40be81810c1a182c168858d0406189485d84b7214d080e0c0817d000e30343478c291802014c4e181e9016e0ac4368419d826619c4335800b0cde085c0d3801b0cd2182c0ce8387000e3034602916700a60d1c3ad419d8036001c3388387182504de1a3911a801704cc31f86690cd618342c6800b1ac6360c09b817d03020b4465b86d71bf904de6c181ad00a63684689834701561d6a005c66b0cd2182c30681330c7e19c4005817d03020b4409b819d07ae20120cec18102fa16341998d511b1a329402984f9016e0ac44e186d103d904de0998137055a20141ac819c826f19d4338823d0c7e0b44003866d181e35d46a88d8d194a13e4158813713a5002e33586690c1604cc31f867103c2062c168800b14d60bdc10183d780720e1e39986248407001c3378c0d1826301460083470562290a005c675026618fc334866b0c1a07840c582d10e16163419980710ce619c4337823d02ea0e1c17b83d7040633ec0058c448407014c4fe81ad00a61c7438c87a10fae1b8c392820904060f9c10e8d4301350f5e31f82d10cde355468191b90b42312a1c3c3331aea354467f8ca500a60d1c05582b10d7d00566c18da10cea19c43378014855b0bdc099833300e219d433686710cd619bc11e8387055a087405089d90ff2276c27c83e71ada026c0d691b0870f001c336866f0d1e216c5fc435985ee19b40c080070cea19c4337863d182636ac27c9131047234c44ec821f189600e4045892700ce0f5c85d838718fe36746d38479155d0ace370809a83c304cc0f091250cea19cc338866f047a05d415982f706b20f8c27c8d1f001631821f1c66d0cde2a444ec8347043a30f21acc66d0cde340c6258dab02aa13e446f42b38cda35d46248cff1b1a05541a384f911c90786003866d0cde303c6098c050d1e0bdc42e419d8cea19cc33686710cde08f4216819d05ee0ab40f08da31c12087427c89d8855b19d4338823d0cda19bc6258c6109f204dc4ec41e18cda19bc20289d7154e087427c8daa833b19d4338823d0cda35d46248d8d1b0e13e420289ef026f44c44884133800e18fc334866b0cde18f40998ce119ce300c669807500a6094409b874519e6467c8d68213042e10ec6688c390432006c019819d157a028c04f8ce914963334294868d02fa42ec1688c9919da12dc158849f14e506760038c03080e101467283d719d104de669825100a6339c03a86690cd619bc37c860d19d21634219819d235a085c61c81a7026d067667386f919d210cc334866b0c1a16346698007180606740519125187106761288053127904ce003863b0cd619bc0388133183635740298929033a0d640e287e503c235f435b82170046165c6ef90a90b1e04dc6e941e1826606743f281c506b235744948dcf000e306c31f85b303c20b4415682b307c60f448ab8053000e306c0388c53013e026c36e87dd0e4601a4102803d043e34da1f1c1331aba373c0ce81c50b66078431f82d1055a0acc0c087e506b224a40298007183601c4339863b0ce22a9404d86dd0fba1c8c1028219077e00e404584270b2e0d741e683ac877f374c6e786750ce619c43358c53085a05d4202815511e10ab66588007183619d4319866d0c7e19ac6638a79055a36cc032914905d600f415341e182fa062c481419d8266373c0038c1b0ce6) (ReplayFast.packedGroup 6 0x1cc102413b80e204ea09fc071027d01ee037807a87db01d41f6413d80e204f20f5c05303d507be02981ee83d3014c0f441ed80a607b207fc05101fd03ee02880fa81fb014407e43eb80ea0faa03ec06f00f908260398208851b192414646e78fb21f42371c7d90f191b863ec87ac8bef1f6c2fb45f98fb617e236fc7db0ecd1b763af874e8db71d7c39f46d78ebe1c12368c7a90f1d1afe3d487868d7b1ea43ba46bb8f521d9235bc7a90e051ace3e587bc8d5f1f2c3b946998f961eba2fec7e10bf91a5e3f087b88d2b1d643e446938eb21eda347c7590f211a2e3ac877e8d131e843e346718f421ed2332c7a10e25198e3e2879e8c7b1f1438646338fba1d82318c7dd0e21185e3ea86308c2b1f4c31845fd8f9a18c200bc6bb002d17e63578016864f029402783268be7014c38445ed816e03e602880f88bd3148c87645cf8cd21a522c2c64b0b090a9e32782a68b9719ac2e545cd8cd21a62186c66f0619172633486928b4319a434b44958c9a1252289c66d0a25162e33585cc8a2b19b428a45178cda145a288c66d0a21160e32585828b13192c2c545878c96161a2b8c64b0b11126e326849a892f193424b44938c9a124a24cc64d0931150633585ce8a7b19ac2e442a58c9e0a92154c64f05510a8e32782a2862719bc189430f8cde0c3a185c66f061514663368518802b0f7400a4537800e45d2299c64f2181108e1b283aa880b00fc85c43f1800e30a21f4c007183d0f9e0038c1687c7001c60943e1800e303a1ebc00718090efe0038c00870f001c5fe4359800e2fe21a7c4230d050d263908204866704a40cf4327997e016a163c071016a054c09c42af8ae20092156c5d50d0505c62ef868282df05c4340816e851b139c331425b848e02ac1a3825a84bf014c1589196840f14d42998c27067107161e78458833345643d087568073094402988590072447204dc25105ee447419c80398e321f5c3a940158016061400586690cde0d0c005863f002a062416640158556002c0bf8075031a00e40e2809b055600540058669031a001c336866b0d1e066200ac039001606340bf8075002a07168cf91ad225e0ab410c801b00ca001c6018c050d1e30245fc80b70066055404f807b02761b3c099c7db0de90056005817f002a026e13191250cea19c4898823e802b001c6068c0f049616cc00a8c2c8073002c334818d02fe447c099866d0cd6328c64c8c9d055e330c1038439013600e40ccc5ed162d026e005911f0cd2063464c820702fe327433a86730cda46b40ba8c3502aa23943508904807301d4334866b194a255412586f90c1a32ec2c680ad224607ba005c00b02f6002c003825f0016001c163803903320a34193800b038a01d40c180071826459c6008c0500a20d1c1998bfd016604240c38c290872026c36d86df0fb61f5c38386eb034603e407d82ab0a561c2a199c007181e304c33a86690ce21db45fc823d043a061c4f4868b1851066600580070332097a163c1c5183d066600581830c7e0b4401c81c50306001c6068c13180230141588347127d00e6005817b0016001c12f8039033242bc0f9801b00ca00e41468007183e303c8e285b31859066600581c5055600e4146800b0306001c334866b183e30146008c0f00ea014412691c5185a10ec2d9818718521a34131826b167e086430785fd0f861f1c3e487d70f421d6437586e30e56026c1028199002203e201cc00b02f600e2156c66b0cde085a01cc00b0072001c12fc1c51835078635581a28073002c0c1863f05a200e40e2c6750ce619b43378065224a006401d9120826701440298ca2807342bc0c180070cda19a46068c1f180a3004029825100ea0ac400a8c2d087616cc607912f233e46b410c8c0917f2027c0198abd07ca061c53d868d1851005603a8053000e19ac33786f918462a8c219809b0dbe1f5c38c801503de069c0d68217181d0056334866b1175002e005828d002a47143a24015802a002c0998d99000e306c1468d7d1b9e19d433986712262019469b8239007600e46bc803f0436321c62981c51b9504ce00381331835005600a81e100ca35e40d241e1802a002c14691c5000e30b40c083d6838b10bc0ab8407117904ce892828d0cea19c4898823f04c50056005828d000e19d4338866b0266005460d8dcf1b3235f48e281c50b66078412f8069007600f401c8d790472244463688be84bf001c1e88c1a83c300546e7800b051a35f48e281c50b66342c0038c1b224a0efa0cecbc10d422c4200ac13300160a34003819d183e344c8928014833b002c099819d03c20ab412f828d1aea364467f834707a2455c67f86750ce619a40ba838718910ab60058133033a0a340f082ad04bf0bdc12f8064855b19c431186691aea364467f8d87068e185c3448b4284bf19cc33686710cd619bc01d80391af200fc636842f11be238c1f288dc833b0a340038c13238a0672099c00704be306c163825f0016078400381331835097e003825f183e0b1c12f8007183e002c0f0813284bf002c0f0825f055a0b1e339867107a201a401c803f085e114a156c00b03c2097c099c6710c3e04ca12fc28d000e30b41a48c0e83c3471400541338cea44c4146867104ce449411f400b801604cc6708cd9000e300c33a86690ce219bc898825f19a2335411c821b1259002e099800b1b9e))) (q (q (ReplayFast.packedGroup 6 0x44d402e4cad84ee0c541864ca98436096a652c5c50c112dde0d68b769947150c0794ca1808e03c264ec37713a516a60928e2c8b4b16942d44c99a18a088c5bf4c9392f616a62d489c092eb0ddc1ba897488970f042ab844a991706a412881e6990f06c40ed4c7f88ca144a2b7c56f004931ee2e28a4698f306dc1084379806e0edc2bc8378915f22bc45c81c3116131d663a8af7097e2c9a63ac4bb098a2bfa638c045010d31b671f81171dc531ae26084c709962e4a633c01d07553186326864909e93166290849898a7117c23d4c4f83ae15c246cc8d907351e4e15887929897088403f4c498bb22b22622c2530e0931060d481e6987b07fc84b4c398f121b6c14a43e9849644b200ac01507d130d62b185849807193c60147dd8fba1b0a616c25106a508ce21282328f17178c042843088ff197422e878b08fd30a620083a0984f17642c14c2386f218cc3624c1f81ae120a60dc70b051d305e8d2825c9827391408d8e6281ff07bc89c80fe981f39440848e3c981b044408e8ee098133f241de8fd4980b0c543414c03863a427a600c51f0d052ff606b8e0d0e7a1afc53d4a6d94da3832534c67b14d12fe6032801b03e52fd6122868697970c5c1864bc78a46124a5e2c7250ef9253620c876f86be0fda394c0b502ae04ea37ed0f903e517ee1f685fb0d121dba36ac2f7043a1b5409c80030022253236ac6fd0d6a1ca436a86f9000a01ea5ddc319213d2536121894c973f02dc07f4b8382c2021a5bbc24b03dd2dae170893a96b3191c518c5c111ef0db41fc48c98d661e62428c6970e69207e42888c9103e035c47b48c981a60364444485190a2232406a8a3096af18142e44b3586ea2b462af857a959f11ac4788510959b0dcc2d3857a95970fd42174ac98ac6160a46ec5850b06012c46e48d78e721b8446b8290957b09ec06f82a6871f0dfc1c78024957700a43824ab98bc2074411f47918f22017a3c5c7810f16128a55bc32321d12abe27390b49557185435f847a955317643414aa78a4a10b2552cef71dd605547444aa38d321cea544c26f05212a1e2af81ff0b6d2a161f284fa9507139487042b58cba0ad253dc45d098211f253cc1ff07ca40bc7ab82b1200129de22f84d101ae11f4539c29114db1b6c3c44a6b8052016a534c7d3047d1d1e359874a8e871d1c3a14a5588d6145a528c02900ba46641954a4f836e07d2526d1e9130b44d407c4977808a022a313c997130a0dcc4bb44a18c4e18ac2504a4b837a06fc3234a498c8e06fc8624a4787f20ffc28e80f2948b01d421c85f69487094450149ff89660d9c1d949fd82fe05f47b949ef823203f24edc2230362083a4ecc9d90d3a1a845a049d997ea1aac5a249d788d622f24e9c55f0af9270e025876492b73a4c08c8e7a8a8315042ea83f687d713e41f5494d843a253249ec0b5021624f24aac04701dd253603d916b231925162ca81fa928302cc05b8e7c927b04e48da80fa925b08740d6918c9253012c012492789560ec248dc45d097611f2079c46b0a2503b6079801901d9244623284929207174434148f186ca0eb2471c5d90c490e8e2b481cd0b090e661cc801d0745237e022841911bb0d7c1cd48d98a36119424a48d78c5a15ea46ac4650931234e0e882a6892f0e2c231849686c319042c2858300960d841cd48d188c612522f5c5eb0b71233e28e83f50a2122fe28f88bd8292144a45dc5690049226e1bc86330ef52176071849890b715a42b3802490b311942884841862e1a0a402c0e5054d057e06c815e8dff45b437f47f98aca16123f6c6af0f311f9613882fe8fc301d403987df8abe16ea280c45f0a011f7603a843b0bed1f6e28e85168fb30d741e583aa8faf0114044433985ee0ce23eac15900f51f4e327864b03b91f4601780a70f9f0ef402f47cd8c3618223e5c5e3085d1f2632390bf004a159c0ef47c7856203e23e2c1d9063a07640ed8279054912d61ae84b507551f0e0518035081201fa3b0c5d30ec11ef61ed806c8f73127c07f47b7895e0f3c08387a107551ed630d84588ae700b402f42af8ae60aba3d7c5910c8d1eb630d826a8f53148c341423384661a0a3d0c2bb0f3f0da41b386468f3b059c0d242a3863a0a8a3c8d13303d1097e158825f2272079a399c73305f11e3e1b1839a8f1b0f3c1d847878f2e13ea3bfc05d233201f23bac5d50b151dce2b285828c3b1874341476d89ee04fa3b3c2f7049a04cc3588767002208223b3c2f702711d961b1839e8ec315942c5475f8ba2162a3add08b087a42223acc27105f11d5e204807c82d705ac341475582da1084044474f86ba0e6a3a2d0bf03b51cfe32486828e671b7430b472d803e077a395cb8303ad0d3e043808b02d605b41a7472780be44cc2f94725a2ee017a391c64f0c920bba385c5fd0e6908ee3858724846f08ec33f82368e43113c312471d83ae06d42c5471982a600ac1934715883e022a389c35d073d0d26039821b03560d221b1c36306c2191a388c05b226a17b2386c0b921791c2e8c085f28e1304442f64707887a25121a4c24306911c160378abc8d0f014c343470380a61c9a04dc05301351be603991948deb10d48a746ed848e476a375c06f23350cae037832a80bf013c02f405b809e016a030c04f00c10176027805c827301c409c41e780a6079a03fc06f00fd02060378080840b) (ReplayFast.packedGroup 6 0x1ab454645eb94261ab4517428b971e1ab457d422580621534100851d0a2611cc320863708b603cc1f9866d07ba17ac114874d044a182c311828b004a06c42b883890755188e0fe82190d06188c35586a115a62ed45f682710b2e157c5f885bb0cb204da311c6230d3a2a645858b2d04e219542af86e70f7616ea311cb31216e2c3c2af82710b76165c3dd8b390cb21b9a116c22d0d561ab463b422d845a1a7c34e8b24845b2d0c3548b28844b14741f9866d045a0a2c01281b10d060894399422d8cda14741f98683044a08b4311844f07551f96587869f16091d364ec8a3f0d42285a114c54d04520f74336851d01e6144c22d8637103e07f42d085c90646179c2dc87bb0f821e0c36e87590e9a1f9435586ad1581207e0fe86830b42172411283230bce16e43dd87c10f061b743ac874d0fca1ab447080d908fa1c8425e8aa08fcb2a4c46d80d912351d3654786ad156908a61ee866d0a3a03cc28986370c821534114874b8e961aac3568a3a8e97285c3548a1c84532d5c34185a10b92089411485e70b0a07f42dc87bb0dc21e0c3a586ad146e2cd43908a248e971f0436e832303fa282c17c82730682281a2f5c0310a9a147428980f30bd62732399c625081e15c22f5c5eb0c8218dc22d851d0cda07f434185a10b9208a419187330e931d2435686ab17b91d2659186a916751cce30285850e921ab45d38abf17ae1ccc5e74749952e2c245958b330e6709c432c855d0e65188e21887210c460e7a2f5ca1b0d5a28e22a6c51d069b144c31b866d10810bfe16c8a8885170e540e98570826f1b9c3dd4031806204dc098851d0cda0f740a58623030a1534145864b0d060894114881f0b420bfc0fe882111fa1f943a4874b0e9a1ce435986b7069a17ac648434d84e224245c88be5164a0364194829102b60d3478748fd958a1a84549482197c21a84591481f941a285c51c81fd07ba168451f832905fa1d2c35985eb14760bfe312840f0b110a2e0c28201030604c428e83f30cda07f41ee8a0911fa33a4145840f05fe07f4098818304022824311854d089e207c4108bd50d362f4a410c55f0b761f0436e87e5158a1a6c561481f971e241c5f08bcf157e2d6c59180d906ea0ca478a428b83fa04c40c182011412188c218839f05160bfe17f881f17aa1a745e8481f8abe16ec3e086dd0fca254217fcbe10d362f7a145c43106de188c2a68201026207f420082190e42089434180651576208440f855f0b761eec3e086e10dba274c14582ff12a133a60c285a0974b2e4c3538af6966b0dd459a90d30b3a2e92673cb5f0d4e2b6a663c6a7164523f6336850f11f932463558b2898ef2f943508b249413283451b8a390abe16ec3e086dd05fe09b413982d1141131be06b80d910392aee6178c7700a62aea5b2c4cd099e2d9261cc2d905ca20aa5a9cc390905233635686a515fd221634d8afe8063052c3118031081e04dc28e83f3110a23324ecc6ad0d3e2882466c66d119a192c34182290b11233622c86230a1e19b4466867b118523361d5866d0d0618d41008acf119a186c2cb48fd8c92230e5258216910b113c44248c18d4a2762442c1850b421aa434f86ad1685188e00d82168063147433680310c961a0c1128cc68a9b02ec0784081899a133c25d8b52806304dc28e843102960fcc33684010062089404040d1898a2212040c18507e60e7c2d087210c4500c60c2818304321a0c32485a11182020410b801f036e03c40bd8ce718de00c4648815911fa1a6c47d4081873e06140c18219042e007c0db80f102f6339c637803101ae036406880810da637cc46183cb0a99233612081b103b9230e6b28dd10f8e32e2460c1850d06168410c8639030a060c10b801f036e03c4168817b18de339c0188c9102b2233446188c1066237442a88dd89923345468e8d09193633e4051843500a209443824c6f992232342a88c6e99cf316c62f855118752aee6488c8d190a31dc5fd84350146094455d41378a3a089c20a822d0106339c0c2866d04321a0c32485a1029633a409b8b930d362e5209bc649030a16846768185042e007c0db817b01e231dc6378c91191a321463e805304a202b421a813699db0364485869b121933a651e869b147d339e1138cc7830a168431286238c16188a2a6ccc70a9a155c68e4ccd88fa0b4c31782908c471a7c35486ad0c4617345a14cc79a3215447094cbf899a133c51345fb887617ea36ac2470da9112e054844a94d319dc5344a4380a6290a199c0a506650ce6126833884bf094412f4c4b8c8632fa5b5c03318952b2e1738b6a93af1474565475781461d5a3eac0310fa91c862ed87208e33047438c46f9849a1be237ac0ad0de91bb605586ec8dd700a437548178a3633320fbc1b903ed1e2e292878a902b147c4eb47f98bb21fe2195c09d06552046336866f029e008433583ff030a002a404c277198d1d5602087548b87170c86b4747902620443a388089017205440588170e8f334c3a387e099cb338404548bd86be126210ac3fb07f2008c1b588bd0429338600d8210833f1b2431e8553033d337633f867d19b3052466ac5130c8a4312669c07100e61f92668c4ab0fb133360a48c7e94f7035c53d4cc7862a0c2a661c01f0032077265fc30d06260c5c86b41f7857207da65dc5650ba616122a0c5410b9532de0888c2c9963)) (q (ReplayFast.packedGroup 6 0x25c435689b695772efc34f8bcc95632efc3568b1a9547008400e80e8952708448624a7b84fa299a491c1c3124529ce29a8ba29483190c185490b8d5a242a502c0310a3611940a585128f7f1efc4e949e597ce0c1c5ec491b808e126248cc27d062523de1378c1a828b17640a248e78386247a46bcbd30d5a2cba40fc6a7097e2c123ffc6a50d4e2c7a3efc6af0d66327446b840c806300c45bc406380c62f023d9c66f177518be025839e828b05141ff407985c625a2018c0310cee19f42ed862f00f216e23bbc0d3110d1bfe33e821519b901e603c80310cfa19dc2ed862f8cde16842e483f914620dac28983090c8d141e0fe87de80f300c42ed85dd07ba239c31786ff0bb619f452087770f6601e428347b38bb22fac34f8bce8eef17744f2462f806217742ed88e70e9a1ddc3ff88f703860ddc64e87b10f661afc36d862f103e1a7c637490794e6120a47bc0310bb217aa3ffc0310ffe1a7c35085db15d11ffe2ed87fe8eef00c43bb869f0d4217744f14777806217744f485dd0eed239e33e82ff19b900c631180309177158432d85fc904324c4405c6ad126d0b7e16f884a8f9316242c28395117500c601885b88f7f2a8c14a4505863214740a485130c8219145bf830d0ae210640bf81748607190c5bf40318cde00c40ae851d0a0a1efc3e4864b0cde1a0c181880115310c0e23580f30606191c2b188f0900313b487047c98712113c2c186430c960e2421885830b12190402187c88f7f057428e88010f7e080e405820311cd202e350880a8ee329fc3b889f68f7f19bc18c81490f7d20064e6803102ba1d3428e8a9d0bd603641ee88f71002070c54c89190abe1cec35985b50bce1a644e98375120e1a7c4108ada9233203414a490796521cec39e86990d7e274c48d83750fca0a3457148018cde0bd4400873f216e1a7c4f148f78d421ab44dc48eb94e629ea474c6450625235e10f87de90a3064c4274821889e187a409c26f05aa0a3a3b8c26f05aa070c147407986ee01e43b8480f8d66179c2da480d85a6439a405c6ad1219200e28f831919b12006502869f13ed1ffe57986ad16e91dde35689f88ee3036420687710eee1e0c36b848102be116c09885128f8312fc2fac4cf17450516011801d02890c1e2b085f50b690bfe17f8ce119ca0c1a3dfc5130e8f18dc34146ff922a1a7c48346dd887e1892283cb6f0d3e2e02183c319029203bc0bb42ff803e08420a2c36d06be313a018c3170cde00c40a2830705fe1cfc28390c50c860a0c1fc801d06be022411f858303b90bfe55887eb028a0f7454c82fd151e0bfc3ff86a50d4e239a17fcb5705fe1b744b8429395460a4a36ec0d90d5a2f6453f856105aa1b7454442ff81b21a943538a5d16420bfc2b086dd8e761acc35ec5b50bce172232ac7470d4e1952317c2930c5e1202183c031062e1af455883070b711af60188145062e1b7418386ff139a07f41ee874d0bd61f7c3dd87bf0f061af43e08801121a1a84473480187ba07f42f587df0f761e0c39c80d921c2439c25c8ccc8ffb09f441047e986da15d23e0c6ad0d3e23ac57980d906ee1fa236ec7eb0f8200c436e814507ba07f454c8a8f05fa20043ff80d912e21ab45ec8a7f0ac209bc16a87fd0b75200635286a71642239c52e856101b20bfc42885ba8f8307f4018814507ba2a645ab82fd0f821fae54986a5198d1f0654787c10fc21fac06c87ff92161ab447447eb8fd62c9c53f8bd304de0b543ef87fd90a20a423f5c6ad165e1f7c1bb87bb0f7e1e0c35e87e9890615562aa840a8fc32bc43568b728f831a9c3528a8f163e239c52e8b2115d21f7c1bb80d905b2166c46b87ba8e8f246434f890a8dff1b741a6822311ee161236ec5630b0615361af83f88a0b11cc0a68512869b183431043078cde19242d0873f0b920c1c2828b5885fb0cf42d0422997a612ec5d7415d86ca0fe20a2c51f02920d32018c0310a3a0c5c0a58cd480df2c748498b0e80632de40a2854d11c200c42a686ff03fa01bc0ae880b0d5a1a7c407415d806215340fe86ff00de1d1c5bc8ce9045101be038806f0fd220043fe87e10f821b5c36e815d05fa0d2c3ff454d96f2052c2a646ff80e201bc40187eb102620340af86ff19a521063378840917b009407488bc90bb14bc5ce43938a420e4c42e403180622de255ac9790d5a2572442cab50d42221255acb010d4e2e62558c8cd17492306460869d0d362f8a460c8c117ca1a8c5f34aa195421aac35386ad17c52a8655086a50d462c92550cb410d522c9a3f1d1650d421f8a54cca99153b1a94353869b16512a6654c86a10d5a2f9a54ccb450d3e2c9a54bc4b921c12a4e59e86ad17bd2a3e54786a50d4e285a547ca3d0d5a287a546c021003a03ba51dc01d03b928e62368024946f0bcc6994a1d86da0ffa504c33d0b99281e35f87b092130ffc47ec36d06be160a470c217037e06c42c248db87122b22412d09321ca246a410c6490cde191a40fc0d901ae20923d1c025050a1d6623786468e67117c28090e508f5195634d88ea8c470cfc2d042258ab2438c3d14031806205160a2851d044917ae2f586a10d5a2f522f5cb310d3e2c7a145ca9d0d3e2a4a112d0a30a2500c601882250a9a0f7414585b98b721a843568b948b732bdc34f8b00851707f42d085c90646179c14585eb0b721f0436e87591562) (ReplayFast.packedGroup 6 0x2bcc5dd829115c52bbe35686a90d4a2bec0e78aef15fe0d8457e4aef95de2d3c35686a515f61fac5508ab10fc22eec1488ae095df0c640e78afb04ee2d3c5eb81310d5a1aa453e836116762bbc4368b1914c62eec5d4845f15be1e5c14686e316422c2a5ebc6ad0d522a4c5ce802315422cec5778b1915fa2eec1cb828d15bd2d3e57d8b1f863209dc0a48215a18a2c7c28f82150a290bfe18c8149039e2c7c17f486389a212ec43146ff8a3e052437f851489b7136c5a74361863209dc5ce81470cde0a441b04b9d8bb22e725e8c5e70a5217225adc0c5020d0a4618c8277176a2d6c2ec8291184e16140a391a0979f11b432349e587ca0dc45d487330f32134c04086b313ca158c325864708da2f3a5e6c31904ee2ed40e787fd028e2d6c5e68bcf873642942c34bcd88da192c3378b5b0c8d2ed607081d5054d0d863258b350bb205941b082a70c8e159c8524b418f2e1e0c6294b218a564352315c3e5213613fc315866091d719c42d547fd96b22a4c5bf801b00460e6c2c3472b871e160a35ec563039e0c643fe872b11d6051c35e48eb8ac61ff40e790e1094e13b2357c60d0d5d22fe2b383ac9177035c47543038632052458f88be85bf0c0c16f85848e572d6413e8b7f1526161c00d8023072e0a341cd46bd95921af41bf84748d7b0e9c1b046af8bb2098c3104137826e2a8428f83190cde2aa217fc1490a3e0bfc28a469d88d60eaa09bc137151d198629486bc826f04dc2aacab1028b1a943538b10826f2bec09b8145153229f44db86ad039e0c644668aa10fc21fac532845f05220f94137813121361e64357866106de155439946618bb2312434e865b166d0a462ec8b9d06060a0c142838e828b0a44330865f0d4a2a643f58a7d15f61a9c5508ae9028a0f94176906885232a643f58a7d15f61cac22f86a70d4a0c645508a5d16422ba42ec826f0ca60f9434e836f05211cae35386a5039e2bda34ec3030b0604c42ad90df2135195e2b18586881b176461a42d98bb2162209bca8f15f62f3409b86a515621a940e782d916de117c35686a513960f945da8ae085b31a943f04137979a2bec5d381cf05b229fc5b98b5f16a22efc5ef826f06e204dc2068b6f18a510365b983e50f0a1e0435790e3081613ec848852917c62d5c45d8bd8826f2dcc1f28be70cae1a745f185d9026e312461a804b06c22d040eb413797b204dc4f242df80961caa16cc6a716221a9c5748a5d04de0b6416f86a70fd60f94148837115b50a4618c8c530e661e143c481310d5e1b6c5ac840d05220a3c03b80cd038205dc33e8584979b073c46681cf17492eee22f83e5099a2ed61b8844108f6102c3578784975f117c27e4ba988be426a5d3c31902862a625d1cad906e22b9a5cecb5916fe16125cac64b0ac6191a5c7cb7506e22d825c3c54310292dbe5b78878925f133c16fc4d309ae21da16ec92f05ba0b7a5b7c4d109aa2d7a447cb9509ba223a5adc5690ace2ce25acc6430ad22a4a5a8cbbf08be2e4a513c4811725288e5118a27147a13345194a2396a232fc26c8a2296a328942698a2e96870b8c4174879914621e4266888c8e8311a4424884b05ba214a264c2e312c1131617189b6897b2c845384397803e11d45a04081872e0204262888d18d62e2a1cbc4c9097a0e5a264cb87172613245a544bd897e134c5a8446998720b5616a8970872f2d7c25e8baa839f0c642348385072e1d0413b80e5054e073c59c44698a460c6423487418a4619bc18c8aa90e821d2a234c27701ca1264153846708d24292593c319061a05fc0b947418e820e5c1c28b2716662d0459c487594120c32262c4dd098a136443a4b398632282401281471525050e0a1880294130a0c142802490af3ecc1a38fe28e83148c3a084650292145c57d815c8e83282459c8a7d0e8219bc18c852315522d64249849901ba2bec59384e521ee041c5a142d585c60b54170885696b32ce453e87410cde0c642918aa908d2118c57d8107164e43dc5a1c4510d5a1aa458c8a6315be2c2c4368aef01ee14ac2208f86964f0c64337852315522a82592c3ff085d29f65a182fc8e830c643a08817902e052458f4a7194fe0b5459347418e82282618c88a1830e2c7a3a0c66f0632148c59c8aa90c962c9424984991412033406e8afb14fa29c43a48aa114fa168427290f704de0c8c083845105221cd43a088a107f62d6a450cba9056a2282592c66f0632148c59c8aa90512119c234846305fa1d245508afb21ee0ff4083845114fa2d6c59282d516b12d6e355886716222ba456d8b0507ca110c07b8f7e96b311a4231810716e22ef45d488a107ca03dc1758f6894fb29f43558a5c94e30b544b341378ac204da328c6510ca629c25a1c319030e200a504c66f04fa282419e830b0b86191a554c64b15512d06325866f050615a43234b398a460c64325866f0d0617641164b358bb21cfa599c48721c12cc6098909a8607160c1818588965f118c272849296430b641718a5c963f063486e48db8bbe236a57dc64b0bbe1eca569d0bf03ad200e13e833d061914160fe827d067a0c2a17fc51f10060bfc2ef8504940b1e5c37190d4917b1b8c3cb4031940a0fec50288bd006121062ee884090bb14b442e48bd8c9a176c29087b307fe008c010801d06d622f2183c6a1060e2c82560c1c312491dc63b88b26957f))))) (q (q (q (ReplayFast.packedGroup 6 0x126c291840a89371abc11689cd0b720e6422f837707ca274c3d590e309f614a4018837707ca07647f742ff85be051c0378649026e0c6433782ff0a461a0c2f28393042a2734357819d0a961d341f2803103b2126c30ac6a11371126e5828b2911ce14d47fb42ff85be051c0378319072608544e685b90d5e067422f83e5093609f417f449b8abe1d340ce849b0d422c1452e85350f0d126e3858b2887272bf416fc2df0bd220540a3806f063226cc13b828d134a20e44c4899512f2135428342df80de26cc16f86a100de26e418c82770726051c09b866f0c92299c0a4813100de43dc24d84b9107218ac30a899e8c570c6413b89df128d185632e855f01ee269423084a3131214a484d83e50b92203c3cc439380de26cc18c806f04ee051c1c98995152e269428389888947209427e4393828e085216fc277028e01bc18c8b2315d20b7c40a85e916222bdc17fca970a0d0b7e0378867028e2ba4591827706322c1416f8a6713be04c40a48a5d1622197407b846121362aec3cb8b290dc614d454b84a285bf01bc0a38b2304ee0c6410a8812828f01bc0a386ab0cde0c6429283031369051e4b3806f8c9204dc18c866f0d3e1ab416f85230d060bfc2f28147042a2c7457989cd13d20f940378a2103860e4c205c66705a61efa1c9c69f0d5a27a451081c3163a1f942a5852b006207647fb406f963a17a403743618fda102a184c65d08c2281a0a3ca7d169e1ab44b686ad05fe0b7c87b8a670292259423b814712bd0bfe16f85230d5a1aa418c866f060608b43a48a7d0abe298c17f8a830e962c2c137865d06122c6429584610c2a1b4486a886c8613148c0a484651182145c1c988c885ff299c2f4886d02620524585829116310b7e16f8a49147e27e4356869f06320bfc58e8a2110e222443998a7a85ff0b7c5248a3f0d5a29f417f8a6110d6286c3998b1685ff29f416f8a49147e27e435682ff06c21cdc1848a0f0d362eec42f873314ad0c2652d8865142a0b5c48342ff947e27e452482df14fa0bfc18c88a10d5a439c169862b10c60c2452c462b9676284217fc6ad15ce296c58189e110ca28541bb84bb0c550b7e5248a3f13f21ab434f8137063209dc4488a7d05be25b4356828d0e6e2594283895e85bf19240b2813105be2bb45848b1709760bfa16fca9712ca117c28382df10c129264fc8214947f1ab44b049f98d521ab433783190a4a0c0c4b749df85d2277a450c8a10b411ff61f287fc8f630d843d8478794921e1a385cbc113f2157c5408bad0e1628fa409caf7160a2a4c26088668e17070c13784610cba1c2c4094abb88ee2c4457490f7028d2abe32e826f0e152a4e588850715d1299e291827701ca2c9a52cc6490632059413b8afc902b151440a4a4984de197437347b18a46118c2728b2f092a01241ae839c8d771aec3d84a07a1be424a396c0470e592816292830293cb0ba487349df81ca0a92431c8630a0d01be13b831915e62c3c59f887111220f94230852b01ca01bc152879705d21b8c86a8a6691232bcc58e8b3f10e22c0426885068f7f139459788d106de03343df457d86de15f2297c52d0a5e2242181c5db0e7d08561818645042925763378a49152508560a48319042923261f98a088e6f1334268885e8de71cdc37948c186320cfc186488588c214ac8c88825917a128a3fec501119216d223ac02308e91f8e2408a0715a11cce13782d714ed1af65758add17762caa34dcad710c2277c52c84cd06ea18ae06b82d70c551a5e13b8af91626146c0728149164d051e2af82770632258429180e5054e2c9c0e08131028e1eac2be837312b9141e1f2837718a61ccc3c281310d66141c862449b8a46039424d82a700960d8c1ce462b83862d4a1b0c2eb155d0a46230829085ff2cac5848377168246420b2c66f1526431400f816485bf296457282918a5628148c841cf8f3e0eca0b2c02308ea292a0a3d0e30d2e18aa09bc3190cde073c57d82ff02ca0b7c09b87e304ee2c7c5da83610262051c46082910d7a22143fe869b16e627945af47fd96ea27945b046bd97821a6c55d4361973a2a82183c36f184d0b7e0b282ff15f6073c18c866f139a08b42dc8b350a3e067422f86af07ca0d8416f813121361e643598307152e1cca183c22d06de2e3c624830685bf1af40b2822d0bb20c645ac82de8d7b0d8457d81cf179a20021b0c165045a0d841488b4e8d5f2ba43508b7486c319bc18c8165045a2cd428f85d915f61af4357416586320d8409b82770cde2a845548b9d02ca1bfe53e82f105490e5e3f086a715d10d8617f8397039e2bdc3558b9115f629f41b08b4e872f2bf41cb86ff05fe2bec0e7831906c209dc3a48adb15fe20941b883e521c21ff425c81310e650e5e53e90e7072e0baa577c04101dd0e5e0e786ff051a0e5c5774aff96e21aac5744aef863209dc5da864b0cde1e7c59c4adb96221aac5de439780460e5a412cadb0d562d7237fcafb0cde192c18c851f0d06151c37f42ff839e2bfc2dc8aef15f62bfc17f81370d5a1a7c3a689cd00c62bcc1f28bbb15c60a343f2882501ae21c25a7c2eb21cd2cee4308a5904de29da483ca5b142a21945d1826f01ae241a590c5830096075a507ca0f17762842555c65908ba2aaa57fcaef026e2bf68738a7d05d52bbe0e78aef0b722bbc5a786ad0d3e2bec4e6822d00c6) (q (ReplayFast.packedGroup 6 0x40a4762821f1fc51af635e821b04423b0a35ecebf043a3f7a357c53308d6191a17cc1ff05f11a6e02590fd07350f862ec858483e344bc0f8821d07c11a6601a87568367190c0d98b20821b31b4090810d1ca51986025858282f305d40bc866101760614024800b0d2f0d7c01240b3816603ea333c39b0ace1612330c023030a197e2f8800a8cbb0dac1fb4653859a062416442ff849a0bfa06dc31d01b5194616f893085ff0bdc17f4141828205cc0be80ca8c5b2b541928a8a8c5709d4323461785ee20b22f2c2b1013514b634f89788a0f14b44d540dba14a15bc06d446988d2141a2ddc2630c49036e06d82a4865b0cb46af893e8993132449945b7a0963fb410d90328b6b411c7f5821b205915f606d80248adf09e413d80248a6709fc2994535808a1c52266c9ed13ee13344f9453385020092198c4530c490cb61968331129d14be297887309ba2d2a297c4d7099e21da283ca9b0662299226dcb6f10f2136c5c94295852a24da282c0e5055112561ea90e081bb148c84c802501ba1252262c18b05a112f60428aa6894714bc44c85351125128644e852b112d126e4b88acb107d11de565882888d30cb41948a52872f02f405f8646861314943e542df85ca2d0a16ec2e110710a5626289668527126c61c82dc851f052428b426f86ba0eba10ac55f0b6905967398f3f1fb23f847f287931f61050e2d385a312fd04de76982211ff901be0a1813708ee01bc3ff8bd2828701bc3f58165042a0a14141826d0c8a050c291830904de12e424a8493019a038c1b7828f0526211401284df06fa27aa147c143042a1914291826f0972125407184930612059413b8283109e2ce426f837d144909be18486a704de0a540a1855f02ca085413e82770c7209b403784bd1542278c58882df03860e5c14784a307ca1cec5bc869905de2b3483384e319cd0c260b2806f052a2efc10a8277147a27dc0e181430a4609f414186390c8a04dc538877115421cec16f869916e62de417789d307ca3f9c1b7891b03bd0a5614a814282cb059403787ea8527070c14989d285ff02d48d541658d4a050c0b2821504fa18e4136864500de09bc23483090a460a3c39d869913a60dbc24984e30d5a2a8457082df06e61f820b2c1430abe085413e863904da01bc3568aa1161a299416f87e1052a059455842958632205a137c21504ee128210ac06f0fd6050c137829508ee148c326806f0632157c17f86a715322a844f18b1105be070c1cb83e50946118c53e895d097a0852251c6a716222e9c582846109450bfe2af814304de0a5423b85230c9a01bc18c89f703862efc54c8aa105be2dcc1f282ff08c629f44ae8a71042b04c410a42ff977e157c5d58ba708c20bfa27fc647098f15b42b744c389ae229214ac29508ee1306353896687030e0424c429588ee01bc51e8a9900de0c640a180e50dfd085614a87970f76085214ac6e10e720a5414780cd0c5a15f424c430983860c22250c06f151d126e23487411596287a137c14906321934232895c842b198427f414380de050c54c41fd8bb610c20a1c143026e1ffc0a1813700de235a0a1c1fd08ee128423b849b04de07f410a8b8700de0c643f586a7151e157c58881c308be050c251ca5d097a194c47b44a18d4e278a24dc26f03fa08545c3847704ee193c03783190fd62a84353855f05be2c441cb8a9308be0ddc32f87e30af603343d582a721c62cc45bf426f88ee01bc5d241fd842a2e1c23b806f17262efc5a881fd00de2f7c2af831904de28f487485a10bce14a486e813109fa1e5c3cc87390d661dc428285b684df193c6568131154243a416f85e70ffa0e5a0fec47700de2f7c2af8215170e2d4419e8a7f03fa28f43b8826f0e6a17f432d8aa108162f620fec47700de2f7c2af8b93042a2e1c5df89f70632193c55082df072e0f941bb81fd026214043cb87990dc21f7a0fec27716a22f7c8628b7f03fa0a9c2dd80cd0f761e0c51344778d4a01bc3568970881706345ab43938dbe1b3a184c6ad13cd0b562cd89b0842b01bc10a82d50fd62e94547855f14fa12f418486a70ca2278c5828a5d0386117447b43099756117417fca7f155e1dc216ac21500de0bfc3f586a50d5a2a3c2af8b0d13ce11740e18a7d14ca09bc32e86170db60b5414742ff80de233210ac06f0632193c13b821505fe1fac55082df072e2e9418486a7177e2eac28384c111450c265918b0518ea2a4a17fc21504ee193c03783191542233435286ad05be2c6c5868b3d15e231d428342df8bb61eca10ac277063201bc0a48b7f10060bc4299416587ca0c220a3c26f05ae22ea037c13700de26bc09b806f0bd629f418c866f0d521ab45968a05028e085440a87b102c9085609b806f0bd629f43568a5f028e2864137866f06321aa45968a0515d62cac583821521ee2b742618a4916260f94295909306121e5c37184a0842b04dc356806f028e28642f58a7d14be2be45248b130e6621a20a3c66f063201bc09b86a90d5a2cb45028147102a17a40b2c28d16261af457c414780de04dc35688690bd629f452f8b07098e197407b814708ee299c34b81311109051e09b806f0c9217ac53e86ad14be21a458380f70cba131c18c82770cde1aa45968a0515f2117410a8b1302ca14ac09884a280df04dc037814705be0bfc40a8393139a06743a6828d1582) (ReplayFast.packedGroup 6 0x31546f18a2514c113c652983c5055629741da849d020a18c437484f101f9289652983c514ba0ed410c8189030a18c437484f1144a17b46714a6194a60f1430d8a5d076a1924326821914c213d470c4a6180520274027843b14c21c14200845294c318e4324864f04aa37246ea91a7095e464a529ca2314ba10fc1da864b0c6a19ec32685dd043237bc7058c2b14a60e643898a210c36013c200840f0036009c0258c631c4237fc29e823f013a10ec10b8705067609546ee4a5d8c92193c1798a5d077a192432781d51b89297e21e8c9694bb288c52cc6490c9e0bcc0ea8c1494af10540ae4a538c92193c17682931b890bbe24e8a2122ae30746f783c51bd212bc31886e909e203f415582ee9493008c00e8a68944b00a404e864b0c9a0e64200832b0da645dc02d46e98c92193427a8cbc8c6319243278a5705e6075465544f1878a0ed4324864d149228945108cb31bd213c410c83b50dd2457c52983c50c62295e324864d0c9e045c17984f51b7d294e325864d1bde0e6451084010656318a318d0c30d921bbc34486e90c6210fc1da8219078a29245128227046228846bf8d391bce37a401681ab0c3612ac02d81c71be237ac052859d0e0e34340bf8dc89493430c3648a3d813a29aa512c6490c9a13d462e4a23876a01b221fc3b5087e0edc1dc806d185510fe1da843f22ae28846f783c3183928860228712887f177421f861f076a19e432586390cf619343278a2307322884216823f0b8a0d7c1cf801b144a085a513c5c50c6a18e433d864f06ba1c4c1d6801b04022896186803094470ed46f783c300da3072510c6790c9619341cc804b085a0d7c1cf4a1f8c021eea188c311030a0c2a50dc1b303b125ce50d897303360654459497392ce064c45b46158c2a1ab434f8972943720e441781971031185630a8966943307d416848e79262239c4b4452d8a5a2b8c3568b60941f174430f8601124e4382503c8dd0731281610f821d1e0927e62f190a093ef07cc2cb49ed93da27dc713821b1c5527de10e821f1ce127ce74085791d1927c6248839e93db38a473782211ced1f262ef87c89117113c340867f071210c42c4888b0e4127ae2ef858293d3177439f49e78042082c1428761062205341fb49d58a86172242ad199065521261de83c313aa379a40dc64d0c9e212442a80d91035278e324864d09e127860d7874883d706a40f5483f958226ba092c83f023e043c09286490c9e0bcc4ebccab02fa341241fc9d70c9220fa4efc2f31b89275e4eb864d0d4a221a4ebc4cf10cd115620a845493ab012c38949d38d86016a4e6c4190741268620f87d69327192455044cd8c9e19243268a230c9613340e18b9716ca2f4a389c64b0c9a1c4a47dc637030205f425b42ef8c92193c17782931b69232e47d80d71195135e3568bd88947264c26b89a08943128c25088a4938b12dc27183ac9357180c466497f8c9a0c7c3d449798956108a1b5c36b0a120ffa4aec397004924ee52582109237179c55b48678d4e219a488c5e10b09199e3338024920f15242d0430d830e0c3232ec46b0cb912a625486fc91ef1934336851b0d0523362e4818d21d1124e29184929193010c045489188c22a1236fc56b0dbd167e448859f02ae3e52460c5df0b1122ee20a8041011522862918498912f19ec33c8172912305642cf488584a207b243cc1a710ef17141084873805e0d542038c2310e3027402f457b86e615ea435c86b02ae054c75c486b9d6605647cb4869803a01a2431c0210755217e77681551df1167e75b81531d6116662cf89c1139e16644e345a3938224ec0e1892a8b3f168c4df859f1375168e2cd85a313891cc6016805c8343068431e87308227217c4318115022639e2431c85f1c9a04ac729485f8252049c0888f6c908f43e40fa484582223b92421c3c9234d205e014805c8f33006440b44778f3211dc71b48258d821bb240bc02107391da63b480f8902b17842c14813836e07ca407c17d02e5200e01d80ee8ffb0d941d947ed8cfe18923f2c3f50fb51f8e0538c1700bd1f8621984488fbf0c5415347d58cda147c39f44dd89ba211426788428f7f27cc4fb84d1108d137626e84d713e11eee2b585968927426424945398a720aca3d9c04b0d2d115e20a84568f6310e421a843d210d02be05789d4802f0d5401b80168013013c00443e3805602d40a980a502760f8c02e437988060de23bfc3bb080e1dfa199c54f06651eae2e2860a8f3304740888ed88f27146c63f4787a1b6056a3c1c5c507f11dc61c58c268eaf042c0848e6c8bfb09c42fe44898c9a191c24482a68e970e2c56447498b2a07d2059c10901651b7e2e886de86130214184428f8a3e0a3a3a0c669155102860508b6a8e7317544eb4737813e1f521d1c5e107451cce28d89108e0f0954383442b80a24402214c42b0cfa10a22b6c56d07551c560c9847c8817102c2e7470b81b23832380c31b0d051bfe024839a88fb117c06a847d0e0243d2370c60d0c3d1b560868f131cf2042c7b642cd82060b32333c5330eb119462b383850b0518b605086d48937199c2c44477823a042472543e3a2961b12100c2010b2e180410b4359809203ba16fc62d1689075624d865105be11da06dc1d501b507c61f181f106b11b7e30085ca8da340b4823821d1d8d0c360c6830c8d5f19b435746bd8d7a))) (q (q (ReplayFast.packedGroup 6 0x2c411882271a5a01cc026804f002e193432785dd0c1e0c44639802b058e006c04180451a7205040c087491a8a34a402f843504961fea0a0cd2d0c6a172c6a5815d086e34ec1aa8140858f022404080b10462013400b860f058e10d40c08d448623010407842c78c9a193c2008085089203c43be8c7322ee00ac02f414188061ba42d9877b0dca0fb2040c231044e013431a85dd1a7e186c2e58d4b0462089c69686790c7219ec31b8080816308c41138d2d009a19e431a86390cf618dc2ee80a91a7e186c2e58d4b0103295c0c0817f02f60c4469d85111a8a34d43148cce809b0134052809d19ea23e461d404d8526050402680170c96193410c80811a7e379c68a88f90446012c2fd8c5b149230a452840818282013400b864d0c9e086405882c70102343462a85fb0dd605440ac8ca1191102061118a490cf2192c324864d0c9e177402583a1085a0204325864f009607740d781a70c9a088c52483a10802005c10c85fb089632845288c47188630bc125802b00ba1b0c36686b10d1608141fb85b1186e0ffc27b83e2889719e433d821902a205d437583f70efa45dc8c543f78c1e1bd40c38c5e858f19343278cf51a7230fc35c86eb02a20564639804901e102c60a0864b0c9a08c469c804501620d7c4e640b1828208c469c8cf50d72005c326864f0c1e34ec163805d005602c2163c4330d9a1a2c37a844b1a8a33446a04141809a183c1b7802f02820fdc1188d3f07721ae402e91770d9a1df416386e91a750b1e11886b900ba1b0c0998d3f044e34b400b864d0c9e183c34586f51a8a18c45bd878b010603c40c38c73199e0b1c0c682f71a6918c627b850d0c62333a35cc6490c9e1ae2318c64d0c9e0f8c5778c7287ef01340a0802f06de005c33c867b0c9a193c2ee860f086218c462d8c3f0772088c2fd8a4900ba1b3434586f518be1ba462b83f709ee143461b817507c6328461746e988061f82318c01704320a4c01786490c9e18c469f87c30da645dc02e86b9824e28da318c02f0c9a193c2fd805d0dd61b140a8815922be32843e18c8c8bf71934327811d12aa169a0a0c6490c9e020617981d51a09013602786350bba186c0a0804d19ea343447c8223005e292467e85cb0102346429ec3cf18c1020630d8d25049e30ec68682930cf2192432685dd0a7a17ec592808113aa2a622fdc3f91a22101c2d98b468a7b186c6928219089e0fe4688843b080e1c12026c1410526186c00b86350bba086430786b90b1a165c205853d089e0e941e7804d1a7237a447c81af0fa604a462a80470dd60564644404d809e18d4017804d044e08c469685cb1a9635041278a57025234ec3ee805c809b18d4324864f009a088c0d787d30b96011c1fc82f303aa169c6df8db7189a047401781590efd013602a867b0c9a193c10c8d41047e30fc09481b70dd600940a880ed009914f633c864b0c6a18e433d864f0c620eac2118023003a14f40f981dd1a9634e469d85fb044e085c61f842f061a0cec2038d451a6a1a345a446318432127437488f9035e441c3e982ab020a009c023863100ba1b0c362809122be1cdc07e871319651cde6318737192918c609486308e2747a436186c50122457c07e8c690e6e30ca374c49d1a9234e42fd88130556041464f811101fa44d48f445fb9a96192c31a867b0c9a08fc69685cb049e295c69d83550b662d8c5a683770bf51ae630d804f0c6a1774374910503ea293c01181a71a5a172c1d6861b1a96093c0398219089e0fe469d85b308761ae2374c1410526186c37488f9044629241d6861b0bba18d414981410dd2088c2e588f91492013c10c844f07f21c4c6f78e2118c637fc6b7802f080e10ec62247138c92205c6f88c651c0621cc20387130b36264240bc713009e163c1e78d691886353c6b08129102e093c3ee47138c92271c353896a8dd3192c3268d491a9634a469c858f137625f44cc844f06ee26320a0c64b0c9a05041e48398887f094c36341418526177410c8401089e107c1778223187e00a4195813b8e4a1b4a058c35918e5005e324864f05e6193c32481d5087e193c3258cc31a6600b40a080b91956007c31c864d0432005c08880ed1a0a05440bf8167059636c462681f3013a01ec6ab86d3056246046454017828202e405d8cdb0c9e192c6618d33087e013c05880210032007c33c864d0c6e1ba40c6817f1b82144c0768cdb00e219e4325867b0c9a05440ba8227010a35dc1d083f7035636d46db801709f21ad409d46e9995618e41658db103e6355c0d4825e8283007c33c86390cf61924327863705e607542d386e90e26032c6558141030a0b2c6d881f310360ac46ab47138dd2193c32482f303aa169c060817d19b6341444b815310311ba621f864f0c92075417986e90b4d187e327864903aa0bcc1498dc50c3e1ba6085811d13ad187e325883b106215e41ea8db48b4f192432782f303aa3202278c829106a036440c443f8032019452c42ef8c9619ec326823f149218ba149ca5d076a18d4324864f087e186c17782ed052636d438990ad003627da21fca531446297421f83b50cf2192c33d864d0bba187c6108de710920e64510823f144e10b2177ca5314ba0ed432586350c92177430d84f1044e288417785cb1afe37c42118de30b6626f42d389ca89e3288c52c82ab14ba0ed427891a70846) (ReplayFast.packedGroup 6 0x6c03280939d2e004e0498e9900260aac1e0401381263a6471280a503323a04016871100b639f436186c5030e02443198e95016603e424e849f00263a4c2ca83b10fb21ff41e78e8d1d1e0de474841998126278474c418f8e1239f2049ce25014a3a2c049818f1cfa061c74a868d066e3a1c30981990dda0aac397910722ee34ac74043379c4a02940c78e7d030e024c74a843d066e0aac8838e81192e204c0398e84866f3a2c74a868d087a179c05291590d121c1c2c685cd220a1fdc64b8e80833302941a38199066d063e0c880f50262063c03880930bce38946188c2f0b26008c0dd81af036e3a0464b90f9087614247474593816e024c71286b9086e10ec7488e8f0bde0d947128c31185e441c1558a4d1d1a012c85683c90d2e14cc2c9875907551ae605b80711391024e7128093049e09541248e851d163a1c0db817f0312061473f8e7b1cfa044435785ef9d0200b42f787108d5f441c19d89da8caf013c129858f0d0e17dc00289d28c6305fc0c68e7f14be3a52284c5090a820daa09dc595093a04ea315c595076500fe0fa80651cf63a5c01e803f13e6195c3f385fb00da0f4c7488e7f1d26155c08a889e8c5307cc00f81068c3f10cc1aa83ec8bf705f421f85fb01fe2e843a445fb9d3205fc745868d0a5239ec2e58e93093e03fc0bf8ba103ea173454f89a28b970f4c03640ff9d0605fc745817d04a206040bd8e7b1d2a39f415889410b961bbc8958c4101fd172e5cf87b9093a16ce74985a787a6019e633806681ff44c4740400f80a20ac40078a03224e460400881ee801f003400780fe8b3f44cc02f435b886a0d6a2a6c5930c8d07860f086f48a5f01cc1268a0289bf44cc0f644dd86c624a226dc0a900bd13663228c31185e16340e744b1879a440a256c40f0a9910fe0c08e9486a7163c21f8001001e1e42173c88522661f4212dce7b12b60d4a0d0c25b068e0682172c4db0a5e24bc0fdc4df09b2221a026c595009a0b941d987fd03f50b96173828d05c90b9e026859511e20eb40fdc02306d207ec3af83410c190b9602683c106822a62149c29305ce0b941708af085cf28441738a2a88d3118c4e2444b91461ab443744058d4a219a1fbc7ff11ad0f062ca81f88743167c552432f868e3eea177c4a70c8d05860b08e6b1f8a045c79b4161982604640968f2e809b013400d8748809b165402687fd120e18342e885c102c220248e282ef03f10b7e23482de85df0d942b7864f020a18ac35787590962197460181a5029e063a171cd3f1a72102461f4161809a0d942ca87fd03f204143a4801b02c223c414682f285970b2c10f821b1d450b2e74e821d1e790b1e26e87be82c314cc165404d809a0582149c881109a0b8c4304205840a3c642038e90840b10242018e8e809b165402685d10273241c30640fd85ee082205ac0a9178a1ba2059c11101f901362ca81610e92241c0dd858b0c19005e0268a590c92193c17980170cf2192c326864f0bba020464091311a6602cc6df84050f7a449405a81391b8a36ec218857908122da443f80d7145102ce00b8081024a320200bc017016505863a481418b2a04ee01183b281671934327880280af00741d6404d8c92193c1798057044e005c324864d0c9e013405985a703aa35dc0be8cab034a04940a8816102fe36fc66d8db109de0bdc24e893c8167059c188404d80ae013400b86490c9a193c30780811a0a029457785a7023a04946df84f50c3e0ed46dd873102761b34048868b01661bd46e040b38c921934277818b093a02cc655413b814a00b4361813b1b7e04a41e0873082771de436180a50c92193427784f5076a017437a81111b8212b465540818c92193c0ea4057816a0a4c04082190dd60544324864d0c9e0bcc0ea80ed00ae169a040c08101520a4c026802d043202d40a0813b00f50506327864903aa0bcc326815101da169c0ac810b13ad0206149804d005a1924326864f0432020417981d5016a36ec04e88710d8a457c03d815101da169c30f81231b7d020614986490c9a193c10c82f303aa02d43758151010203b42d34081989a1bac02bc15902ae34140bd8cda809b0a4c04080b500ae020404182231492013400b82190282081420481398c92193c09c420581521924326864f040a29420a0c0a90c961924326864f00960e842008a5105e607541ac814080af020404182231492013400b864b0c9a177410c82c700ae0bbc02583b5074210042278c5b013a294202bc2930102020c1118a49009a19e431a86370bba015c62d861b0b960cbc62b83ff02f60604289432f8c36319411185dd0c6a172c62385b318ca19e431b817b02fe060461b851321d2314462f868d09f22f2202bc017009a020c1638219013a015c52842c78c921934327820585e607544aa81418b4e042c0be8caa80af020402b80b58c92193c17981d51899015e20080810106088c52486490c9e015c1fc80b5080e04e617981d51b6902d6324864f05e607546db40b182f6144a02bc029044618d42ee82190b621b7c2e591050c3635946c281ad0496081402b88708107192432782f303aa34ca040c2310102020c1da83b9144234e2041c081016208c41138d2d00e60134041815102c2059c6678c73005602d4027818100be05f40bf8d450d86327c69a8435012204cc2fb813902160cbc07c40838102)) (q (ReplayFast.packedGroup 6 0x127407c82b30bee198c3bc844708022dec27b85450a763a5207cc36500063a0c128824b1d163a140c2818d18f501660028e9100063a0c0298e8f040a0d54223877d0ef61de43b186e50bee0de41f6824b048a3a042d88e851d0e06c4111821080a321a41d640138b1a004c02883ad11e20d747478e8d00ea00bc004401380063a0c12881e51d160924093801280a316340288e9301f23a5c09f8001027501460018e8307963a5c74681b9005e3a64004803f80e601d40388e851d1e39f43fe85c5030a04e2002c0051c4a0f44002806d1c49001674b80031d0603f40528e7f02fa05ec0bf8e7b1cfa3a2c1588051007e097c37790c3000a44ac36480590b1a2212028c0fd014e3a1c02880f91d320f3c3da4127a26a462a07ec0031d0603f46188c2f02563a3c03a81bb046e03e41248e8b148646041278e7b02fa12bc73f83ab024e00843db8e88849f0944158870303ce163400883df076109260bf81891cfe044473d4237837604ac747807500063a0c0c78e9501fa30c461786571d3204fc749823723d234ac02d8e8d1d02009c00287d906ba42b4253858d0b22191c3438bf51412092c74389db1d0908de0018e8300a61b0c52282450f6a3a1a09fc0031d06063c74a83c5027d06ee0958e8f00ea000c741818f1d2a03f41da83cf1d2603e409fd18b0d8645dc0488a431d1606240c28e7b093e0922095c0031d06063c07e812b076a0f3c1e480f91d1a462c01786c30d8a1b2c09986330ce206e474c813b049609147428e870b8a04fc3e6413b81f2000c741805313ea01c473e8183030a04ea0dcc25306a504fe1d3858d07923a341e78e93076a05745bc84010822236c09f81b113e616ac3e0837a827f13dc10b821105ea052c73e8513027e191405b8bcb031239ea095c36500063a0c0c78c31185e23c4211858d02563a3401783bd00be1b0c89e83e91d0a06dc5bc8a4708d6052c46141b78ad617142cb40fd812a063c74a84391d1e03f41da83bd037103f60db8e99012a063c74a80fd0d8610e4747918b00be03e401783cf037304ac746418f80063a0c0c5818d030239ec0c78e8a836f025404c80031d0610f40dd8e950316063409dc25b1d1503f689e8133012202640018e8301fa16341f481e903da3a140d38011027639ec1588e8b02fe063473f8e9512ae10e424e849f1d1e108c1e78e928277060c0c58e7d1d2a10e474783650b8a085c1ff82f50ed903f604886b1012a000c741813b1d1603f474a818b030239ec0c7ccb71cfd04ee0bf8189030a063473f8e7b12823a544ab8439093a1ff474740fd812a02640018e830a5210e474788f106ca1ff41e7825b030639f45238c7b0b623a140d680fc8257103c22940b39cfe17ec712405980b6018405483bd1d2242b4746403f82fa05ec73d85ed1cf9004e0bf8189030a39fc0c78e7a8007000c0c4817d1d1639fc0098e2517f204141608e89068a20bc09585b28027000c0be8e7f186230bc00980f9024e3a2416084a90c51004e009800302fa39fc052804f03163a540c18e7d03123a2c02d86c30d9645dc35886c1007e07cc40981a7035e3a147408ca90a5e1be4743843d086a08641338e990c363a4201fc00302fa39fc0c48e8b05823a241a2882e8027000c6188c2f005a00bc7408e8d035e07cc162810109b9000e73d813b1d32004c712800300a202cc02c4013974200fa001c13b1d3239ec712805100b202940018e93002627bc86186c923160f1474b413b8e92006c0328e25036e39fc09d843e836f389473d811100060c8c749413b835e3a0401681b71d0a01cc0dc8e7f02f605fc73e83131d160bdc126813b0f5a3a5c74883c3015210d4004413b9d0a3a0474382370436247202cce7f02fe3a2c0c08e9502f639f409d81f503e61d242c682ab1d3217b421e82550dde1ae434480a700b104ee73f817f1d1605ec73e81b9036e0cdc742409392a21ab44a740039c4a029408880031d321d240d78e81005a016c36180910126061409d8249928203ea001ce25022202940dd80b307820004001802d08563a04124824f01263a1c3578e848783044405980a50782016c00689848783014402780a501661c444fa8e7d04aa061474540139c4a3a4c07c849f1d2a004c74b4335830e1682009c18b031a060473d80131cfd0c8e71281af1d0200b41918e8b02fe06240c2818d1cfe39ec4a08e95014a127c02d913501f50c8e0db8e8503720c8c19a8e7f02f639f419bc3130c2d0cd619183351d2a3a5c0c580131cf50cd62a7883883ef03e47128e930bf639fc08a8e7b030605bc4b940f99d26256c094817d1cfd014674b80f91cfe05f473d895b022e014474440f9824e04a47448e9300a306ec07c8e8300a239ec16084af0c5106ee21e843708763a547488e8f079e25e207cc58f04a603e473d817d1cfe02941a983b5077a1bdc74640f984a6044473f817b030205fc73e8e951d1601c415881ed0e061c7c053869500b31c1c7434051822239fc0bf8e8b03023a5434681171d1203d44ad85e700a203e405480591d2217341e7898281f305fc745825503023a5421e817b1cfa01c419a86951d2e05fc745825503023a54346843d01f217fc3078613033309ac74340f9986230bc2c681f503ee211c0dd82ef09b102ce15581f3102606bc7428e8100e6093c059863117423892059c2ab03e6) (ReplayFast.packedGroup 6 0x253c09a90f50aa62eba0cdc4b921c213441f1886e832b0c7c18d83c7032a285c42888c6832b10dc0ca819b11890f1e1ef818f06360c7c18b90e1150612e41e386ad141a231c2198a34878f23141e38a0a886f1ab44254433945e11f4427442b8d5a2d52214c6ad13490fb6356889887d72394356890087c71a9426043df86362a3a1e8c3d10b0503c6010801d01e1040e08180ca82b704d438590db02b50f4642d81d30b110f361d1872a878f2854425847d14250e76169825194da43aa0c9ce0d03261e1a101c203119603540698a328407223441180d910a5063e128818f153101fe04f807e831f1a041ce831f06360c5c33f828d1506439c87082d309720f1c2dc874d0a5a0f34101818f05170a2c35086ad15890f361b78375159217aa1e3c28d0d02151456743c19e021d5c79c43af868e3dc2128c68107390936128824d1ffd0e762a18ce919450ca619482fa870318e431f86451185053e0a78516858b146c162412f8a4604ba122c245125907be01781ee8027094400940af886e02ba11bc635046d04ee2f1813a86f314841c041f1a28e07c21b8c02910e10d86271849686b7174c3b943538bba431a1a2c4710d3905e633a8178866f011c8774333808e0094074895503be0e142494323808a0d7c20c839c860f14341ff42db8b8a2df211bc6430c7608da16bc45b0c820c1c23d42cb8d760f1a15ac5dd12fd09ce16d832504e60ad2162c733095a2162159c0d90905056e06c815a8523283c3704267809227c2127c24f05963a8212fc0490922433c077425b9f6a3d240888e7484ab150c23588ce84a7046c32087e4845704741f140878c860a0413f838f184d014e2b2811b0bbe014c39c80430456021a116c3891181053e0a781870a210816102822d1315093e03b82cb1e7608847a8424b8f3e0eaa124c01b003e03aa116c627040a0dc44bd422585422552102c9750c4d07de218851d07fe10a20f7c3bb066645e4001416188720faa098c04f048a27d205fc0bf147104be54e89d1025e13945d686ad161d04be54e81ef091e148428d86810cfa12e424e854b02c22db45c28b7508c214ac441819503ee29bc14880f721aa04c409a812f0dc62ab451687a704ee02cc2ac8c990dba08b20fbcb75110606543408249145a034c0d28efe82c3058454c84e90a5905860fb81ef0a3612e40b08205044a018a097c0d305ae04bc3798a8884930ba48784225844a14ac4dc42378f3e0eba112c46111221e5c3ca86e30f4a43cc5ed8441032a1562102c4b9093a227425088a908c2224445e90f282c312740fb81ef091a146c33e8205114a1104564889d0942229c1b98160840b12e44dc8441032a26b41f2852b044a424a0fbca9d03de1234290851b0cfa12e45f08b8117922fcc27484e516ce22ac2a58bb30882065429584610ab21e9c37190f317de2b245f581a506e63f2a0f7c9150caa1484479851b120a0f94486848d097213a427288ef11fe1104230852b21260584354879706e6245c371890f189243cc48941eb8c9e15bc32f8646836f2de40db86de83cf152c0c685ce83cb17443fc804b0ee5078630190e8838f19ac48141bb8b0e1624321867f054d06e618d88d2824731ac25140d181a2228c44684bb112903fe36a80ff03723b6c0918e4c837304640878e3881a3034440f888681a3133c068419990f621f4267888082c30f941b088908227044c0b0418f81b204fe5368482827719b428e81398c9e1c02095c31d1009049e2eb820b0b15046e1fa8774822b0c64337864d0f5104362f184bc81ff043408d812d0b5103f60218b8281f7186c13440f9882a022c00e83f8811b105404640b5883225da059c2770fbd025e36f88f080eb00bc1dc80b480cf06a401684db038e1994365405983d600b42cf40538aca15c2028c5c5042d00fe09380fa80270ac40f3400f8b8200361ff83f90a3a144a002cbcb18f20c4a001c0a502520172000c0031c4a288c00040038002001474883c31d2d00060028e91007e000421a8e950006063c7124003800a3a4400084331d1e10d474a80031d260f4c4bc400380063a0c0028e91000210d474a818d1d16062c73d82b1030239fc0c3894108663a3c1b284371d3200fc2ab81150f8e1da437880590d16183c226840102ba2dec3008545076500060028e9100a239fc0008e25001a3a2c0c48185031a39ec4a08e950aa2003c0098e93093e03ec378868b0d1e1bd435184e0802700042e58e24801f04542e58e92801b0014748803f00260004712800d00a239fc0018e8300a60944159863d001e39ec0c58e950aa20d6c3078059034607dc1e984af00cd01661a38198801f000c7418053000a3a4401f800d04a2280c8c082b1001e07bc24e80110b4e10ac08a8e92801b0014748803f00063a0c03a8071012e3a3c73e8365030606140c38e7b1d163a54007849d093e0eac1e98e928003014473f80051d2200fc0018e8300b201c4000800d1cfa060c0c28e7b1d16044465887c680b3014473f80051d2200fc00980031d06063c3638e9504a21544745824923161b24366863d0d160782028c0051d2200fc00980031d0603fc0bd817f1c4a39f4745807104a21b1a01fc0a9015a02ca009c58d000a3a440018e83002638942fd8e7f00a20f341e98e971d1a3a4c2c785571d3200fc0028e9100063a0c02980590ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x3de2d986ad128e03dc4cf45cd89da172687082f08b6724fc07b89628b573bf4734810b1e6916a641786ad1071169e4b4883b1172254c38a89a680f301e44e044c98c121722216c4c91335040e2998025085a204408145a5874600940e983788af719242bd41038502040a2cdd1a71891121e299848684df08dc13785828b27160c2c2804b08590e560fa82af108d0e0e1c183950a65162e40685048b0f20340ea43738d5a24c216ec6ad12d90b3600082dd04423c2a165c2810599068655181a082b70dcc165815a8afb2e141bb8b98820711bc081457b8cd227e22b7ccc319410c660ef81b10e390a3e2ea85250cd60c643a3828e8987130c447428f87ea0a3a08dc023147501ee1fa812700f6190408d41238a3e048a2aec0210759040614081008ab319b43358b79031a002a029c66b00a5155e2778dbe88bb15942e9876f0b1505de22e85fc81c7148c07181768aa70ea4012455191a22a8c1d642cf83160b3a0a7caa3029d14fe38c8faa8a77215451e452f857e002a23ec31d0c86159c2b4847c848b19ac122452d924a1ab448f451b8c9e1d12202c405157d04061a0810105a105c628e81708a2f19a446145098d5a26d2114c229172d14161f18abe898f2e4c1bb8b728913131c24441ff83fe2fa2280c86b10be000227fcc0d181d135e26b8b36866b061419a40bf804a02fc05c84b688ef11dc77a8e6102163cb227ec2dd1e050c2e18581852189136e127810b13d90f061e084db1c8113ee7e383bd1cc907fe56381ff13f5048e091851289c3003428c42ad8cd60ab226ed18f1785130e35284c2852b0a544564097812e0572236c61d08b106e60dc81d10c8624421e0c3c1023a2112222c75908da0092221ceab1eb208747b1444188861104222898e888726d4221898889b71d5c72a44938c02124c36f44bf8a4210ba096c4f91735045e08b901302323d2208bc12d022e3d3224ec049073d1046208845284c310441fc405b84c2469402d40eb8042007407541a3814a068a1a9c08906a510fe18f843e81cb158c21240db81b6039221fc52509b9036e21f838501b5039624e80e5087e012c3e244978cd2125a245c0b307020a9a233c66905690cee2b188be800b0cec002420d8cde0832007c641001d0de61b687c880f70c5c03d41798ce605e21b6c56709b506862338378826319bc3d140e1814e04c2055c0ab0341003e1b6800e81b7036c070414f87f2053a1b1c64706c6122c37f449d863a14121c5c38b05b1119624e89ae869721741a5438d83160df60c485a085ab052c28b42a980621452152c465097e0b544d742a381ca0c7421f82a5071a0df42b740e1863a0a8c15480e10add11f623e82a6885709e421544dd8e822a62243c64b0b02121a26dc38313d513661cb80ea865f40cc197902889ab22cc4a7813512c913461c889ea879b17841e64487890e191a0d9c64303661612267d0d9072d12a625485f51711132e2a385a080f301e449c44c18d5a25aa25fc4cf132d11962cd82d5099e26621a5c34b176d053e232851b029e02ec28b44bd8d4a10da0f8c9231269005600a81f0897719dc312423d8ada165a0eec23903ba08f2254c4cb097e2222251c6410b2d1276356896888db11b427f4499817603aa0bac31f010a14940ba44978bb6300a249c8130b2d077602181dc800b09f40c58187000a0b42241c79909b912067528f3f043e3d4a0bbca0102ed11d60c2890688bf060c407442b84920a9a18ac277062a0cfc18685a087cb2b7c3568b5c860310ac56c421587ca0ddc22f90e10972314c3c287810d66438c10a8bd109f50abe00f847480a7192c029411b831a233a03dc20b1482049a029c5d3041a159403d811b00a5083618c8c008237046c1ca820d06021092122c2af0c8d01ee28e82ac806700cc10f81ab00f645ac37c423b8476091223ec0e10af9118623082a688f703940958645114111ce28d88d488c3191424c445b8bc225fa226c31f0471111e2f18240887f039418e88a10c8a0a9209cc5dd027110ee326839709160cda19ec341120d078619e81e0886f20fc49b41539f9a3e9c0a98f16828710dc0a18c93137d10de4e785a5130110ce32e842287370e7c1cd85df186910b65e78666884f3ce47ba83471ecd0ebe1d78f3086730ce417b8751229604f2212c66d0c8e048e23984710049034609180d08333048c0cc43df884a1f5a1e8c49101d90f1e1e588f0807f046401f438f814e305c3e8434b94e62f52194c03b12b90bee0008f0d043a3c42170c9250d4a24aa16eca0500010a565cc84d117cd09460c085a0833700ac052811d00b506564a3894b099e250a0c9c5e107a20e8c1c7418f8c86165a0afc42d18e2109a0adc59d0aba15ea03fc31f07c6066c03f890b07c6063c03f819b032a0c6c18b815b15860a540af80d31145057e5df81351c1a1cd439e916d0d6e0bec1a590f482b71ab40cd407f83361ab40c7831f062e066c0ca8219134a2a0c4a8807f11ea31bc40e82e104a2135414688ec80ff04d403f8777110e0b840c9407f826a127422f80d905ba056c38587350e7a438c8b686b70d7e140427e832902be120421c8407006a01fc29f879b0d9d066e0cd8966873b438425c839d21cd066e0cd818f12c9066e0cd83e312e1066e0cd8a8312c1066e0ca831f062e066c45980d921d61e043c490e30dae) (ReplayFast.packedGroup 6 0x19b485f41558a3a19b408f807b0bb604f40bc81d91552014c87f830716fa05360c6832082774574217411f823e014c08f813b023e14742ed866d027a0aa41f0818d1895052e40082f2827705341bc411f8a3a176c08f815f029619b409e803107e60c1c09d868300f6098c3f6811f02be19b40a5851d0bb604f401883f3060e04ec0c6891906d60c4c37e82830c8601ec03782630302062c17a841505d6161c019815502ca22bc7cc8fe51fba3f843168ebc82cb0e840b3832902c905567e08fb91e5e3ef475b82b10475052e08f851d029605540c6851482cf10dc0cb88e682c313044d8415f8296094a0aac14b11d20b5209dc67b0c724312091c2f30591047e28e85db023e0fd409d8122827b193c602413b8cda0c1428686830c9e00c2091c07b023e0fd428e85db07e6048c1b58211037a19b4186867b1495048e33684e1006218dc602411f8a3a01ec2ed811f041a19b4341830514aa1f6c23885db0756113c0af411f8a3a18dc16a407b80f60c5c2ed851d0cda1a0c18b8639061901ee03d851d0cda0c5c2ed87470a2101ee03d813b0061045e61383690765043e35689948047008c00e81de820b2b2461a804b0e9d03a61398743187902be0c1818b053d02ae20581f8814712f42d140a1851a141204ec18708c20092038c6910c190196257884280a3171410940338066439c202403d882a114a01dc35f11b22dea001c02f000500d651f8994806700ec73a803500663ed40be8116806b00cc7da81a5006a4044028845900a200cc7da8035202200ec73a8d59202e00f41de900d10860fbc25785250bb63d240858f0702d2124439f84f4807b054401a9011007a3b0401d8e75005202741f78401080e01f2028c035079e404201dc03520221ef401d91491e0d00ee80980331f6a043c01d403da24a39d40198fb502fa3d24085879d1e0d00d60198fb5034a00d40198fb502ce3c1c01e8e75021600ea01ed125006b00cc7da8d571ab200d4806803d1e9205fc0288e75022e042c783804909220d741e587d9093a0eb4253856303d60e5c1ac4051806a12c4806403d806605f47da403b82fa3d2201ac035076a0ee40368e74806b3b0401a80331f6a014420480a304c608643e186d90d16201c2244035806a39d48028ec106121024369876b0efa0cac05080af043208747ec90191ffe06c416d8211201e16c430f40359d82019401e803b1fb23c1c80b857900da102401a80710ec60f4c1bd8479202501c60198fb50da61a640ab817b1f35014621a8181202900ce0198e7500a23c1c08f85cb2025014601991491ce900ce0c88055023a04a412d8f07202602e4019865304f100ce02a81910252404c1569015023a3c1c12d80b9014a191432180711d8200a405582c304fa09fc13a900b06b2403405c8d571ab212bc0c18f9b02aa058480783650ffa0cdc2cb8fd900a200cc7ff40ab80aa06440949013023a3c1c12d80b904f101c602a81910252404c156811d1e0e096c05c80a5009e09e40c18f9b0312402c020901501720aac13e827f04ea14cc08280e902a2048c0558fff049a0bdc0388ab309f20d94807407185ee01c410382f700e204f419c86b50a7102ae805820f0432089c802834701562594295896288db163421fc3e30b59101e3698309a2ee0dc2156c18b04b50a3e23e83e084ab09542a184c882f30a3c03740d3916a24cc069883480cf3bbc77e8ef11c623c041e18066821b042c29d40158016005437d858b07cd02162f0864b010a04344fc863b02f2160a086c525063e192c1568309021a192c4fc836d0be10c26292831f0bc210fc4f487d502fe0db41ff800a821b0434184838908b10e4e207845086ab10d421c908482c30d542038161072601f2230c6410c86032a1acc49106b1113628e8ace8883177422644038cd20bbc0e742cd89b60b3427e4141828225121eec35b190d0d4e279877109dd01a600e866f0cd201a41ee434ba1ce1412196c36d075507360e981cd00490a56261829486430c8450d8312853f2d6c28940c78c8e42fc06387b28523100c3748355113509ee2ec829084f312bc08341db83b620e420586a90d5a21b20edc50521c2102c2e581db0636099418e81a5071a0f0413d847683b71414153864304f20e3487081db0b2e18142e585a904d6039c1e084770c0a09ee30c8251936a1ab44b742018d5614220edc9451199072e0258045218d04ae095834b176106ee03f846d048104be15790be82570d2c26e40e782fe0942071cbad0d422c12059c0b30cde19a41a18423001502ce1d880e70166158c09781ba8167039c05985cd01c60a64095804b0396076c0da829e82572284320812e81c70c74095847b157a09e41ae8025008a038a059c3b1016615b4097c299053d02ce03685cd0b92039c1d88489052e469c13d810704f21914059846118b22ad40978451034a1102097c4730c8a316421186430816124c100812f06a60d0c0d281f312e6157c19684fb07810d4e63383528913193c12540f78b5214b407b824e86cf169c4cb41bba34e06ea14fc64f0c8e0d9c1d540e7853e0a8414d83b10b9213b455e80e7091114de4b0896912be25b410a896487bb0d0c00583dd0a6d174e30d88cc8abf209c416882b106620dc53c883c8907157c55541cb8532193c0e589f90905054e1ba8152888325cc2208c091cd1)) (q (ReplayFast.packedGroup 6 0x3aac2068322818f32e410c82db018e110c46f87931299075e0f483e903523d6416d8f4283931f441de86cb07ca19c40d041bb9f1232e47b1800704320f1c47887fd1ef20ed425387d10d960f8c33885af0aee15e47a182db0e8a010c22141a5895e1ff41d98df500421e8413c41a18c1e11b20cfc05f0ae600bc7f8418f8306001c21a80950a520d5470590231ff6108c3fe800f076a163404782ab00b105ce1e784af08460eac8218d9f00421eda0b2c36502bf0f3c3084159895e108a04fc09f02b2067c0cd414f9ec63d841e78097812e114209ccf6106ca1e0a090c2c11289043e1ee8b7c800b0bf40f08004808b043c57a401f803e3e2c0228f7d076e3e4a022c01f1f160ed48818e5707863e4a00fc3b500da395c09c8f7d234e3e4c1e28f8f19a2129c7c8801f0b163dbc17883e307de0cf420d840f136e27442888506803f469c25390ad1992332c27280451e9e1534090804b003e1bf2090d1a7094e42b46648ccb06ba13940228f4f0a9a01b472b839b009216a4773812107de3dbc20d841d0e7e0ae414b82ea808b332466581e30b2e063c2b189c30eca0e6402284590836107431081bb04c504e61da806d1cae0ef47c94103829e03b2075c0eb0fe103de82d8fc3068e410a075c6ad0fe5022e20a808a81d3427402640df8c9a13d41728dbe817f13fc2d5406b9506141200fc27f0502154a00cc06b0042006400f864b0b02040a035c0a1004202fc24e879904ce037c32685210aa2006403580e915060bca074c46f0502162c16583e70a9902fe00c806b08de0a042c5864b017e0b2c1f38b95108d02fe32580190502008400f80e901da0f441c880bf067615641b140e9803211bc1408021003e03a405f855d0ab22e52074c2e913b9036e20580a12156033e1d68567184d02ce0d083fe815732046418682811f2d6c061864680e719a40e7406f8d522692034c399073e0114223406780d2197a01bc03703ae259c100803788160d2c01b82970c9e19a42828067051a073a033c34b006e0a5c0f5403780e6019c282803700de0a34067808f003a0eca033c0b30a0a43841a5838d224a019c01b80db00de193c33480ab0d0603a421085ba81d3449407440ab8a0a43841a5838d00ce036c03785db01d101ce282834b21c2019c03780db0cd201cc18180ab071a02cc2e580e9873206942d48973040902ce1a5829b03d502ae33485050c9e0a34055803704c614144d5803704260d2c174838d03f203da039c06f03f214141a590e100ce10ac01b89ab042201cc0598527019f098c39040b3806e14144d5806f03f20d2c87080670856084403980b305d20a3425c80db0a3a033c153826d0499033e28289ab006e0844039834b051a193c334829b039d02ce282828d0c9e19a4055c277039d01ce039827703d501ce28290e106960ba41c680db156a02cc33e806700de069401b84b903f2098c2a4806d06621894226841b06ce16a44b983ad01d605941ba820c80cf0ba487b84e5016500de28289ab21c201bc0fc864f0cd20c6c2ee8139062a00dc11f90c70a2e121421540378a0a0c6c0fc840b0cd204e44d590e101b601bc3278037091e010421580eb0aea136201bc06f0a0a19a409c81f913560d2c18d82e901b6102c07483df044e449418a838d01ce174c12b80ab04320b4c153826d0b520f044b9820d02be00dc7778e5b02163c9a01bc073051200dc2bc81ab039222e44dd8949137a1fd44b4806712a61c3c06785610cb60c942fc835106ae1b9c3ae415f9de63cac0858e5e81d3177418d8625048208e43aa848a81b7036c18d81f90bb219a409c83e10ad216243fc806f07be0c5486340db84c607e42ec85890c4a1034856406f83f20a3c10382150a0a0d2c17486690ba2438406d806f01d1036e0af80da81d314140b980e9051a07aa074c31d03f20a9c06684970cd2141487084b90ba208541a582e90c9e03a42948b57039d03a62d4852d01d225a42d9895f12c624fc4b0837708fd05ce282834b05d207e414d81db04da438425c85d10cfa085418e849702e611d4126c5a90a5a03a44b4896d12be258c4b5896106ee120a074c6ad133e25444a380e9136505ce0738172840f0c7428287d5135619a424b864f0d06148c10342158a0a07e418e85dd051e19a43ea849712fe26ac103c537040e1ab42828995134a26bc10a89b2840b0814106423b8cd208ea0fcc34b05321414327866903f20a3411dc40b039d08367988e6702163be2103c6ad131107e61a5829903d714141a582e90166193c334879f075a43842558b5683bf23ac36540d586da046a069c0d301aa035c45841d78d5209420adcc490796166a0aac59d02b5030e061815480070eec00141bd8d020c32072c64b01c9065e2b1864b0bc20e8c0a683a90261036e2f482b50166036a0c8c223069905e608b819300320e8c87086490ff215941ad842507aa117411188e2822f0a3408b41018202064a0b4ca8712360be20b3c36d0b49045e1c488db022d059649082cd1069057e27482f10545055615d8106829b19842c2413d823e04ee87f83ac823f0eb4856805280f719bc09e40538ace15c2018c07b0bb61474336813d023e05e40ec8aa900a6222c0a680310a2204ec23591a6829b047c03d866d0a3a176c09e817903b22aa40aa813b0096075c8d481d90c96057c285814c82bf) (ReplayFast.packedGroup 6 0x3e2c21c8f7f00aa026410c8529001a05ec79a80bf0117022c3fe88f109ce1012045c58d0b2a3d2c0cd913303ad003632283651e4a00342e28f590e323cd404587fd0b8a3d641b288f108d2139c17882ab056e09d41f18f730406054417f408b8b6216342ca8f4b035a0fa438b913b04120bdc4fe4059800e10e421a843d043214a4045906d211a420c1b280590966023c78e817d030614fc7e9408f9c0e086405c83371ff2023c323829b030631ec81d821f1d9e444457780b5178d023e10c85c3001e40ec10f8ecf02c6444202cc4350872420c1b2843d211a41b404a84230ffa062431583b50b1a164483d90211c0e001c0c1808f1f560aac01c805920760b6c7fc408b800e10e421a8219011612bc0ac83b107561ec48328df50b221e8404740af8b8a24ea045c08b076a10e421a8095013212bc1e580af20ca418c1b287fd005e18ac2c6803300be1b0c89e81e907d206a481582db1fd102be1e584af076a001c21c8435012a02640d2858d0b2216540578df520fe407c047802f0556137c02f40af886a10e400381a5074a16542c684af030606241e583b5012a026429480c316f2057400684f70a3a1e4c05780c502fa04840878fd5031e089478f822b1f59043e155858d03da1c7c89e86930d8606840cf82db021d0486811901d1f6e3e741f1822b1e1208947ed857903be067a061c4350872001c0d285950b1a12bc0c18189012a171430080c316b60aac087901d2036400c7ce802f22f61c943a9410f8556043c7d28f9f005e167c5bb410f855609a40879027206240f41739034821f2ddc38d913d237e1b0c8bd904920fa1f4483a40c3895e030c21a8439034a1ebc326864909dd022e0038439086a10f42948e0f021e41c201dc007087210d421e85290076022c7078f8b20e24234087c7b1034a12bc1b281830186043c006854d0f75043e3208b5b0582165a045c03b000e10e421e80990432022c087908b20e60d940908423096605cc790814f000e0d944788423096605cc7908ffd034e0864820821f1da603e436f8454834f12cc70c80071496069c16081f2834f3ff42c69025035207a489e86c3033604e20b9ce19043202e445d8337034e3b4a090c43d021e41cc21c908b04320f2409080b911763b4c0b981a79ffa0884131905882e70d94150895506661ccc0d881b50a822de2090c10f087a10e484582191e4204840a7c07d1da6027c09cc17d1fad048621e810f012a0ed41e49081005e017c3658671211e08647fe857904c6416412c86a70b5d043e1e78007087210f40ac906b1c06031e25788630f6d022e01d843d1f1e007e1e7801f156900ee21c8435043214a48e480c70076022c7b28f8104b200c47ad80f7843a086c756807d1e89022e04a821901163d841e788f10b1a16547b38f4701ee0b6c7a883e9227a1b0c0878f5f005e1f3a087cf61081e053a07bcf671ec2086455a83bd1ebe14d42078139049d022e10c82590116012e0258ea90a6a3ddc1e78f8300af0ef455a404b879e32d410c8221043a3d047ab81b10b86083c02b804b01ed015e7c18f77021e072402b40f786ba04c4421408b84b20f3c1b283ad0b2a022c2e28a1f08aa04840e4839301ed022e1b283ad07560964256808b148d04867ae821d1d5d03de753821d1ea9022e0bd8185084e07241d7403b818e472421c803b011605940be818901ed022e10c904720ce096401886d10b6a01f6021808a8077031c8e4843902e600ec829818920f20d1c03bc17d1fa100ee04a8099043200ec82b80770a6a022c07c841511920624827801b0b6217147f185b7077a40a42b981ab0d8607ac090900880ef00ec10c85291d8a00a40dd80770b8a40a435e81e102a2076c04a8099017206241508333044a412c0d381af201207ac367807d08022dec0c1879283d71ac489e8209064a17ca0f0c70d03b73c440be8fbf013f047404f407780ee415a0ddd0570b6201de256904f077a0dc436586710d560f8c0ae81bb16f100ee12c803b00ee10540f040778432096401880770436076c0f0c1e11d920d1c0f1c17d1d75078615f85c883b7086446481890b6e05f442b4077831205f4197403b84320d940188007012a01dc10e86bd207e076c2e085bd02ae2dec09983c90096281c21d803a826701dc35e821d206e1ccc3e886c30266078417d80b90449078627b872903063e820abc0770d7a08740148401081e40dc3e886c522be01f40a881830e1a3e840ab82fa83b740fc2568b7902ba0f8c81b83bd0fa21b2c33881bb8b5a16343fe88f1089e0954303403186ca17143c1805116f200c41284173818e47240b983cf0b2212bc11b417382fa001c21c8173079e12bc21180c31a22092a0b9c007087206241e78173095e0eac1a381e1084637343d040c7a39210e421a80990a52031c0dd800703c61ff425781da83c741940d290828377025404c81bb20a2062483b817d068e3f3a0ddc1bb03b741540be8fd3068e062483d41bb8b1a001c25785950b221f6421183b5037600bc02f86c30d9644f433881db03c24114837825908d9076e15581db03da096480341e18e46023a0edc2ab03da10fc81141bba09a062483a817d068e3f22063c2191ec63e147bf82591f1206ec2c685951e96075c89e86c3018e1f443ec8f78818f16447c48f63000e129c1d381c91ef2031c7a1822104a2))) (q (q (ReplayFast.packedGroup 6 0x2b4a01dc3e312b100e607580e0801303ac004402b81d617da014c1d10b11009e08984048037018c34f819c800f15dc3428037000e00841da801b03b200a40f88026805300dc2e790e700520af45a74029a1c22d5c2558028804f1a140038027076a0ec48558a8300823fca00dc0211356006c2bd83eb003600e4010857b0bba19a4324802b134208cc312402b8d0a001c1da8021081600ac01c8021003615ec20580370cd215dc324803b099e0c4201dc68500420cd4073840b000e0114013868502a6001a01cc6850042006c2bd833501ce177400380370aee00e401d83eb007a1404020c375008900f601b85dd0af600ec0788b2503ee1a042e9856f048100ee05984be80731a14010840b000e0ed485540278b3a009a014c6050479006e01486850042001c00d899d134a261c0aa89a880531a1419e80288063230c1578216805701ac1d84029804a018a013cbb90d5a2c52012c037169d00860378020800f01bc0038021977a1ab458c401b83ce2d5a003c063028a0c045588037000e202c50a4007800e0fb44324007a1ee011487382d3051a006c3568007173625440a3800514e9006e581814717fa296c0028a90801f1764470400d874607d408040078d5a2ff45cd4001843200ec0068001001e03ec21c801b02ca001c03283cf20c2015c8344007800e007e1e784af02be00844f187b6803710e400d9053003e009478d807708721c640c18fa8804b08640128ecd1bf2001c020834e804b0864110821d1fea2df481c401f8872006c82980070432007c0128ecd04423fd40d8817d1fa2009c04f8f1b01720cca013d0670542027c78d40258b7e37e4003817d03063f447d487191e361d540b59110803f08643b09039043a086c7668ff5008623242ea87750632190428d401b812a086400d8da5003e16c42e28d89069208746a0807d18b9007e70b8da51b7e08645bc80f9095a3174110813305b6350200dc5290036007c0ae88f1089e0df4303401f82ba104c10c80f9000e009432280af003d0096256815d0b2227ac5bc82c5043203e400386470a1e0d142278189004a16843d5402584321b4435e805505f605f430583e302de00dc8708202803f1b4435e82991435006e2de85c10b8a14a400f817d06ca006c8148ec50d7a1b447df809f05f602e40c48047209600940d7900903063e8c01c82ab0b91007e2e28219011a10545bd81830a3e03cc3fe86df08ad006e2d885290da2007c768801b081e3b2c3e886c302fa3aec01381831d69009e76186bd0e320bec0c4870d1d9205443b3401b8d7a08645bd81831d6a1e4c00d835b00aa0bec38c81e2803f0254294821d207e055c5bd818302661e4c00dc3c9140d003e000800d0076001c21c843d012a14a400f801b001e47240b2905920e604e401380c101723ebc38c8f20804f00a415582c10576409401386410b2e27fa013c0070c8e09142b585c7004e23c482083b50e4d00a61b280070432060c0838faf09661c6479088bb066e04da007c43d001a00042948439000e007c10c80f9095a003c1b2816521024104769821d20b2099401483bd211d00a61fc844f1569003e294843d0872001c00f800f06ca2de44ff82610306144a00fc75b20d6380c1e780c6801f003c00dc1651c31003e10c8c790946001c52582190421000621e80011f1e007c0064001801a10e40008f81043210e407d8f61038a183c0254001801a086400088f1079e03ec7b2800f1eb632943078030801f086407b4001801a001c04a8099043214a42c68595000200ac0078f8d1e9a006c01e805f0d8644f4014403d876a0ef4219840f1ef500a61f481e910f23d6a00dccbd000e12dc21183b500be1b0c89e83e9015e3d6a007c595001a14a41e78423094e003c22c8411016206da007c219007600342948007000216542c6800f00363ce2007c02b001a00ec00382190036326c794800f015e3caa007c09504320fa489e86c300be0ef479885351d36003c10e8f2c8037047401580070336027c19386c302a244f40468c331d3e0fa40578ea0800316441b2821900023db46558edb079e0e5c45d8423094e0cdc0578480800308640008ee311763ab40078f65043a08847ad82db1e89003e10c80fa80030f3c00787b51db2006c01e80008037086410e82211dae0b6c76a400f879e108c253859106ca086445d800f0c9a0e5c19b87b5015e093a007c21911760f3c2118365001e006c4f58055005217140288c7b16f2022c1084055844a0a843964029843203ec127401b879e0d943c18096801f103c37f400d8076001c21c8435087a025404c82190a5201647b58f851efe3e2c1b2800d1dc2003c02a8029005e3aac7bc84190796124437f400f86ca32e410c87fd11e20f1c25384e309ce003c1cb82ef066e0a6c7a18aef01de3aac00d821f10ee3d62007cf791f1232e42e18a310b82003c50e8f5907c602ec19b8f43118215e43f481ff0117052412440559f1232e4003858d0b2216541cb8f4b03ae44f4361805f076a0ef42118f7905de0a6c1ac400d886a10f47c584391efe3e2465c8007012a026410c85290056003402a8f35011616342c8859505de3d2c21181d7076a167a045c3650ffa23c41e382ef09ce28c42e0800f143a1474045822d0afe03f40fb408b8fd2166400d8b8303f901567bf811d011500360668435087a) (ReplayFast.packedGroup 6 0x16632480de80a702040294057814e016a029c63700a612dc02483cf156a014402b83bd1b89015e31b8053096e01241e78051002e19e4325867b0c9a19dc0408cab1b2636d4510835d073218bc626849d080234cc055805584420432029c04b0c921934040855680a318dc0288053184a12dc02540538a7a0122028c6490c9a014461284af09dd014600b8c110cf6192432686770c9e04945fd80b915de25545fb8241180e0884163404b8c92193406840499326005c25d4015956a193400a84cc807b192c324864d0c9e01e42168377052500ce1e283bb1bdd00a66f483bd1c2d00762548228802f0f8c324864b0c9e007400b85a2803b007400bc01704d50076324864f003a192c32681d901a213bc6a040278c92264200ec01d0b16009c32586490c9e0e9c0a189de804f020400e864b0c92193c2cc89de8047168c639401d8c92005c325864f03b2028c041401985ba26ca00ac4d303f5003e01183b2801b18bc034400b801a002c131400da1c2002c02285d90c4a188400683d518920072006c5d90016003c31287bd0032003409e800b0bb206cc325832d159210342b18535081e0054177400d80161764006859b15921034272869a801b1764005800d03660114310864b0c1a43ec65d835b03ca00cc3c74019969e003e2ec8625001e006401383d509da0e4422940278bb216242c1863b15520a7487340198bb2003c03d89e50c4a002c02284e721ce0d0c0338aa9053a103408f400f8bb2189400784e709ca0064082841b159100662ec80cf08360cc2007c00b008a1764310800f0c4a00641ea801d86b6183200cc3b1001f056c870400d803a43fc328836d0935002e00585630ace012c1d9400b801a17842c2800b102a01fc33a81d1001e2d3c0a6864b1002191c3288532801f2ccc400400d8bc21614005822f0c4a125440a400b8bc205341d1864b001a002c33681710032438400784ed0c96021c21240198bc216140e88b4e801717842c281d1169e003400585e1029a20542c291310032200408b80590e7e1dbc04480148033002c00685e10b0a205400c8167001d003600585e10b0a074440a864b0ca2134459988f7001a1cfc0e390e121ce18fc40883fd09220bac0e6852f0195003640a848d21c1002e2f0800b022a009a005c5e10faa02142c281d1029a20541d19131001a194454190f7007a037422d852304be152c33583f1070e117c1fe84a1077e002c084817f07ad00362f0858503a21f545a78085001e17842c28815226207442c381c1001a192c40090e106fe064c04383d5097205e447183fd046200543238397019205bc073828b00520b5c2dc40298f121b6c3f789d8801f178440a814d051a1d3a006c5e100a226540138951001a161440a81c103a20dbc49b85870fde1cf487086bf097243441598c1f18a6224c40e889900fe1f52006c051004e17842b2800f0092003418d81d1051e00a43eb8ab8801b439c0288027169e24dc16990e10972158c2ad8951132a012c276816100a60dbc16c81c10fde1cd402a800d01c5015632c817680a7254449b8271132a010c55588928097158c2b380568093158c2b381170759009e2f0864b1082014c32086430aca158c02a803703a20a3c0dc8029037a012424c80270096106c37040538bc2161440a81d100aa014c20b812680a343dc541859b150643dc03140338cd6121a013c4e111fa1462012c05507461784325802500d6062c0c680270a8a2424005805103aa01941f182df05da07cc019905d00e2158c0a6844480e3183426b858f20bd019632585930246158c0fa4051a1c2439c25282eb172a2862013c0550746062c0c3806b004e00942f0864b0a9619b40388b350faa05c4281806503a6039402881930206032a038ca9900d7036c035406f85d60d2a035c40b004a192c039406583160e8c2f089110b12431c2b381cb07be05b404e4027804e244403f840d0ace0eca013c5e1045e188403285630c1a178401385471211009e2f0822f0c4a01942b180270b0208d434087cb08a5019640a85e1045e189403f8842804f0e8c0324025804e1524013840b0bc2233403883a30c8607d402a814d0b0a062c898806b004a14cc16786510295009632183e305d60a1c012844b017a0d4c07f406b8746102c032c1f50202011a013c5e10c86053440a8065030212c40c5802705d60bcc04385330ca22002013c64321ce0d4c013406595321784321814d102a0a3487382eb0a660e0c1d4845304f5015e14683ac80ab015c02a840d014222fc488405580ae015403581970bc2064402b81d3062e0e8c2f0864b0616019414280d503260cc2035c1d3062e0e8c32582230616190c40a835d00cb0c2c321813080c71784137405780ae205403187d921c1018e02a8a9880b343dc08b852680af190c2b1866f0c96073a02ac0550c86188c18b830c80ab0cfc2d083170bc2053440a8585030e21d418780d506fe088c198403d88ce00f2029c5e10aca279c1058761079a2372028c4530dc1012e18b866f0a4e27a2023c3e3006e0bac8738abe808b036c01b85d90366192c11d4043932a24dc4a880d7027d01061a084c50b4100f601e85d90082010c1c280528087102c01e83ac8083102c01b813a807b0104231864b06c200f41c540418bb21944020874b076501062ec8651075500f602380370cd2)) (q (ReplayFast.packedGroup 6 0x3466190bd12e616a40018e591dd2042c00f8f228007000c26a86ad12a204d445b400d800e1774312800d0a0a4384205823900fe1e32006c0050a0a43844d5840b0702085c0df800c8013011c28280070bba002c00880370cd20c7c233833d088200240ee40079356011c01b8007008a00941a085a0800f26ac0088003000a162c0108007001e005400b80350b52035c00d839d12a1006e53b86ad04e22a5200bc0190b52024c1388013124229dc4924015806e2082007c00707ee00144d587eb006e162c00e4007808e0cf4282804721c2102c1a085a100360014023834100220084334840b000e01041368335071a174c87084ed076a26ac00080e70b160aac01b86850c1e0054011800f02ea0fec87084ed076a12e400180370d0a16a400b836f00861ab41b98a7712c1005e2d480bf0782005c05680270052044476a8edf1dba15e40168290805338cc71a8e3b013638ba013c11d021239247238e430136393a00bc017041a01d477d810b1e65008e205803702360eca007c2ab12e616a400780171de63bc405f8eef015200b439340218a0a102c87090f709ca0ec200ec03b05c2004c54740118022011a00dc3d3124d001601b800500dd005e72e8e451cbe39642f28e64802b0a342058037151a0eca009c1c30fde1cec39a86b322da09c40b440118682132a007c0d309e100060008030801b00042014009800204ba003c0010729000e21480210aaa002c589800700350006000913100120f8c00080170cf2192c33d86490cee193c00183db07b2449412084310b460b8c0134003800604941f18001002e192c33d86490cee193c6a085a3224a0902001c001229219dc00b867b000609041f1864b0c92193c011400980da0002001d1250003005c00680010006264c31c86490c9a19dc31283cf001206346128bff1832003c60582d105620652007c993002e19dc3108595149e0132006c00100060ed44c9860f002e002402483cf079200340c6800f1b92366c65980a70232462c36586c103021bb4686400f8012012400183cf0792003400b800f194e0464000818d1b2e00bc1da80610d86024489e80151aa61f1c0088012802b005c0048ca7132619dc31080010302061c0268d0119ae42541558708801f00bc0008003031a0ed4053805f0d961b043618091014e00240248003079e0f24006800f002a091c00e8119195d00564c9860f002a097200ec993002e19dc31080090002091c1218caf1af642540c382ab0bda337a00ac993002e19dc31082190002264c31c867b061a03a2007c6c113260004307800f1ab61bb40c08cf8801f18e416880031326113c01e800f02321c8c655400f8d82264c30780a70c720b44000800f0dda30b40c08c9a801f192432782ed1b6100364c980170002183c6f48da51c2e1f44365818d0d82375437681811a3100260c580008007003c0018c611849000e00080170c96193400480031b4a37a41cc8a2106ba12d42008c5d093a18bc65e8c8f00aa3502001c0030001002655a83bd0002385c001c6490c9a12ac27540018012000455a805100060032007c6490c9a0b92006c0330051000e00480030002014402480170c9619ec3268399083e0d74421849d0c5e0034007801518ba323c04f88fb1a31003e6a0812518e500260008c6080070004324864d000613d4709400380022ad402883c51c35000602483cf076a01440248993002e0f240008003001232cc6f58d9b1bd2127c053803f030a02dc67140098c6e12dc227864b0c9219340048e171c36003c6624009802e18dc25b844f0cf205fc0c2851316f600246d48ca71b4a340466b8d9f093e153c0964009889e19e431b851316f600bc25b80170cee18843e886c30122012c65e8e131a3237e4675811108721c2401c82ab028235a2001c637000212dc324864d000603446ea40038c6e000425b804907921924326800301a237a2001c993009201441e480010006168431b84b7089e0ed402780170c961924326802f0012385c6628dad093e046400e8199014e091c1bb805d171a26543618531005500264c9804900a20f2400080030c6e12dc22780170c9619243268009194e3694007c49f003a06641bb83e317150026028802f132601241e480010006168431b84b7076a183c33c864b0c9e029c12387d1071e00243658219087219c40d0800f0ffa34ec28885790255000e2d08637096e1934227860f002e192c3248da91982384c6f58dd9048e046400e802f00ae0f8c350857c8003264c00b8049079201443078189000236a46f58e1b1bb21f4436586c10dda05f468e40019326183c024805100061684000817d1a1100064c9860f009201440298017000603d41da82d300b200bc02d8da5014e091c3f180010011016e02d817d1a41016e0288993002e012422783b500b605f4680405b805e183c05382470fa2002436586710342192c324864d052a0a9429884c70b5d01661e4817d1a19000e1e483b5002e02940018d9b1bd204a40c4918b1b9220943654003802e000c6d28e170fa2062436588251ba9000e00b864d0c9e153c094800303de265449b86c902a2036431e81a300b231f41a3818919090166326864f01d9014e02880491326183c00b80530102364c02d8d0500b20f3c6df83c91b6a000c36581890d821bb46d840598102016202dc17d00a5) (ReplayFast.packedGroup 2 0x185400082510d521aac4b3400193560064000850500161192000c0050b16000401b80030d5a247c4988013129d000e01b893712a2004c4924001800a011c4d580110cd2000c233833d00020022001c0050a0a439c87080070bba189407387bd0016004401b8669066a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29936 : (runProg 6 (evenMask 217) (s29936,get4 s29936 0) p29936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h79 h84 h87 h96 h99 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s29936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4291,Z7572,(R u1 Z4 1)⟩,⟨Z1038,Z5309,Z1038,Z1038⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨Z2852,(R Z6668 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z272,(R Z4857 u76 76),Z7814,Z272⟩,⟨(R u121 Z1277 121),(R Z5493 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6130,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6887,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5029 u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1478,(R Z5616 u96 96),Z1478,Z1478⟩,⟨(R (R Z2320 u46 46) u61 61),Z6306,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,(R Z7080 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5136 u20 20) u84 84),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1743,Z5749,Z1743,Z1743⟩,⟨Z2596,Z6464,Z2596,Z2596⟩,⟨Z3707,Z7279,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4747 u76 76),Z7623,(R u65 Z32 65)⟩,⟨Z1088,(R Z5351 u96 96),Z1088,Z1088⟩,⟨Z1965,Z6010,Z1965,Z1965⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6710 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4886 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,(R Z5525 u112 112),Z1328,Z1328⟩,⟨(R Z2210 u35 35),Z6180,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6905,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z560,(R (R Z5063 u20 20) u84 84),Z560,Z560⟩,⟨(R Z1547 u96 96),(R (R Z5633 u96 96) u112 112),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2391 126),(R Z6342 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7169,Z3517,Z3517⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z5163 u20 20) u84 84),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1763,Z5795,Z1763,Z1763⟩,⟨Z2672,Z6512,Z2672,Z2672⟩,⟨Z3756,Z7339,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4767 u20 20) u76 76) u84 84),Z7684,(R u65 Z66 65)⟩,⟨Z1128,Z5414,Z1128,Z1128⟩,⟨Z2041,Z6048,Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z6746 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5569 u112 112),Z1375,Z1375⟩,⟨Z2246,Z6222,Z2246,Z2246⟩,⟨Z3326,Z6961,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5091 u20 20) u84 84),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u79 Z1598 79),(R Z5650 u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2427 u15 15),Z6386,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3572,Z7209,Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R Z5181 u20 20) u84 84),Z864,Z864⟩,⟨Z1836,(R Z5822 u112 112),Z1836,Z1836⟩,⟨Z2757,Z6558,Z2757,Z2757⟩,⟨Z3809,Z7444,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4827 u76 76) u96 96),Z7742,(R Z165 u20 20)⟩,⟨(R Z1207 u20 20),(R Z5439 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),Z6092,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3090 64),Z6782,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z483,(R Z4972 u112 112),Z483,Z483⟩,⟨Z1406,(R Z5596 u96 96),Z1406,Z1406⟩,⟨Z2267,Z6260,Z2267,Z2267⟩,⟨Z3386,Z7048,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R (R Z5117 u20 20) u84 84) u96 96),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5692 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6426,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩,⟨⟨(R Z916 u84 84),(R Z5239 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1874,(R Z5849 u112 112),Z1874,Z1874⟩,⟨(R u126 Z2816 126),Z6600,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,Z7512,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4383,Z7584,(R u1 Z10 1)⟩,⟨Z1049,(R Z5320 u112 112),Z1049,Z1049⟩,⟨Z1937,Z5976,Z1937,Z1937⟩,⟨(R (R Z2874 u87 87) u103 103),Z6680,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4862 u76 76),Z7837,(R (R Z295 u69 69) u72 72)⟩,⟨Z1288,Z5507,Z1288,Z1288⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨(R u64 Z3220 64),Z6891,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z547,(R Z5039 u112 112),Z547,Z547⟩,⟨Z1485,(R Z5621 u96 96),Z1485,Z1485⟩,⟨Z2332,Z6314,Z2332,Z2332⟩,⟨Z3470,Z7102,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1750,Z5755,Z1750,Z1750⟩,⟨Z2611,Z6478,Z2611,Z2611⟩,⟨Z3715,(R Z7285 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4752 u20 20) u76 76) u84 84),Z7639,(R u1 Z36 1)⟩,⟨Z1107,Z5367,Z1107,Z1107⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4897 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,Z5537,Z1340,Z1340⟩,⟨Z2219,Z6192,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6911,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z564,(R (R Z5069 u20 20) u84 84),Z564,Z564⟩,⟨Z1557,(R (R Z5637 u96 96) u112 112),Z1557,Z1557⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3524,Z7189,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5167 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1805 99),(R Z5799 u112 112),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2683,Z6522,Z2683,Z2683⟩,⟨Z3763,Z7384,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4784 u76 76),Z7700,(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5423,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6056,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6752,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4946,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u123 123),Z5577,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2250,Z6230,Z2250,Z2250⟩,⟨Z3355,Z7005,Z3355,Z3355⟩⟩,⟨⟨Z635,(R (R Z5096 u20 20) u84 84),Z635,Z635⟩,⟨(R u64 Z1615 64),Z5662,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u79 Z2446 79),(R Z6394 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5187 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1845 99),Z5834,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2766,Z6570,Z2766,Z2766⟩,⟨Z3825,Z7463,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4832 u76 76) u96 96),(R Z7757 u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5447 u112 112),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6788,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4989 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1424,(R (R Z5601 u96 96) u112 112),Z1424,Z1424⟩,⟨Z2282,Z6276,Z2282,Z2282⟩,⟨Z3424,Z7053,Z3424,Z3424⟩⟩,⟨⟨Z690,(R (R (R Z5121 u20 20) u84 84) u96 96),Z690,Z690⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5711,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2542 121),Z6434,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7251,Z3663,Z3663⟩⟩,⟨⟨(R Z940 u20 20),(R Z5246 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,Z5858,Z1888,Z1888⟩,⟨Z2826,Z6614,Z2826,Z2826⟩,⟨Z4059,Z7526,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,Z7592,(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5341 u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1952,Z5986,Z1952,Z1952⟩,⟨Z2884,Z6688,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z303 7),(R Z4868 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5513 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,Z6158,Z2177,Z2177⟩,⟨Z3257,Z6896,Z3257,Z3257⟩⟩,⟨⟨Z551,Z5048,Z551,Z551⟩,⟨Z1498,(R (R Z5625 u96 96) u112 112),Z1498,Z1498⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨Z3489,Z7124,Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R Z5146 u20 20) u84 84),Z758,Z758⟩,⟨Z1755,(R Z5771 u112 112),Z1755,Z1755⟩,⟨(R u99 Z2651 99),Z6492,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3732,Z7291,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4756 u20 20) u76 76) u84 84),Z7655,(R u1 Z40 1)⟩,⟨Z1114,Z5376,Z1114,Z1114⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6733,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R (R Z4905 u20 20) u84 84),Z387,Z387⟩,⟨Z1358,(R Z5544 u112 112),Z1358,Z1358⟩,⟨(R u99 Z2226 99),Z6200,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3318,Z6922,Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R (R Z5075 u20 20) u84 84) u96 96),Z599,Z599⟩,⟨Z1566,(R Z5642 u96 96),Z1566,Z1566⟩,⟨Z2409,Z6360,Z2409,Z2409⟩,⟨Z3548,Z7194,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5806,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2719,Z6534,Z2719,Z2719⟩,⟨Z3782,Z7401,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4793 u76 76),Z7718,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5428,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6066,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3021 57),Z6759,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4953 u96 96),Z450,Z450⟩,⟨(R Z1393 u123 123),Z5583,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2255,Z6240,Z2255,Z2255⟩,⟨Z3373,(R Z7032 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z652,(R (R (R Z5108 u20 20) u84 84) u112 112),Z652,Z652⟩,⟨(R Z1627 u30 30),(R Z5673 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2463,Z6404,Z2463,Z2463⟩,⟨Z3608,Z7227,Z3608,Z3608⟩⟩,⟨⟨Z908,(R (R Z5192 u20 20) u84 84),Z908,Z908⟩,⟨(R u99 Z1851 99),(R Z5840 u112 112),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u126 Z2800 126),Z6582,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3837,Z7475,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4837 u76 76) u96 96),Z7762,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5474 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6112,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z6795,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z491,Z5008,Z491,Z491⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5606 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2292 u76 76),(R Z6288 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3430,Z7069,Z3430,Z3430⟩⟩,⟨⟨Z700,(R (R (R Z5125 u20 20) u84 84) u96 96),Z700,Z700⟩,⟨Z1723,(R Z5735 u112 112),Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R Z6444 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7257,Z3674,Z3674⟩⟩,⟨⟨Z958,(R Z5270 u112 112),Z958,Z958⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨Z2830,Z6626,Z2830,Z2830⟩,⟨(R (R (R Z4139 u20 20) u84 84) u96 96),Z7541,(R (R (R Z4139 u20 20) u84 84) u96 96),(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4733 u20 20) u76 76) u84 84),Z7596,(R u65 Z21 65)⟩,⟨Z1076,(R Z5346 u96 96),Z1076,Z1076⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R u64 Z2896 64),Z6698,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4876 u76 76) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1316,(R Z5518 u96 96),Z1316,Z1316⟩,⟨Z2187,Z6172,Z2187,Z2187⟩,⟨(R Z3261 u128 128),Z6900,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z555,Z5056,Z555,Z555⟩,⟨(R u126 Z1536 126),(R Z5629 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6334,Z2347,Z2347⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩,⟨⟨Z775,(R (R Z5152 u20 20) u84 84),Z775,Z775⟩,⟨Z1759,Z5788,Z1759,Z1759⟩,⟨Z2667,Z6500,Z2667,Z2667⟩,⟨Z3738,Z7310,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),Z7674,(R u65 Z62 65)⟩,⟨Z1124,(R Z5399 u112 112),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6738,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4915 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5559 u112 112),Z1369,Z1369⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨Z3322,Z6938,Z3322,Z3322⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5082 u20 20) u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1579 u15 15),(R Z5646 u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2418,Z6370,Z2418,Z2418⟩,⟨Z3566,(R Z7200 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5177 u20 20) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5818 u112 112),Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z6548,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z7424,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4813 u76 76) u96 96),Z7729,Z159⟩,⟨Z1197,(R Z5432 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6080,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z3032 57),Z6764,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4965,Z459,Z459⟩,⟨Z1398,(R Z5590 u96 96),Z1398,Z1398⟩,⟨Z2259,Z6252,Z2259,Z2259⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩,⟨⟨Z663,(R (R Z5113 u20 20) u84 84),Z663,Z663⟩,⟨(R u1 Z1677 1),Z5686,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2476 u46 46),Z6412,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3613,Z7233,Z3613,Z3613⟩⟩,⟨⟨(R Z912 u84 84),Z5227,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1859,(R Z5845 u112 112),Z1859,Z1859⟩,⟨(R u126 Z2809 126),Z6590,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,Z7491,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z267,(R Z4847 u76 76),Z7783,Z267⟩,⟨(R u121 Z1270 121),Z5484,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z6844,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z514 u15 15),Z5017,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5611 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6298,Z2310,Z2310⟩,⟨Z3445,Z7074,Z3445,Z3445⟩⟩,⟨⟨Z704,(R (R (R Z5131 u20 20) u84 84) u112 112),Z704,Z704⟩,⟨Z1735,Z5740,Z1735,Z1735⟩,⟨Z2576,Z6456,Z2576,Z2576⟩,⟨Z3689,Z7267,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5297 u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5956,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2839,Z6658,Z2839,Z2839⟩,⟨Z4197,Z7557,Z4197,Z4197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4299,Z7573,(R u1 Z5 1)⟩,⟨Z1044,Z5311,Z1044,Z1044⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨Z2853,Z6670,Z2853,Z2853⟩⟩,⟨⟨Z292,(R Z4858 u76 76),Z7833,Z292⟩,⟨(R u121 Z1279 121),Z5499,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6132,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6888,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z535,Z5032,Z535,Z535⟩,⟨Z1479,(R Z5617 u96 96),Z1479,Z1479⟩,⟨Z2322,Z6308,Z2322,Z2322⟩,⟨Z3456,Z7083,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5137 u20 20) u84 84),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1744,Z5750,Z1744,Z1744⟩,⟨(R Z2607 u116 116),Z6472,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3710,(R Z7281 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4749 u76 76),(R Z7625 u116 116),(R u65 Z33 65)⟩,⟨Z1103,Z5353,Z1103,Z1103⟩,⟨Z1966,Z6012,Z1966,Z1966⟩,⟨(R Z2928 u128 128),(R Z6712 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4887 u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1336,Z5528,Z1336,Z1336⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6906,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z561,(R (R Z5065 u20 20) u84 84),Z561,Z561⟩,⟨Z1553,(R (R Z5634 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6344 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7173,Z3519,Z3519⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z5164 u20 20) u84 84),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1764,(R Z5796 u112 112),Z1764,Z1764⟩,⟨Z2677,Z6516,Z2677,Z2677⟩,⟨Z3758,Z7349,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4774 u76 76),Z7691,(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5418 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6050,Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4938,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5570 u112 112),Z1379,Z1379⟩,⟨Z2247,Z6224,Z2247,Z2247⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z5092 u20 20) u84 84),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5651 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2439,Z6388,Z2439,Z2439⟩,⟨Z3574,Z7210,Z3574,Z3574⟩⟩,⟨⟨Z882,(R (R Z5183 u20 20) u84 84),Z882,Z882⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨Z2758,Z6560,Z2758,Z2758⟩,⟨Z3821,Z7447,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4829 u76 76) u96 96),Z7743,(R Z166 u20 20)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5440 u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2112 121),(R Z6094 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6783,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z484,Z4975,Z484,Z484⟩,⟨Z1407,(R Z5597 u96 96),Z1407,Z1407⟩,⟨Z2270,Z6262,Z2270,Z2270⟩,⟨Z3388,Z7049,Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R (R Z5118 u20 20) u84 84) u96 96),Z683,Z683⟩,⟨(R u65 Z1695 65),Z5694,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7243,Z3635,Z3635⟩⟩,⟨⟨Z917,(R (R Z5240 u96 96) u112 112),Z917,Z917⟩,⟨Z1876,(R Z5850 u112 112),Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z6606,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3885,Z7518,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4395 u112 112),Z7588,(R u1 Z11 1)⟩,⟨Z1058,(R Z5327 u96 96),Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),Z5978,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6682 u116 116),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4864 u76 76),Z7839,(R (R Z296 u69 69) u72 72)⟩,⟨Z1296,Z5508,Z1296,Z1296⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨(R u64 Z3221 64),Z6892,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z548,(R Z5040 u112 112),Z548,Z548⟩,⟨Z1495,(R Z5622 u96 96),Z1495,Z1495⟩,⟨Z2334,Z6316,Z2334,Z2334⟩,⟨Z3471,Z7107,Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5142 u20 20) u84 84),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1752,Z5759,Z1752,Z1752⟩,⟨(R Z2612 u116 116),Z6480,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3716,Z7286,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4753 u20 20) u76 76) u84 84),Z7647,(R u1 Z37 1)⟩,⟨Z1108,Z5371,Z1108,Z1108⟩,⟨Z1973,(R Z6022 u116 116),Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z6720,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4900 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨(R u99 Z2220 99),Z6194,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6912,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z565,(R (R Z5071 u20 20) u84 84),Z565,Z565⟩,⟨Z1558,(R Z5639 u96 96),Z1558,Z1558⟩,⟨Z2402,Z6352,Z2402,Z2402⟩,⟨Z3525,Z7190,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5170 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R Z5800 u112 112),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R Z2690 u20 20),Z6524,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3775,Z7388,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4786 u76 76) u96 96),Z7701,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5424 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z6060,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4950,Z436,Z436⟩,⟨(R Z1390 u123 123),Z5578,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2252,Z6232,Z2252,Z2252⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5100 u20 20) u84 84),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u64 Z1616 64),(R Z5665 u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6398,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3594,Z7222,Z3594,Z3594⟩⟩,⟨⟨Z895,(R (R Z5188 u20 20) u84 84),Z895,Z895⟩,⟨(R u99 Z1846 99),Z5836,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2767,Z6572,Z2767,Z2767⟩,⟨Z3830,Z7465,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4834 u76 76) u96 96),Z7758,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5456,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z6104,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6789,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4990 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5602 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2289 u112 112),Z6278,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3425,Z7058,Z3425,Z3425⟩⟩,⟨⟨Z695,(R (R (R Z5122 u20 20) u84 84) u96 96),Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z5725 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6436,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,Z7252,Z3665,Z3665⟩⟩,⟨⟨(R Z941 u20 20),(R Z5251 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z5859,Z1893,Z1893⟩,⟨Z2827,Z6618,Z2827,Z2827⟩,⟨Z4107,Z7527,Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4575,Z7593,(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5342 u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1953,Z5988,Z1953,Z1953⟩,⟨Z2885,Z6690,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4869 u76 76) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5514 u96 96) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2183,Z6160,Z2183,Z2183⟩,⟨(R (R Z3258 u123 123) u128 128),Z6897,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z552,Z5050,Z552,Z552⟩,⟨Z1499,(R Z5626 u96 96),Z1499,Z1499⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨Z3495,Z7133,Z3495,Z3495⟩⟩,⟨⟨Z770,(R (R Z5148 u20 20) u84 84),Z770,Z770⟩,⟨Z1756,(R Z5772 u112 112),Z1756,Z1756⟩,⟨(R u99 Z2655 99),Z6494,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3733,(R Z7292 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4757 u20 20) u76 76) u84 84),Z7656,(R u1 Z41 1)⟩,⟨Z1116,Z5380,Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6034,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6735,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,Z5551,Z1361,Z1361⟩,⟨(R u99 Z2230 99),Z6202,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3319,Z6924,Z3319,Z3319⟩⟩,⟨⟨Z606,(R (R Z5078 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1574 u15 15),(R Z5643 u96 96),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2412,Z6362,Z2412,Z2412⟩,⟨Z3550,Z7196,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z5813,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2735,Z6536,Z2735,Z2735⟩,⟨Z3783,Z7407,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4797 u76 76),Z7719,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6068,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z3022 57),Z6760,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,Z4955,Z452,Z452⟩,⟨Z1394,Z5585,Z1394,Z1394⟩,⟨Z2256,Z6244,Z2256,Z2256⟩,⟨Z3375,Z7033,Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z5109 u20 20) u84 84),Z653,Z653⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R u64 Z2464 64),Z6406,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3609,Z7228,Z3609,Z3609⟩⟩,⟨⟨Z909,Z5214,Z909,Z909⟩,⟨(R u99 Z1853 99),(R Z5841 u112 112),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u126 Z2803 126),Z6584,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3840,Z7479,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4839 u76 76),Z7765,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5480,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z6796,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z492 u76 76),Z5011,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5607 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6292,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3433,Z7070,Z3433,Z3433⟩⟩,⟨⟨Z701,(R (R (R Z5126 u20 20) u84 84) u96 96),Z701,Z701⟩,⟨Z1724,(R Z5736 u112 112),Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7260,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5275,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1902,Z5871,Z1902,Z1902⟩,⟨Z2833,Z6628,Z2833,Z2833⟩,⟨(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z7544 u116 116),(R (R (R Z4163 u20 20) u84 84) u112 112),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4736 u76 76),Z7600,(R u65 Z22 65)⟩,⟨Z1077,(R Z5348 u96 96),Z1077,Z1077⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨Z2914,(R Z6702 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4879 u76 76),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1317,(R Z5519 u96 96),Z1317,Z1317⟩,⟨Z2188,Z6174,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6902,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z556,(R (R Z5057 u20 20) u84 84),Z556,Z556⟩,⟨(R u126 Z1544 126),(R Z5630 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),Z6336,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z7159,Z3503,Z3503⟩⟩,⟨⟨Z777,(R (R Z5155 u20 20) u84 84),Z777,Z777⟩,⟨Z1760,(R Z5789 u112 112),Z1760,Z1760⟩,⟨Z2668,Z6502,Z2668,Z2668⟩,⟨Z3750,Z7322,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4762 u20 20) u76 76) u84 84),Z7678,(R u65 Z63 65)⟩,⟨Z1125,(R Z5400 u112 112),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6042,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6739,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4924 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5562,Z1370,Z1370⟩,⟨Z2243,Z6216,Z2243,Z2243⟩,⟨Z3323,Z6942,Z3323,Z3323⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5086 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1591 79),(R Z5647 u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2423 u15 15),Z6378,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3568,Z7203,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5178 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5819 u112 112),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6550,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,Z7430,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4822 u76 76),Z7735,(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),(R Z5435 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6779,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z472,(R Z4966 u96 96),Z472,Z472⟩,⟨Z1400,(R (R Z5591 u96 96) u112 112),Z1400,Z1400⟩,⟨Z2260,Z6254,Z2260,Z2260⟩,⟨Z3382,Z7043,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5114 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5689 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z6414,Z2507,Z2507⟩,⟨Z3615,Z7234,Z3615,Z3615⟩⟩,⟨⟨(R Z913 u84 84),Z5231,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1862,(R Z5846 u112 112),Z1862,Z1862⟩,⟨(R u126 Z2812 126),Z6592,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3866,Z7496,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z268,(R Z4849 u76 76),Z7787,Z268⟩,⟨(R u121 Z1271 121),Z5487,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6124,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6884,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u15 15),Z5019,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5613 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6300,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z7076,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5132 u20 20) u84 84),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1738,Z5741,Z1738,Z1738⟩,⟨(R (R Z2581 u54 54) u58 58),Z6458,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,Z7268,Z3690,Z3690⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5301,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5958,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2848,Z6660,Z2848,Z2848⟩,⟨(R Z4201 u96 96),(R Z7559 u116 116),(R Z4201 u96 96),(R Z4201 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4319 u96 96),Z7578,(R u1 Z6 1)⟩,⟨Z1046,Z5312,Z1046,Z1046⟩,⟨Z1928,Z5972,Z1928,Z1928⟩,⟨Z2856,Z6672,Z2856,Z2856⟩⟩,⟨⟨Z293,(R Z4859 u76 76),(R Z7835 u116 116),Z293⟩,⟨(R u121 Z1280 121),Z5503,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2163,Z6134,Z2163,Z2163⟩,⟨Z3211,Z6889,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z538 79),Z5035,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1481,(R (R Z5618 u96 96) u112 112),Z1481,Z1481⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5138 u20 20) u84 84),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1746,Z5752,Z1746,Z1746⟩,⟨(R Z2608 u116 116),Z6474,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3712,Z7283,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4750 u76 76),Z7629,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1104,(R Z5356 u112 112),Z1104,Z1104⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R (R Z2930 u116 116) u128 128),Z6713,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4888 u76 76) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨Z2216,Z6188,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6907,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z562,(R (R (R Z5066 u20 20) u84 84) u112 112),Z562,Z562⟩,⟨Z1554,(R (R Z5635 u96 96) u112 112),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6346,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z7183,Z3521,Z3521⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R Z5165 u20 20) u84 84) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u99 Z1794 99),(R Z5797 u112 112),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2678,Z6518,Z2678,Z2678⟩,⟨Z3759,Z7372,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4777 u76 76) u112 112),Z7692,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5419,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4939 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5571 u112 112),Z1381,Z1381⟩,⟨Z2248,(R Z6226 u116 116),Z2248,Z2248⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5094 u20 20) u84 84),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1612,(R Z5652 u96 96),Z1612,Z1612⟩,⟨(R u79 Z2440 79),Z6390,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3589,Z7211,Z3589,Z3589⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5184 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,Z5829,Z1838,Z1838⟩,⟨Z2761,(R Z6562 u116 116),Z2761,Z2761⟩,⟨Z3823,Z7449,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4830 u76 76) u96 96),Z7754,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5441 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2115 121),Z6098,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6784,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z485,(R Z4983 u96 96),Z485,Z485⟩,⟨Z1410,(R Z5599 u96 96),Z1410,Z1410⟩,⟨Z2271,Z6264,Z2271,Z2271⟩,⟨Z3390,(R Z7051 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z685,(R (R (R Z5119 u20 20) u84 84) u96 96),Z685,Z685⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5696,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2538 121),Z6430,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,Z7244,Z3658,Z3658⟩⟩,⟨⟨Z935,(R Z5243 u96 96),Z935,Z935⟩,⟨Z1879,(R Z5851 u112 112),Z1879,Z1879⟩,⟨Z2821,Z6608,Z2821,Z2821⟩,⟨Z3886,Z7522,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4407,Z7589,(R u1 Z12 1)⟩,⟨Z1067,(R Z5333 u112 112),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z5980,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6684 u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4866 u76 76),Z7845,(R (R Z297 u69 69) u72 72)⟩,⟨Z1302,(R Z5511 u96 96),Z1302,Z1302⟩,⟨Z2173,Z6150,Z2173,Z2173⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨Z549,(R Z5041 u112 112),Z549,Z549⟩,⟨Z1496,(R Z5623 u96 96),Z1496,Z1496⟩,⟨Z2336,Z6318,Z2336,Z2336⟩,⟨Z3472,Z7114,Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5143 u20 20) u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1753,Z5760,Z1753,Z1753⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3719,(R Z7288 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4754 u20 20) u76 76) u84 84),Z7648,(R u1 Z38 1)⟩,⟨Z1110,Z5372,Z1110,Z1110⟩,⟨Z1974,Z6028,Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4903 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1349,Z5541,Z1349,Z1349⟩,⟨Z2222,Z6196,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6913,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z566,(R (R Z5072 u20 20) u84 84),Z566,Z566⟩,⟨Z1560,(R Z5640 u96 96),Z1560,Z1560⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,⟨Z3545,Z7191,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5171 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5801 u112 112),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R Z2691 u20 20),(R Z6526 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3778,(R Z7390 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z87,(R Z4788 u76 76),Z7707,Z87⟩,⟨(R u7 Z1143 7),Z5426,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2056,Z6062,Z2056,Z2056⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6754,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4951,Z440,Z440⟩,⟨(R Z1391 u123 123),Z5580,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2253,Z6236,Z2253,Z2253⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩,⟨⟨Z644,(R (R Z5101 u20 20) u84 84),Z644,Z644⟩,⟨Z1623,Z5668,Z1623,Z1623⟩,⟨Z2459,Z6400,Z2459,Z2459⟩,⟨Z3595,Z7223,Z3595,Z3595⟩⟩,⟨⟨Z897,(R (R Z5189 u20 20) u84 84),Z897,Z897⟩,⟨(R u99 Z1848 99),Z5837,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2770,Z6578,Z2770,Z2770⟩,⟨Z3833,(R Z7466 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4835 u76 76) u96 96),Z7759,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6108,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4995 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5604 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6280,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨Z696,(R (R (R Z5123 u20 20) u84 84) u96 96),Z696,Z696⟩,⟨(R u65 Z1704 65),Z5731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6440,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z7253,Z3666,Z3666⟩⟩,⟨⟨(R Z942 u20 20),Z5256,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,Z5861,Z1894,Z1894⟩,⟨Z2828,Z6620,Z2828,Z2828⟩,⟨(R (R Z4121 u20 20) u84 84),Z7535,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4651 u112 112),Z7594,(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),(R Z5344 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R u64 Z2887 64),Z6692,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4874 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5515 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2185,(R Z6162 u116 116),Z2185,Z2185⟩,⟨(R (R Z3259 u123 123) u128 128),Z6898,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z553,Z5053,Z553,Z553⟩,⟨(R u126 Z1533 126),(R Z5627 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6330,Z2345,Z2345⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩,⟨⟨Z771,(R (R (R Z5150 u20 20) u84 84) u112 112),Z771,Z771⟩,⟨Z1757,(R Z5773 u112 112),Z1757,Z1757⟩,⟨(R u99 Z2658 99),Z6496,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3735,Z7297,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4758 u20 20) u76 76) u84 84),Z7662,(R u1 Z42 1)⟩,⟨Z1119,(R Z5390 u112 112),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6736,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4911 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5552 u112 112),Z1364,Z1364⟩,⟨(R u99 Z2233 99),Z6210,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3320,Z6928,Z3320,Z3320⟩⟩,⟨⟨Z609,(R (R Z5080 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1577 u15 15),(R Z5644 u96 96),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2413,Z6366,Z2413,Z2413⟩,⟨Z3563,Z7197,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z6538,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3799,Z7413,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4803 u76 76),Z7723,Z141⟩,⟨(R u7 Z1149 7),Z5430,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6070,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u57 Z3030 57),(R Z6762 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z453,Z4958,Z453,Z453⟩,⟨Z1395,Z5586,Z1395,Z1395⟩,⟨Z2257,Z6248,Z2257,Z2257⟩,⟨Z3376,Z7039,Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z5110 u20 20) u84 84),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5680 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2471 64),Z6408,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3610,Z7230,Z3610,Z3610⟩⟩,⟨⟨Z910,(R Z5222 u96 96),Z910,Z910⟩,⟨Z1855,(R Z5842 u112 112),Z1855,Z1855⟩,⟨(R u126 Z2806 126),Z6586,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3841,(R Z7481 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4840 u76 76),Z7771,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5481 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z6116,Z2131,Z2131⟩,⟨(R u126 Z3199 126),Z6808,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R Z5014 u112 112),Z493,Z493⟩,⟨Z1447,(R Z5609 u96 96),Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u112 112),Z6294,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3441,Z7071,Z3441,Z3441⟩⟩,⟨⟨Z702,(R (R Z5127 u20 20) u84 84),Z702,Z702⟩,⟨Z1726,(R Z5737 u112 112),Z1726,Z1726⟩,⟨Z2556,Z6452,Z2556,Z2556⟩,⟨Z3677,(R Z7263 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5288,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1905,Z5872,Z1905,Z1905⟩,⟨Z2836,Z6654,Z2836,Z2836⟩,⟨(R (R Z4165 u20 20) u84 84),Z7553,(R (R Z4165 u20 20) u84 84),(R (R Z4165 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4744 u76 76) u112 112),Z7607,(R u65 Z23 65)⟩,⟨Z1079,(R Z5349 u96 96),Z1079,Z1079⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨Z2920,(R Z6704 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),(R Z4882 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1325,(R Z5520 u96 96),Z1325,Z1325⟩,⟨Z2189,Z6176,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6903,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z557,(R (R Z5059 u20 20) u84 84),Z557,Z557⟩,⟨(R u126 Z1545 126),(R Z5631 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2382 126),Z6338,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z7163,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z5157 u20 20) u84 84),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1761,Z5790,Z1761,Z1761⟩,⟨Z2669,Z6504,Z2669,Z2669⟩,⟨Z3753,Z7327,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R Z7680 u116 116),(R u65 Z64 65)⟩,⟨Z1126,(R Z5401 u112 112),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6044,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6743,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4926,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5565,Z1372,Z1372⟩,⟨Z2244,Z6218,Z2244,Z2244⟩,⟨Z3324,Z6949,Z3324,Z3324⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5088 u20 20) u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1592,(R Z5648 u96 96),Z1592,Z1592⟩,⟨(R Z2425 u15 15),Z6380,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3569,Z7204,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5179 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5820 u112 112),Z1834,Z1834⟩,⟨Z2748,Z6552,Z2748,Z2748⟩,⟨Z3806,Z7434,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z163,(R Z4825 u76 76),(R Z7739 u116 116),Z163⟩,⟨(R Z1205 u20 20),(R (R Z5436 u96 96) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z6086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6780,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,Z4968,Z473,Z473⟩,⟨Z1401,(R Z5592 u96 96),Z1401,Z1401⟩,⟨Z2261,Z6256,Z2261,Z2261⟩,⟨Z3384,Z7045,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5115 u20 20) u84 84) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5690 u112 112),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7236 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z914 u84 84),Z5234,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,(R Z5847 u112 112),Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R Z6594 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,Z7502,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4852 u76 76) u112 112),(R Z7789 u116 116),Z269⟩,⟨(R u121 Z1274 121),(R Z5491 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6126,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6885,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u15 15),Z5020,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5614 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6302,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z7077,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5133 u20 20) u84 84),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1740,Z5744,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),Z6460,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,Z7271,Z3691,Z3691⟩⟩,⟨⟨Z1023,Z5304,Z1023,Z1023⟩,⟨(R Z1922 u69 69),Z5960,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2849,Z6664,Z2849,Z2849⟩,⟨Z4259,Z7563,Z4259,Z4259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4371 u96 96),Z7583,(R u1 Z7 1)⟩,⟨Z1047,(R Z5314 u96 96),Z1047,Z1047⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R Z2873 u87 87),Z6674,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4861 u76 76) u112 112),Z7836,(R (R Z294 u69 69) u72 72)⟩,⟨Z1282,Z5505,Z1282,Z1282⟩,⟨Z2164,Z6136,Z2164,Z2164⟩,⟨(R u64 Z3219 64),Z6890,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5038 u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1484,(R Z5619 u96 96),Z1484,Z1484⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨Z3469,Z7097,Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5140 u20 20) u84 84),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1749,(R Z5754 u112 112),Z1749,Z1749⟩,⟨(R Z2610 u116 116),Z6476,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3713,Z7284,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4751 u20 20) u76 76) u84 84),Z7638,Z35⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z6717,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4893 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,Z5534,Z1339,Z1339⟩,⟨(R u99 Z2217 99),Z6190,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6909,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z563,(R (R Z5068 u20 20) u84 84),Z563,Z563⟩,⟨Z1555,(R (R Z5636 u96 96) u112 112),Z1555,Z1555⟩,⟨(R Z2396 u112 112),Z6348,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3522,Z7188,Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z5166 u20 20) u84 84),Z811,Z811⟩,⟨(R u99 Z1799 99),(R Z5798 u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2680,Z6520,Z2680,Z2680⟩,⟨Z3760,(R Z7375 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4782 u76 76),Z7693,(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5420,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6054,Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u123 123),Z6751,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4945 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨Z2249,(R Z6228 u116 116),Z2249,Z2249⟩,⟨Z3353,Z6997,Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R (R Z5095 u20 20) u84 84) u112 112),Z631,Z631⟩,⟨Z1614,Z5659,Z1614,Z1614⟩,⟨(R u79 Z2443 79),Z6392,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3591,Z7216,Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5185 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u35 35),Z5832,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2764,Z6568,Z2764,Z2764⟩,⟨Z3824,Z7453,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z4831 u76 76) u96 96) u112 112),Z7755,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5442 u96 96),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6785,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4984 u96 96) u112 112),Z486,Z486⟩,⟨Z1413,(R Z5600 u96 96),Z1413,Z1413⟩,⟨Z2276,Z6272,Z2276,Z2276⟩,⟨Z3422,Z7052,Z3422,Z3422⟩⟩,⟨⟨Z689,(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),Z689,Z689⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5704,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2541 121),Z6432,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7246 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z938 u20 20),(R Z5245 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,(R Z5852 u112 112),Z1885,Z1885⟩,⟨Z2825,Z6610,Z2825,Z2825⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z7525,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4467 u96 96),Z7591,(R u1 Z13 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5340 u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨Z2878,Z6686,Z2878,Z2878⟩⟩,⟨⟨(R Z298 u69 69),(R Z4867 u76 76),(R Z7851 u116 116),(R Z298 u69 69)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5512 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2175,Z6154,Z2175,Z2175⟩,⟨(R Z3237 u61 61),Z6895,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z550,Z5046,Z550,Z550⟩,⟨Z1497,(R Z5624 u96 96),Z1497,Z1497⟩,⟨Z2339,Z6320,Z2339,Z2339⟩,⟨Z3488,Z7119,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5145 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1754,(R Z5770 u112 112),Z1754,Z1754⟩,⟨Z2620,(R Z6488 u116 116),Z2620,Z2620⟩,⟨Z3722,Z7289,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z7654,(R u1 Z39 1)⟩,⟨Z1113,(R Z5375 u112 112),Z1113,Z1113⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4904 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,Z5543,Z1355,Z1355⟩,⟨(R u99 Z2224 99),Z6198,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3317,(R Z6915 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z569,(R (R Z5073 u20 20) u84 84),Z569,Z569⟩,⟨Z1564,(R Z5641 u96 96),Z1564,Z1564⟩,⟨Z2407,Z6356,Z2407,Z2407⟩,⟨Z3547,Z7192,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5805,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2692 u20 20),Z6532,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3780,Z7394,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4792 u76 76) u112 112),Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5427,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2068,Z6064,Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6755,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z441,Z4952,Z441,Z441⟩,⟨(R Z1392 u123 123),Z5581,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2254,Z6238,Z2254,Z2254⟩,⟨Z3372,Z7027,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5102 u20 20) u84 84) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u64 Z1626 64),Z5670,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2461,Z6402,Z2461,Z2461⟩,⟨Z3596,Z7226,Z3596,Z3596⟩⟩,⟨⟨Z899,(R (R Z5190 u20 20) u84 84),Z899,Z899⟩,⟨(R u99 Z1849 99),(R Z5839 u112 112),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2771,Z6580,Z2771,Z2771⟩,⟨Z3835,Z7474,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4836 u76 76) u96 96),(R Z7761 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z5463,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6794,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z5001,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5605 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6284,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3428,Z7068,Z3428,Z3428⟩⟩,⟨⟨Z699,(R (R (R Z5124 u20 20) u84 84) u96 96),Z699,Z699⟩,⟨Z1712,(R Z5734 u112 112),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6442 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,Z7256,Z3668,Z3668⟩⟩,⟨⟨Z943,Z5260,Z943,Z943⟩,⟨Z1895,Z5865,Z1895,Z1895⟩,⟨Z2829,(R Z6622 u116 116),Z2829,Z2829⟩,⟨(R (R Z4123 u20 20) u84 84),Z7540,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4659 u112 112),(R Z7595 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5345 u96 96) u112 112),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1955,Z5992,Z1955,Z1955⟩,⟨Z2888,(R Z6694 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z309 7),(R Z4875 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1315,(R Z5517 u96 96),Z1315,Z1315⟩,⟨Z2186,Z6168,Z2186,Z2186⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z6899 u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z554,Z5055,Z554,Z554⟩,⟨(R u126 Z1535 126),(R Z5628 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6332,Z2346,Z2346⟩,⟨Z3500,(R Z7150 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z774,(R (R Z5151 u20 20) u84 84),Z774,Z774⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R (R Z2661 u116 116) u123 123),Z6498,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3737,Z7299,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4760 u20 20) u76 76) u84 84),Z7663,(R u1 Z45 1)⟩,⟨Z1123,(R Z5397 u112 112),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6737,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5558,Z1368,Z1368⟩,⟨(R Z2238 u123 123),Z6212,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩,⟨⟨Z618,(R (R (R Z5081 u20 20) u84 84) u112 112),Z618,Z618⟩,⟨(R Z1578 u15 15),(R Z5645 u96 96),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2415,Z6368,Z2415,Z2415⟩,⟨Z3564,Z7198,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5817 u112 112),Z1830,Z1830⟩,⟨(R (R Z2741 u54 54) u61 61),Z6546,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3800,Z7418,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z152,(R Z4811 u76 76),(R Z7728 u116 116),Z152⟩,⟨Z1182,(R Z5431 u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6078,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z3031 57),Z6763,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z456,Z4962,Z456,Z456⟩,⟨Z1397,(R Z5587 u96 96),Z1397,Z1397⟩,⟨Z2258,Z6250,Z2258,Z2258⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R Z5112 u20 20) u84 84),Z657,Z657⟩,⟨(R u1 Z1668 1),Z5683,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,Z6410,Z2472,Z2472⟩,⟨Z3611,Z7232,Z3611,Z3611⟩⟩,⟨⟨(R Z911 u84 84),Z5224,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1857,(R Z5843 u112 112),Z1857,Z1857⟩,⟨(R u126 Z2807 126),Z6588,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3854,Z7485,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4842 u76 76) u112 112),Z7782,Z247⟩,⟨(R u121 Z1268 121),Z5483,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z503,Z5015,Z503,Z503⟩,⟨Z1461,(R (R Z5610 u96 96) u112 112),Z1461,Z1461⟩,⟨Z2295,Z6296,Z2295,Z2295⟩,⟨Z3443,Z7072,Z3443,Z3443⟩⟩,⟨⟨Z703,(R (R Z5128 u20 20) u84 84),Z703,Z703⟩,⟨Z1729,Z5738,Z1729,Z1729⟩,⟨Z2560,Z6454,Z2560,Z2560⟩,⟨Z3679,Z7266,Z3679,Z3679⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5296 u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5954,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2837,Z6656,Z2837,Z2837⟩,⟨(R (R Z4187 u20 20) u84 84),Z7554,(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4745 u76 76),Z7618,(R u65 Z31 65)⟩,⟨Z1082,(R Z5350 u96 96),Z1082,Z1082⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R (R Z2925 u116 116) u128 128),Z6708,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4883 u76 76) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1326,Z5524,Z1326,Z1326⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6904,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z559,(R (R (R Z5060 u20 20) u84 84) u96 96),Z559,Z559⟩,⟨(R u126 Z1546 126),(R (R Z5632 u96 96) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z6340,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,(R Z7165 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5158 u20 20) u84 84) u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1762,Z5792,Z1762,Z1762⟩,⟨Z2671,Z6510,Z2671,Z2671⟩,⟨Z3754,Z7338,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z7683 u116 116),(R u65 Z65 65)⟩,⟨Z1127,(R Z5402 u112 112),Z1127,Z1127⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6744,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4933,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5568 u112 112),Z1373,Z1373⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z3325,Z6955,Z3325,Z3325⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1595 79),(R Z5649 u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2426 u15 15),Z6382,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3570,Z7205,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5180 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5821 u112 112),Z1835,Z1835⟩,⟨Z2749,Z6554,Z2749,Z2749⟩,⟨Z3808,Z7440,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4826 u76 76) u96 96),Z7740,(R Z164 u20 20)⟩,⟨Z1206,(R Z5437 u96 96),Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z6090,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3088 64),Z6781,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z476,Z4971,Z476,Z476⟩,⟨Z1404,(R Z5595 u96 96),Z1404,Z1404⟩,⟨Z2262,Z6258,Z2262,Z2262⟩,⟨Z3385,Z7047,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5116 u20 20) u84 84) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5691 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6420,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩,⟨⟨Z915,(R Z5236 u96 96),Z915,Z915⟩,⟨Z1873,(R Z5848 u112 112),Z1873,Z1873⟩,⟨(R u126 Z2815 126),(R Z6596 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,Z7508,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z270,(R Z4853 u76 76),Z7803,Z270⟩,⟨(R u121 Z1276 121),(R Z5492 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6128,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3208 126),Z6886,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u15 15),Z5028,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5615 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6304,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z7079,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5135 u20 20) u84 84),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1741,Z5745,Z1741,Z1741⟩,⟨Z2593,Z6462,Z2593,Z2593⟩,⟨Z3696,Z7278,Z3696,Z3696⟩⟩,⟨⟨Z1032,Z5307,Z1032,Z1032⟩,⟨(R (R Z1923 u69 69) u103 103),Z5962,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2850,(R Z6666 u116 116),Z2850,Z2850⟩,⟨(R Z4263 u96 96),Z7568,(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29936 ok29936)
