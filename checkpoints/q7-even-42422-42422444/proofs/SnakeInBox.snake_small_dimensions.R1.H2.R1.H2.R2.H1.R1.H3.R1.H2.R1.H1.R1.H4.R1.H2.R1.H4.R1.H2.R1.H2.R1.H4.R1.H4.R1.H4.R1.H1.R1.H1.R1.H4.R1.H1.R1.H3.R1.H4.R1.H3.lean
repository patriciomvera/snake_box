import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s35707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 7010483405318030360596) (lf 57349)) (node (lf 990879889489035404) (lf 1144030862041055243) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 864796144030826654) (lf 9371765743541136310324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17114587355) (lf 1103464381204840456) (lf 17114587355) (lf 17114587355))) (node (node (lf 9740205138888510980100) (lf 3342697) (lf 765702103586127908) (lf 9740205138888510980100)) (node (lf 15235080355) (lf 981868287690752024) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 100060390441014) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 134701181108260) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456909) (lf 810733704162213916) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 9371765730346996776988) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190349) (lf 1080980466318344250) (lf 15101190349) (lf 15101190349)) (node (lf 202317723664432) (lf 7305586267904576503816) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 18143619768341) (lf 864791193073483830) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148056213) (lf 819749694074175532) (lf 12148056213) (lf 12148056213)) (node (lf 1108007568218308758) (lf 1144026463994478664) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140203706269886) (lf 8191264170624869285896) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335429) (lf 3506497) (lf 999880488116797460) (lf 1335429)) (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8265006135112823734324) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 1103469879031496716) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957921293) (lf 3252619) (lf 8781650069469870669862) (lf 24740957921293)) (node (lf 15369347237) (lf 1026904284635660312) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 9150449851752004452406) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960171) (lf 1103489673596534846) (lf 16040960171) (lf 16040960171))) (node (node (lf 10403111059) (lf 1116978478555529244) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1144040757645852730) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 7231844327605877866504) (lf 2023603) (lf 2023603))) (node (node (lf 119307817394327) (lf 116557561364538) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499317) (lf 1144008871808286764) (lf 1499317) (lf 1499317)) (node (lf 15101272217) (lf 1117015860944044104) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 7969660049559096819724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 891795196571336726) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 9371648634557661675544) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530236715075) (lf 8043699249423435006004) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 83571943604235) (lf 8191246189211708604484) (lf 253969)) (node (lf 15503515811) (lf 9150593950447406153752) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 9371972910223507357750) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 1103512765085892696) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626131) (lf 1116987274916986924) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 8412634117704157593628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544182333624451366932) (lf 8412634137495366893632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114800375) (lf 7305658325498614562824) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232839) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959840795) (lf 1080958476085690412) (lf 3959840795) (lf 3959840795)) (node (lf 999920078253867210) (lf 8486529206778466173004) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 720652913172807692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 747685506053357600) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 7822230218754297856024) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026937276495052932) (lf 8412724202890844700724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 1103490770692259866) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 83572212432920) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 810733698726395932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 119852807815226) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 5534689829625983565832) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230220957683957892) (lf 981883680853491723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 9150666010240467468316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577716441) (lf 9371954901322555981888) (lf 16577716441) (lf 16577716441)) (node (lf 2007277) (lf 7453340364479616499720) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 126453166161992) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658630516849915559964) (lf 8412697176895033917484) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 69825498701915) (lf 9372062998708729348180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 972854492306014220) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 8191075026037589147668) (lf 548869)) (node (lf 4228128799) (lf 1026943869403299936) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 954862082686664756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 1103475376321282056) (lf 17114587343) (lf 17114587343))) (node (node (lf 10268844169) (lf 3309935) (lf 8191246171619522560036) (lf 10268844169)) (node (lf 1351717) (lf 1143997876692008984) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1026920777309962294) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 1103500667102363686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 85771235573788) (lf 11879587985) (lf 11879587985)) (node (lf 1062944631225090188) (lf 954848888547131420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173905) (lf 1117012562409111610) (lf 15101173905) (lf 15101173905)) (node (lf 974947) (lf 675614717875765256) (lf 974947) (lf 974947))) (node (node (lf 48930482233367) (lf 1026920779927552054) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 9150404810258172526636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 1035944469373550664) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7231844335302459260950) (lf 1597575)) (node (lf 14966579351) (lf 6346382606463792283672) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 1103478675124649996) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95117487743109) (lf 3449251) (lf 7969876242132420296752) (lf 95117487743109)) (node (lf 99517413499013) (lf 1143997876692123672) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 981884780365283382) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 1103492972534120516) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 94561892663307) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 9371810766343270563868) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 918839882200711232) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 8191075019440519381000) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88520954912905) (lf 125353654517818) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499289) (lf 8265006130714777223212) (lf 1499289) (lf 1499289)) (node (lf 136904298930329) (lf 1117018059967332424) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326217) (lf 5682272791614206427148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 6272613645666841002010) (lf 2483200005)) (node (lf 123705863954589) (lf 774702703623634968) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 8855355988668131672116) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 1103500665894404116) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385055) (lf 702645113813434392) (lf 972885278631592004) (lf 385055)) (node (lf 8486322024707295297670) (lf 9371972893730832941080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480331) (lf 105557948629050) (lf 15906480331) (lf 15906480331)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339658901) (lf 98965375107124) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 8265096193911231774748) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 9371864829330008408128) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089207) (lf 747672311913824264) (lf 2089207) (lf 2089207))) (node (node (lf 87421711769747) (lf 1035933476740448320) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 8265060173910305767468) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8412724220483030745172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 7453232280287582666764) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3408225) (lf 7231979448788838760480) (lf 188423)) (node (lf 8265006124671490523280) (lf 8855247886883911794712) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56629748359235) (lf 9371954894725486215220) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 1103490771094913056) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695903) (lf 954846693215076376) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 7822230220953321111580) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 131948912115770) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 7010429355525432049672) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 1035926879402246196) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 810742494819418156) (lf 3959840803) (lf 3959840803)) (node (lf 14967005383) (lf 9150620994035402981440) (lf 14967005383) (lf 14967005383)) (node (lf 2089087) (lf 7305793433487435923464) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 1026932874287022156) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956087) (lf 9150620983040286703660) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668928030) (lf 9371972933313251541088) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 7010438369321756573716) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 855765300040679444) (lf 548875)) (node (lf 6375596059) (lf 1035953267681312868) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1035926877187293236) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1103490769484300296) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 3441009) (lf 7305793449980110340134) (lf 221195)) (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 864791188845625398) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 1103489672254357546) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 954848892238331932) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 1080949679992553500) (lf 3288719399) (lf 3288719399)) (node (lf 123159128408208) (lf 1117015860944044090) (lf 123159128408208) (lf 123159128408208)) (node (lf 679987) (lf 6493947543058389352456) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 1116992772475125814) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388647) (lf 918828887084318764) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769417) (lf 1008926169741606984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 6051198665889813790732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3408201) (lf 720658410730946582) (lf 1335443)) (node (lf 53328528793625) (lf 7084252369413516525592) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161600707) (lf 981883680853655604) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 1103500665357533196) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3187075) (lf 972874283515314224) (lf 95118293049477)) (node (lf 30239724199971) (lf 8486457120597125791768) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698537163) (lf 1144014369366540342) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 1103512763743715396) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46731190542357) (lf 94567328710700) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 1008892084880998428) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1026926274868215872) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 7305649318299359805448) (lf 2007221) (lf 2007221))) (node (node (lf 14563877013) (lf 136347495383051) (lf 14563877013) (lf 14563877013)) (node (lf 1482905) (lf 9150449846254446313516) (lf 1482905) (lf 1482905)) (node (lf 52232909840411) (lf 1144040757645852744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7010456379322219577356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 88521223381137) (lf 8855211858086892765208) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 8412670159695316156468) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1103489670912180246) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187979) (lf 810731504870522904) (lf 909835983359918150) (lf 1187979)) (node (lf 1450151) (lf 7084324429206577840156) (lf 1450151) (lf 1450151)) (node (lf 15906480325) (lf 1008911876090232890) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 6493884492663606050824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 98965106786356) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9150539929242110165056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 7305676339897124077576) (lf 2023607) (lf 2023607))) (node (node (lf 711654513434574986) (lf 112159514787912) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 483373) (lf 9150503889449974857772) (lf 483373) (lf 483373)) (node (lf 14832853149) (lf 9371954912317672259668) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 855760901994168332) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7969876233336327274528) (lf 1237127)) (node (lf 3422871587) (lf 7084369463003828371480) (lf 3422871587) (lf 3422871587)) (node (lf 12027736542807803314182) (lf 9371972909123995729972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 134700912672800) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8855247889082935050268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 981896874993221690) (lf 1827023) (lf 1827023)) (node (lf 16040911023) (lf 7969660047360073564168) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856673923078) (lf 1080962875944468532) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388643) (lf 7822230229749414133804) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 9372062987713613070400) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884563509310) (lf 882780300735184904) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 1117004867103031372) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 7084369478396991160372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 675621314945531924) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 7969885233938512265236) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 1117018060974129252) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 864790089333997620) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321437) (lf 134699302060040) (lf 15101321437) (lf 15101321437))) (node (node (lf 1269899) (lf 3359091) (lf 8191246172719034187814) (lf 1269899)) (node (lf 99517413499043) (lf 9371810764144247308312) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101532535098123517960) (lf 8265006136212335362102) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196226605860044900) (lf 1103490772168654896) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10134659219) (lf 1026906486276390940) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 7527136358968959959068) (lf 4228243499) (lf 4228243499)) (node (lf 131956429389968) (lf 1117018059967332410) (lf 131956429389968) (lf 131956429389968)) (node (lf 2007251) (lf 8191047997842755108872) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 9060286522) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 1026915279751823404) (lf 12282290327) (lf 12282290327)) (node (lf 15101272277) (lf 1117012562409111624) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3195211) (lf 8191237156723686408214) (lf 1089541)) (node (lf 53330676293661) (lf 8412417942723020161048) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 1080962874132201524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 1103469879568367636) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 7969885257028256448574) (lf 6346382602072256233604)) (node (lf 10847144912192639614982) (lf 8486484142194890063896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 1103512763877933126) (lf 1941733) (lf 1941733))) (node (node (lf 83417800140907063963435012) (lf 1035922481624170540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 1116978477548503068) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 1144019866924679232) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877001) (lf 139647305891898) (lf 14563877001) (lf 14563877001)) (node (lf 16711688345) (lf 981879282807144492) (lf 16711688345) (lf 16711688345)) (node (lf 121510733373595) (lf 8486457149184428113996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 7010483400919983849484) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 7305649331493499338784) (lf 11074117765)) (node (lf 123705863938193) (lf 810731499703140376) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 9371900851529957670964) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 134700241584150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 83572212318232) (lf 8781650087062056714310) (lf 1695889)) (node (lf 1351817) (lf 8412490002516081475612) (lf 1351817) (lf 1351817)) (node (lf 121509793800333) (lf 1116998268757737530) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538181550126) (lf 7453115184498247565320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6641530511650192507012) (lf 954862082686615559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460881) (lf 9150593952646429409308) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 8412724209487914467392) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161176) (lf 7305703361494888349704) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590588432522) (lf 125353386082376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532509) (lf 8486457131592242069548) (lf 532509) (lf 532509)) (node (lf 14832804045) (lf 9371972926716181774420) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 891800694129475616) (lf 40133852209157)) (node (lf 12013838499) (lf 864774695634288664) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 9150666023434607001652) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 1103489671851704356) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473609) (lf 774704907143184412) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1144026463994478650) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 5903633718300100444168) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159251) (lf 1144013269854748679) (lf 12282159251) (lf 12282159251)) (node (lf 3557072917) (lf 8486313016404165951532) (lf 3557072917) (lf 3557072917)) (node (lf 999917878626533526) (lf 1026932871938015304) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 140203773386943) (lf 8191246156226359771144) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 720662262378037388) (lf 1035944469373550603) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117039) (lf 8264961099116549947444) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321375) (lf 9372063007504822370404) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 7231844334202947633172) (lf 90117)) (node (lf 1302559) (lf 1026940571136852058) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656622) (lf 864790088797077556) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14967070879) (lf 1103469878763061256) (lf 14967070879) (lf 14967070879))) (node (node (lf 9740205143286557491204) (lf 3162479) (lf 7010555471708161441828) (lf 9740205143286557491204)) (node (lf 12013887651) (lf 1008889885857628184) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 918834384642457654) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1103478676869480486) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187981) (lf 819740903148535836) (lf 1187981) (lf 1187981)) (node (lf 792728653582860428) (lf 864776894657544220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174932173) (lf 1117009263874179130) (lf 16174932173) (lf 16174932173)) (node (lf 16175194289) (lf 7453160220494521352200) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 954863185621057590) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 7084369473998944649260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 981901273039798344) (lf 1777753) (lf 1777753)) (node (lf 1148553160883421374) (lf 8191327221019652587528) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597573) (lf 3547567) (lf 5903651740395191353366) (lf 1597573)) (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8412580087702768582708) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 1103472078054785036) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 792726999885283370) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 1035911484024619032) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500821782538) (lf 9371810780636921724982) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906463915) (lf 1103500668712976446) (lf 15906463915) (lf 15906463915))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1117024657037197370) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 7305631303900850290696) (lf 1859795) (lf 1859795))) (node (node (lf 10268893321) (lf 119856096297018) (lf 10268893321) (lf 10268893321)) (node (lf 1581239) (lf 864785691287486508) (lf 1581239) (lf 1581239)) (node (lf 16711884953) (lf 1144037459110920264) (lf 16711884953) (lf 16711884953)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 972859989864153110) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 6641602569237720039448) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 1103486372243030036) (lf 1859779) (lf 1859779))) (node (node (lf 385041) (lf 112159246352395) (lf 891820485338775620) (lf 385041)) (node (lf 15503581351) (lf 9371954879332323426328) (lf 15503581351) (lf 15503581351)) (node (lf 182524098150412) (lf 9371981917422762115126) (lf 182524098150412) (lf 182524098150412)) (node (lf 16175177901) (lf 134705073422430) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 819754097288069172) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 8855355975473992138780) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 8486421113790339317824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959775259) (lf 1116987273641525292) (lf 3959775259) (lf 3959775259)) (node (lf 999920078253867162) (lf 9150611993433217990732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 7010501415318493364236) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 765699904562872352) (lf 7231862348606289805445)) (node (lf 8265006124671624773784) (lf 8264952076524132401176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670172895966150788) (lf 8486511179185817124916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 134700510019610) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 918817895927611416) (lf 1433735) (lf 1433735)) (node (lf 10994466657705893576714) (lf 7084360458003596869660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 123151745351738) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 5682263782215928414216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 1008905281637974068) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 9372026939125384740892) (lf 1466419) (lf 1466419)) (node (lf 14967054487) (lf 8855464081656258527296) (lf 14967054487) (lf 14967054487)) (node (lf 2007261) (lf 7969849198544423469064) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 131950724382792) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 9150612001129799385178) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 999876090070286348) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 720657311219318804) (lf 548871)) (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 1144019320927797406) (lf 981883680853540916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587295) (lf 1103478674856214536) (lf 17114587295) (lf 17114587295))) (node (node (lf 684626317392527492) (lf 3342703) (lf 972867686445547556) (lf 684626317392527492)) (node (lf 55528894341157) (lf 864774696171208728) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1035927976698921014) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 134701315325990) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1319057) (lf 864776899690758172) (lf 1319057) (lf 1319057)) (node (lf 1062946280693858444) (lf 981870486714007580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174915729) (lf 1026943867054456890) (lf 16174915729) (lf 16174915729)) (node (lf 974931) (lf 5903651732698609958920) (lf 974931) (lf 974931))) (node (node (lf 48929945346057) (lf 1035927978913873974) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 9371765739143089799212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 1080980466318344264) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7305631311597431685142) (lf 1204363)) (node (lf 14966841503) (lf 6641530511643681980440) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9371810779537410097204) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1103489670241091596) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3473785) (lf 882802290967740464) (lf 95118293082253)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1008906378532159542) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 1103500669115629636) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 94567328596012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 918820090991411228) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 954868679756546112) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 720650714149552136) (lf 2040053) (lf 2040053))) (node (node (lf 10805780629) (lf 126450682773515) (lf 10805780629) (lf 10805780629)) (node (lf 2039991) (lf 8412580083304722071596) (lf 2039991) (lf 2039991)) (node (lf 1117015867454554264) (lf 1144039658134208584) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178765) (lf 7305586270103599759372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 7010483408616565243930) (lf 4630683653)) (node (lf 106113677910169) (lf 7527046284777389129752) (lf 106113677910169) (lf 106113677910169)) (node (lf 55530505150469) (lf 9150503893848021368884) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139018789) (lf 134700107366420) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 702645114081869848) (lf 999906876395864132) (lf 647199)) (node (lf 11879637157) (lf 9150666008041444212760) (lf 11879637157) (lf 11879637157)) (node (lf 13758980237) (lf 918839882200645690) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 864790093561856052) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 8412670146501176623132) (lf 16174686383) (lf 16174686383)) (node (lf 121510599237781) (lf 8265096213702441074752) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 8781397851398063046664) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194837147) (lf 1080969473014235200) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834533905444192282) (lf 8412634126500250615852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305051) (lf 8486511196778003169364) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 765688909446594572) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3440993) (lf 7969849211738563002400) (lf 319495)) (node (lf 2617548835) (lf 9150395792063801491480) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 8486529193584326639668) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 1103492970118201376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 981868290710913048) (lf 1695919) (lf 1695919)) (node (lf 783720904639398026) (lf 8264952078723155656732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 136347495497786) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 7231790284410349322248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84022336846697872777953286) (lf 1035926877187244043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 14967005335) (lf 9371981922920320254016) (lf 14967005335) (lf 14967005335)) (node (lf 69826438225983) (lf 7453367386077380771848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682651) (lf 1026932874555457612) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216705591) (lf 9371981911925203976236) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 9150666047623862812768) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309861) (lf 7305586274501646270484) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7305793440084505690132) (lf 286739)) (node (lf 4228112407) (lf 1035953267949748324) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 1080962874132086836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818520) (lf 1103492968507588616) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 352267) (lf 3457393) (lf 7969876236634862157862) (lf 352267)) (node (lf 11611185315) (lf 8412580072309605793816) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098123534404) (lf 7527136373262611120182) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454227529) (lf 1103500667370799146) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812111379) (lf 1008892087498440732) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 1116978477548388380) (lf 4228259887) (lf 4228259887)) (node (lf 131955221430416) (lf 1144037459110920250) (lf 131955221430416) (lf 131955221430416)) (node (lf 1666396739890462770) (lf 7010456377123196321800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233353) (lf 105557411708935) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388631) (lf 954857684640153644) (lf 12282388631) (lf 12282388631)) (node (lf 53332287234073) (lf 1026940568519524424) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3457353) (lf 7305658333195195957270) (lf 1597587)) (node (lf 18143888220177) (lf 702645109585575960) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235342531) (lf 1008905279020531764) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1103503963892465676) (lf 6913024035) (lf 6913024035))) (node (node (lf 112710479093893) (lf 3219847) (lf 7305793463174249873470) (lf 112710479093893)) (node (lf 56628540137507) (lf 8855392002071987912728) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 8486457137089800208438) (lf 14698504387) (lf 14698504387)) (node (lf 129757540335786) (lf 1103500669249847366) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46732801155093) (lf 1026915279751708683) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 1026906483658915868) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1035933474257174592) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7453223270889304653832) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 136348770959418) (lf 10805780617) (lf 10805780617)) (node (lf 2039989) (lf 9371810775139363586092) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275530) (lf 1117024657037197384) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 7969876230037792391194) (lf 11074084997)) (node (lf 106113677893785) (lf 9150359763266782461976) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377247941) (lf 8486457135990288580660) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 1103490770423824406) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187975) (lf 810731499300257803) (lf 8191327255104513048646) (lf 1187975)) (node (lf 1368201) (lf 774704902646890524) (lf 1368201) (lf 1368201)) (node (lf 13758931085) (lf 1026926274868150330) (lf 13758931085) (lf 13758931085)) (node (lf 13503584177088541540398) (lf 7010393326728413020168) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117108525670533) (lf 98960878764043) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686381) (lf 9371900838335818137628) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 9371900858127027437632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 116557561364552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483357) (lf 9371864818334892130348) (lf 483357) (lf 483357)) (node (lf 15101305045) (lf 8486529211176512684116) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 7305793435686459179020) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3539297) (lf 8191237162221244547104) (lf 1368199)) (node (lf 6644097059) (lf 819738699897421848) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106405347334) (lf 8855473082258443518004) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 1103512761327796256) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 1080947482513244184) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 9150395794262824747036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 1008918473160097850) (lf 1958095) (lf 1958095)) (node (lf 17114718415) (lf 8191020976244990836744) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632915856606773254) (lf 1116991672695062580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 8043591158634331406380) (lf 12282388627) (lf 12282388627)) (node (lf 16577716375) (lf 954875276826345544) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884026638398) (lf 8781532959386884407304) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506840682645) (lf 1008922873824018516) (lf 121506840682645) (lf 121506840682645)) (node (lf 96114251527134608588390430) (lf 819754093060210740) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 9371981942711529554020) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 5903651739295679725588) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 8191246162823429537812) (lf 1106053)) (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 12953460897) (lf 7527136372163099492404) (lf 12953460897) (lf 12953460897)) (node (lf 15101321433) (lf 1103512759717183496) (lf 15101321433) (lf 15101321433))) (node (node (lf 1400971) (lf 3391859) (lf 891803992664358950) (lf 1400971)) (node (lf 125906229436579) (lf 918817891968155672) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 8412580088802280210486) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1103500667773452336) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403094675) (lf 1035913685262712860) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 7822284264148849655836) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1144039658134208570) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6125039683181291503624) (lf 2007219) (lf 2007219))) (node (node (lf 119307280507029) (lf 9328721978) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 1035922479140782124) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1026943867054456904) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3260747) (lf 882787997316579350) (lf 872488965)) (node (lf 53328528744465) (lf 8486204919017992585240) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 1116991671688036404) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 891817186803892286) (lf 7526974222789667537028)) (node (lf 10847144912193109417990) (lf 8412724187497681911832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 182524098199620) (lf 9371954895824997842998) (lf 182524098199620) (lf 182524098199620)) (node (lf 1941709) (lf 134703731245130) (lf 1941709) (lf 1941709))) (node (node (lf 83418980732527781374738436) (lf 1080958476085461003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 1144000075715379228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 7822338327135587500096) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969714099905612644488) (lf 105562176553024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2039961) (lf 1008900880974020652) (lf 2039961) (lf 2039961)) (node (lf 122610245066955) (lf 8855392030659290234956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7305631306099873546252) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 738678306798600224) (lf 13221601413)) (node (lf 123708011454621) (lf 7084360455804573614104) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964839618) (lf 8412697181293080428596) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099008066820014244) (lf 1103512760656707606) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302667) (lf 864774700399067160) (lf 972888577166475338) (lf 1302667)) (node (lf 1450121) (lf 8855211860285916020764) (lf 1450121) (lf 1450121)) (node (lf 130305886822541) (lf 1144019866924613690) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 7969624018563054534664) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822122132367603810436) (lf 954862086109429812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174817457) (lf 9371954881531346681884) (lf 16174817457) (lf 16174817457)) (node (lf 14967054547) (lf 8486511185782886891584) (lf 14967054547) (lf 14967054547)) (node (lf 206716307046488) (lf 7453277314084833198088) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1286173) (lf 125351037042699) (lf 1286173) (lf 1286173)) (node (lf 434221) (lf 8855392013067104190508) (lf 434221) (lf 434221)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7969885229540465754124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 972865487422292000) (lf 40133852274697)) (node (lf 15235063971) (lf 83567716024344) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 9372026952319524274228) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846502) (lf 1103490771363348516) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 810733698323546119) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 819740898920677404) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1008922871206674490) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 1144013269854748683) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 8855247897879028072492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621060246) (lf 1035940071326974024) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140204243271902) (lf 891787499989942280) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990879889489084564) (lf 1117009264881107028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200686117023) (lf 8412535051706494795828) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862863) (lf 9150666050922397696102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 7305604288900155785236) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 7305631310497920057364) (lf 155653)) (node (lf 2214846491) (lf 1035947767908483083) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287656606) (lf 98960878813236) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612367) (lf 1103472077786349576) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9740205143287027277830) (lf 3244399) (lf 792723701350400036) (lf 9740205143287027277830)) (node (lf 15235113123) (lf 1026904284635545624) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 954863182198292534) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1103489671985922086) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715081) (lf 85765799510023) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 85766739279900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079631) (lf 1144030862041055290) (lf 16175079631) (lf 16175079631)) (node (lf 16175177905) (lf 7969669054559328321544) (lf 16175177905) (lf 16175177905))) (node (node (lf 48929945346069) (lf 1008906381149601846) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1008922871206674504) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 972852293282758664) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3162439) (lf 7010456384819777716246) (lf 1204359)) (node (lf 14966579355) (lf 1117024658312331376) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8486367063997741006900) (lf 5033746499) (lf 5033746499)) (node (lf 15101304993) (lf 1103473177566429196) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 882798992432857130) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 1080947480969412632) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 918834384642572342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 134702925938750) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 810742494416699403) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8855301932278463594524) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1144046255204073530) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7453205256490795139080) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507017) (lf 123154631229498) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953510041) (lf 7527136367765052981292) (lf 12953510041) (lf 12953510041)) (node (lf 136904298930389) (lf 1035953265466703944) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 666609717644263436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 999881587628425238) (lf 2483134469)) (node (lf 88521357631641) (lf 774702702684110872) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505183301) (lf 8412634130898297126964) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 1103489670777962516) (lf 1859747) (lf 1859747))) (node (node (lf 647185) (lf 116557292929035) (lf 909834883848290372) (lf 647185)) (node (lf 15503646887) (lf 8855464059666025971736) (lf 15503646887) (lf 15503646887)) (node (lf 13758980293) (lf 9372026953419035902006) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 134706147213416) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 819754091852234763) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 9150503880653881835548) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 8855355995265201438784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040055) (lf 7969741112153366380552) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 1026926277485690944) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 1144008871808401452) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253801626) (lf 9371972922318135263308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 738667311682322444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3342687) (lf 7305703374689027883040) (lf 1105927)) (node (lf 8265006124671624773776) (lf 8412526029114077249560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964839556) (lf 8855446060660679245876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 65428391780423) (lf 1103473178908606496) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695879) (lf 954846692946640920) (lf 1695879) (lf 1695879)) (node (lf 10994520702000933650442) (lf 810733699665920028) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 125351037042746) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 5903624711100845686792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1026919677798285323) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 9372062967922403770396) (lf 3691421747) (lf 3691421747)) (node (lf 16577667271) (lf 9150611986836148224064) (lf 16577667271) (lf 16577667271)) (node (lf 1941725) (lf 8191210127429340741640) (lf 1941725) (lf 1941725))) (node (node (lf 2214830101) (lf 136348770959432) (lf 2214830101) (lf 2214830101)) (node (lf 35738356244535) (lf 8855464070661142249516) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 8855473103149164445786) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 5682272796012252938260) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 7231979442191768993812) (lf 155659)) (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1008905279020417076) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 1103486371437723656) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1138699) (lf 3375473) (lf 7305766428382346068006) (lf 1138699)) (node (lf 10773132750418740527108) (lf 7822284261949826400280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1116992771199549494) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 1103512761730449446) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1450129) (lf 85771235688476) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 1008892084880883740) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 1035951066443415610) (lf 16175079569) (lf 16175079569)) (node (lf 811091) (lf 6125012661583527231496) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 1035927979182309430) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 864785690750566444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 1117009263874179144) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3293511) (lf 7969714098252183502870) (lf 1335435)) (node (lf 8191210140627843104918) (lf 6715317487938654404632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 918833285130944564) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103490769752735756) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3506553) (lf 7969885249331675054128) (lf 112710479126669)) (node (lf 125906229436549) (lf 8265096191712208519192) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698520779) (lf 1026920777310076982) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 1103503967650562116) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1220629) (lf 864785695783780396) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 954848888547246108) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 981890277923422272) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 7010501413119470108680) (lf 2007269) (lf 2007269))) (node (node (lf 10268876937) (lf 126453166161978) (lf 10268876937) (lf 10268876937)) (node (lf 1581237) (lf 8486367059599694495788) (lf 1581237) (lf 1581237)) (node (lf 1794139) (lf 1080990361923141704) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 6125012663782550487052) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 7305631313796454940698) (lf 4630814725)) (node (lf 123705863954585) (lf 7822194189957278826520) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 9371864822732938641460) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 1103473178237517846) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647215) (lf 774702708119928856) (lf 1071964470836527172) (lf 647215)) (node (lf 1368229) (lf 6641602571436743295004) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 954868679756480570) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 5903588682303826657288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 864790088797028363) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607919) (lf 8486457122796149047324) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 8486457142587358347328) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 7010528434717234380808) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 1116998270033264704) (lf 120407060603027) (lf 120407060603027)) (node (lf 532539) (lf 8486421102795223040044) (lf 532539) (lf 532539)) (node (lf 14832853205) (lf 8855446078252865290324) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7010555458514021908492) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3473761) (lf 855771897110446112) (lf 581639)) (node (lf 2885984291) (lf 9371756720948718764056) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 8855464075059188760628) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 1103500666699710496) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 1008889888475185176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8412526031313100505116) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 139646433034298) (lf 1695947) (lf 1695947)) (node (lf 17114718439) (lf 7305577260705321746440) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256524826167014998022) (lf 1035926879670681652) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 810742495758942252) (lf 12148170915) (lf 12148170915)) (node (lf 14161600663) (lf 9150666030031676768320) (lf 14161600663) (lf 14161600663)) (node (lf 1720444884563640414) (lf 7969876220142187741192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86322065875085) (lf 1035940071326973963) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 9150666019036560490540) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 9372063005305799114848) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 7969876226739257507860) (lf 548883)) (node (lf 6375596055) (lf 1080989262411497483) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1116991671687921716) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315872) (lf 1103500665089097736) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 614411) (lf 3482023) (lf 882796793409601574) (lf 614411)) (node (lf 12148056227) (lf 8486367048604578218008) (lf 12148056227) (lf 12148056227)) (node (lf 99135754527523827993837576) (lf 7822284278442500816950) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500738633) (lf 134701583761450) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 1008892087766876188) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 1144000075715264540) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069697327248) (lf 1035953265466703930) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2023669) (lf 7305604282303086018568) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421438472) (lf 105557411708939) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292327) (lf 981879282807029804) (lf 12819292327) (lf 12819292327)) (node (lf 66526963769369) (lf 1035947767908483144) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3490121) (lf 8191210135125922136086) (lf 1597603)) (node (lf 35736342732825) (lf 7822122132363240767512) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1026919677798449204) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 134699570495500) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 3416479) (lf 7969876249829001691198) (lf 112711552835717)) (node (lf 10846928735012479320070) (lf 9150539907251877609496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 9150539923744552026166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 1103503967784779846) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46732801187861) (lf 1026915282369413164) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1035913683047874588) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1080969471201968192) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 8191093033839028895752) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394313) (lf 139646432919559) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581209) (lf 918828887084433452) (lf 1581209) (lf 1581209)) (node (lf 1558297154224275482) (lf 1144046255204073544) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 6272613637970259607564) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 882790196339834906) (lf 13221568645)) (node (lf 123705863938201) (lf 9371720692151699734552) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 8855392017465150701620) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 1103500666028621846) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302673) (lf 810731505138958360) (lf 972886378143219782) (lf 1302673)) (node (lf 1450149) (lf 7527046286976412385308) (lf 1450149) (lf 1450149)) (node (lf 14832738445) (lf 1035933474257109050) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143398363182) (lf 7231754255613330292744) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136348821) (lf 98965375221812) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 8486484144393913319452) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 8265123235300205346880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264484952) (lf 8191120055436793167880) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 981871590655615114) (lf 119856096297032) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532533) (lf 8265096202707324796972) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 8855464092651374805076) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7969876222341210996748) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3375461) (lf 882793494874718240) (lf 1630343)) (node (lf 11208532131) (lf 7822239225953552613400) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 9150620987438333214772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1103475378200330276) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 3288703013) (lf 9371756723147742019612) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 1080976068271767610) (lf 13893198023) (lf 13893198023)) (node (lf 17114718383) (lf 666607518621007880) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671562903) (lf 1116991671687872523) (lf 10671562903) (lf 10671562903)) (node (lf 819754100241744018) (lf 8264952087519248678956) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577519767) (lf 981896874993221704) (lf 16577519767) (lf 16577519767)) (node (lf 140204310388959) (lf 7453376393276635529224) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682637) (lf 1026937272333533268) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251522628260181950494) (lf 7527091336166825705524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321423) (lf 9150666049822886068324) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 6125012668180596998164) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 891794097059708948) (lf 1138821)) (node (lf 12819112095) (lf 1144039658134208523) (lf 12819112095) (lf 12819112095)) (node (lf 106115624206496) (lf 7822284277342989189172) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 1103463281961631756) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 3424627) (lf 972868785957175334) (lf 1663115)) (node (lf 12148121765) (lf 954846689523990552) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 8486367065097252634678) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960227) (lf 1103503966308384816) (lf 16040960227) (lf 16040960227))) (node (node (lf 12013707411) (lf 1035913683047514123) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 8043645193033766928412) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1080990361923141690) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 112155286781963) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 1080958476085575724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1035951066443415624) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 7305577262904345001996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 7969885235038023893014) (lf 1409359877)) (node (lf 53330676293657) (lf 8855139800492854706200) (lf 53330676293657) (lf 53330676293657)) (node (lf 42336097181763) (lf 1144013269854912564) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892579) (lf 1103473178103300116) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 972881980096708670) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 8486511163792654336024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 8486529194683838267446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941677) (lf 1103503968992739416) (lf 1941677) (lf 1941677))) (node (node (lf 86321931657363) (lf 1080958477897957420) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678124) (lf 7822338307344378200092) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531272257522516036) (lf 8043699256020504772672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 7010510420318724866056) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 105562444988480) (lf 1269787) (lf 1269787)) (node (lf 1116998272919437464) (lf 1026915279751938092) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245066907) (lf 9150539935839179931724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7453205258689818394636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 7305658338692754096160) (lf 11074183301)) (node (lf 123708011454617) (lf 810731500642664472) (lf 123708011454617) (lf 123708011454617)) (node (lf 954875284410613892) (lf 8855419039062914973748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1103469879971020826) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 864774700667502616) (lf 999917871512141912) (lf 1433739)) (node (lf 96768164659336) (lf 9150359765465805717532) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854107422429315212) (lf 112155286896698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 8190984947447971807240) (lf 17114734831) (lf 17114734831))) (node (node (lf 7822230220957885309074) (lf 954862082686615563) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686353) (lf 9150611967044938924060) (lf 16174686353) (lf 16174686353)) (node (lf 14564352199) (lf 8855446067257749012544) (lf 14564352199) (lf 14564352199)) (node (lf 16712130777) (lf 7231979435594699227144) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888236565) (lf 125353654517832) (lf 18143888236565) (lf 18143888236565)) (node (lf 434205) (lf 9150539918246993887276) (lf 434205) (lf 434205)) (node (lf 14832738461) (lf 9150666041026793046100) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 891789699013197836) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 999887085186564128) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 918817891968040984) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 9372062981116543303732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 1103500666968145956) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731940489) (lf 810733703893778460) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 7822239228152575868956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1026937269984591930) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913457) (lf 6272568599774962565128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 100059450884107) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170917) (lf 9150395803058917769260) (lf 12148170917) (lf 12148170917)) (node (lf 1108004269683425430) (lf 1080976068271767624) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140204243271870) (lf 8781541966586139164680) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 990879889489084556) (lf 1117009265149542484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200551833775) (lf 8486322028001467220020) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 1103458883646619656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 6125039689778361270292) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 7453205263087864905748) (lf 286725)) (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287591070) (lf 918833285130829876) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 1103473177297993736) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10268778629) (lf 3285391) (lf 855774096133701668) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 1116976278525132824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1008906378532044854) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 1103490771497566246) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187977) (lf 85765799510027) (lf 1187977) (lf 1187977)) (node (lf 1062946280693907596) (lf 918820090991296540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079629) (lf 1026940568519524410) (lf 16175079629) (lf 16175079629)) (node (lf 132507124990128) (lf 8191029983444245594120) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143619768329) (lf 1026920777309929483) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 7527091331768779194412) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1026937269984591944) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 999873891047030792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3211591) (lf 8191048005539336503318) (lf 1335431)) (node (lf 12819095703) (lf 1144050654123114616) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8855301945472603127860) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 1103475376589717516) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 855780693203468336) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 1116976278525247512) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 954863182198407222) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 1103490773510832196) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 810742500255236140) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1144050653250650170) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7969714090555602108424) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 125351036928011) (lf 14563877015) (lf 14563877015)) (node (lf 16711688375) (lf 7822284272944942678060) (lf 16711688375) (lf 16711688375)) (node (lf 123709622493337) (lf 1080989262411497544) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 6125039693076896153626) (lf 4630618117)) (node (lf 106113677910173) (lf 7084324427007554584600) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 8486421107193269551156) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1103490770289606676) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 126452897726475) (lf 8191327254005001420868) (lf 253963)) (node (lf 127005875298467) (lf 9150611964845915668504) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738507) (lf 9372062982216054931510) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657349) (lf 98959939239947) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849709) (lf 9371864809538799108124) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 9150503900445091135552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 8191102041038283653128) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897410068490) (lf 1035933476472012864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 8855473095452583051340) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 7305658327697637818380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3375457) (lf 792721502327144480) (lf 73735)) (node (lf 8265006124671624741008) (lf 8486313005409049673752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1103489671583268896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 954846689523597323) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 7527082315773431414812) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 126450682888250) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 6124985639985762959368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238247673875) (lf 1026919680415924276) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 14564253847) (lf 9371972915721065496640) (lf 14564253847) (lf 14564253847)) (node (lf 16376496348) (lf 855758702970912776) (lf 16376496348) (lf 16376496348))) (node (node (lf 88521223397525) (lf 954875280248963148) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956091) (lf 9150611975841031946284) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 9150612004428334268512) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 6272568606372032331796) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 7969849205141493235732) (lf 286731)) (node (lf 4228112411) (lf 1144037459715145824) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 1026919677798334516) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3408241) (lf 855775195645329446) (lf 106507)) (node (lf 10773348923200854310916) (lf 8043645190834743672856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1144014369366425654) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1103478677137915946) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 954848891969896476) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 1026906483658801180) (lf 3288719403) (lf 3288719403)) (node (lf 131956429406412) (lf 1080987063388209210) (lf 131956429406412) (lf 131956429406412)) (node (lf 811059) (lf 6272586614173472079880) (lf 811059) (lf 811059))) (node (node (lf 48930482233365) (lf 1116992772206690358) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819292339) (lf 94562832302124) (lf 12819292339) (lf 12819292339)) (node (lf 66526426865689) (lf 1144030862041055304) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8191075027137100775446) (lf 1597579)) (node (lf 1318945) (lf 702645108646051864) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 954862082686779444) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 1103492968776024076) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3539321) (lf 891809490222497840) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 8412670144302153367576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 1116992771199664182) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248810) (lf 134703328591940) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 29139004497941) (lf 94562832187403) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 981870486714122268) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1008911876090298432) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 7231862342004387381256) (lf 2007253) (lf 2007253))) (node (node (lf 119307280490633) (lf 131950724382778) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953493657) (lf 8855301941074556616748) (lf 12953493657) (lf 12953493657)) (node (lf 52232909905947) (lf 1117019159478976584) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 123708011454623) (lf 8264916047727113371672) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 8265096207105371308084) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 1103478675795738646) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81605370723245044590002182) (lf 810731499300257799) (lf 7969903275824812474438) (lf 81605370723245044590002182)) (node (lf 11208532105) (lf 774704901707366428) (lf 11208532105) (lf 11208532105)) (node (lf 14832738501) (lf 981890277923356730) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574799) (lf 6124949611188743929864) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136316053) (lf 864790093830291508) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 8855392004271011168284) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 8855392024062220468288) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 112159246352456) (lf 120407194820755) (lf 120407194820755)) (node (lf 483381) (lf 8855355984270085161004) (lf 483381) (lf 483381)) (node (lf 14832853197) (lf 9150593983432754987092) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 792710507210866700) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3490145) (lf 7305793446681575456800) (lf 1122439)) (node (lf 2886000675) (lf 819738698957897752) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 9150611980239078457396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 1103503965234642976) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 1026904286984699928) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 8486313007608072929308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 954875276826345530) (lf 1695943) (lf 1695943)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 1080962874132037643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 16577716423) (lf 9372026958916594040896) (lf 16577716423) (lf 16577716423)) (node (lf 1720444884563640382) (lf 8191237149027105013768) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230797) (lf 1080976069815566412) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216672799) (lf 819754092120686644) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 8855473108646722584676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 8191029990041315360788) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 882786897804951572) (lf 548899)) (node (lf 6375858207) (lf 1080989264223535204) (lf 6375858207) (lf 6375858207)) (node (lf 12953575585) (lf 1144013269854797876) (lf 12953575585) (lf 12953575585)) (node (lf 193520556769312) (lf 1103503963624030216) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1155211) (lf 3506545) (lf 7969885243834116915238) (lf 1155211)) (node (lf 15369281699) (lf 9150449835259330035736) (lf 15369281699) (lf 15369281699)) (node (lf 12101532535098123534344) (lf 8043645207327418089526) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 1103489672657010736) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570224147) (lf 1026906486007955484) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 864776895194464284) (lf 3154468903) (lf 3154468903)) (node (lf 131956429406352) (lf 1080989262411497530) (lf 131956429406352) (lf 131956429406352)) (node (lf 2007267) (lf 7453178234893030866952) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 105562444922938) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292311) (lf 1008900880973905964) (lf 12819292311) (lf 12819292311)) (node (lf 66526426767385) (lf 1080983764853276744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 1035926877187407924) (lf 15235375299) (lf 15235375299)) (node (lf 1876195) (lf 1103464382010146836) (lf 1876195) (lf 1876195))) (node (node (lf 112711552966797) (lf 3359103) (lf 882809987549134910) (lf 112711552966797)) (node (lf 10847144907794593103878) (lf 9371900836136794882072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 9371900852629469298742) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 134703462809670) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122309) (lf 1035922479140667403) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 1080949679992668188) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1116998268757803072) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 738665112659066888) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942553) (lf 139646432919563) (lf 14563942553) (lf 14563942553)) (node (lf 2040001) (lf 954857684640268332) (lf 2040001) (lf 2040001)) (node (lf 1558295504352788506) (lf 1144050653250650184) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 6493974566855176880140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 972862188887408666) (lf 10000375941)) (node (lf 106113677893777) (lf 6715425574329711493144) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 9150539922645040398388) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1103503964563554326) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 819738704125280280) (lf 999907975907491910) (lf 1433745)) (node (lf 11879620745) (lf 7822194192156302082076) (lf 11879620745) (lf 11879620745)) (node (lf 15906480269) (lf 1080969471201902650) (lf 15906480269) (lf 15906480269)) (node (lf 110621361578709332299202606) (lf 7305541231908302716936) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283269) (lf 918833285130780683) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 8412724189696705167388) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 9150566950839874437184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 7231916385199915925512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981870491076804746) (lf 123154362794056) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532525) (lf 8412670155297269645356) (lf 532525) (lf 532525)) (node (lf 15101304989) (lf 9150611997831264501844) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 882782499758440460) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3391845) (lf 7969885240535582031904) (lf 1122313)) (node (lf 11476967587) (lf 9371765728147973521432) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 9371981916323250487348) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 1103478676735262756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731785) (lf 1143997877296545816) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 819740897981153308) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1117004865827602490) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 5682272789415183171592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282175639) (lf 1116991672963498036) (lf 12282175639) (lf 12282175639)) (node (lf 1482805) (lf 8412526040109193527340) (lf 1482805) (lf 1482805)) (node (lf 1108007568621060294) (lf 1008918473160097864) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 140204310388927) (lf 7969885227341442498568) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572181645) (lf 1035944471588290644) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117047) (lf 7822239241346715402292) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114603743) (lf 9372026978707803340900) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 6272586620770541846548) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 972858890352525332) (lf 1204357)) (node (lf 14966595743) (lf 1080990363735162982) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8043645206227906461748) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 1103466580496564236) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 3506547) (lf 999890383721447462) (lf 1155085)) (node (lf 11611185285) (lf 1008889885857742872) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 8855301946572114755638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960203) (lf 134701986414640) (lf 16040960203) (lf 16040960203))) (node (node (lf 14161191059) (lf 1080949681804935196) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8265006121918684200988) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 1117019159478976570) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 7010483398720960593928) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 116553870163979) (lf 10805780631) (lf 10805780631)) (node (lf 12953510069) (lf 1116987273641410604) (lf 12953510069) (lf 12953510069)) (node (lf 16711950553) (lf 1080987063388209224) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 8191246163922941165590) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 9150287705672744402968) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734143692867) (lf 7822338320538517733428) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7969885260326791331908) (lf 7527046286980976582794)) (node (lf 12282290339) (lf 8855446045267516456984) (lf 12282290339) (lf 12282290339)) (node (lf 182524098199564) (lf 9150611981338590085174) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177957) (lf 134704670769240) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235091) (lf 1116987274648551468) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 8043699236229295472668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522515988) (lf 8265060184905422045248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 954868683179196480) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 1035922479140896812) (lf 4228341787) (lf 4228341787)) (node (lf 122610245001371) (lf 9371927886321861476428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 8191075021639542636556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 7969741125347505913888) (lf 13221666949)) (node (lf 7084274890716363292816) (lf 7527082313574408159256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026932878448541828) (lf 9150566944242804670516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616135) (lf 1103489671180615706) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 83571943997464) (lf 1071978764487688286) (lf 1695883)) (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 116553870278714) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 630578721601978376) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822230218758660702340) (lf 954862086377865268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607889) (lf 9371981903129110954012) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967054535) (lf 9150593972437638709312) (lf 14967054535) (lf 14967054535)) (node (lf 136905708437720) (lf 7305766411889671651336) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236557) (lf 126452897726536) (lf 18143888236557) (lf 18143888236557)) (node (lf 368669) (lf 9371900847131911159852) (lf 368669) (lf 368669)) (node (lf 1826911) (lf 9372026969911710318676) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 909804097522712588) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 1071944679627227168) (lf 79791760533807327459983364)) (node (lf 12013854883) (lf 954846689523875864) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 864791188308705334) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 1103503965503078436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715085) (lf 810733698323546123) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 9150404801462079504412) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1035944469373550650) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713640) (lf 7231799291609604079624) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1253401) (lf 100064886734902) (lf 1253401) (lf 1253401)) (node (lf 12148170901) (lf 9371756731943835041836) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568620961942) (lf 1117004865827602504) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140204243140798) (lf 7969903241739952013320) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990878240020267148) (lf 1144030862041055239) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200551833759) (lf 9150404814656219037748) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 1103463281693196296) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 6272613642368306118676) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p35707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e012803308f949063138516a47f087c30e8260a47b042c28b523b8c1a48e629585c6a46f1af418352358dba1e028b5c10b0a2520768d187f190c620721fac31d041e0f1c8b583f50fe2228440d483f903e20fa3eac8b10fa91fd604780f505ee0114051479180321e443fa5233822206040b5523181320894912522f8066007c230522d843603b23dbc7b705c9440602a9100856f01ac15b522b87a22c0a3ddc105011701bc04540cf8f76033a914c10d244f13bc0765225821a45ca8d8d1b1014d488e57b83e9160548861a580eca43f024c3c6521d904a1e7a90dc7d7104d474e8e98242a43310942525197a32e033a90bc31722d548560868828a427209c41cc8b3107120a604d832301d91ed603380cf0f6a22c43cf8081000e45b23dcc0cf0f6a1ee445888a10f3e20a403f800908d94846039832501d9482610780912411483e14683d50675483608680eca4170e1c8be5209822a481e1c3878ca40b0e1420552038076029a900c0f909c247da8ffc0f909ce198c8fb47bf8f7e033a8fec76b0bd547ee06787b511621e7c04051f980ce061c0b651f7891246b603391aca3eb0e143c651d5830e47528f9c7b5019d47c61ad841ca2db45b415b489b916a226c38951ed80ce47b28f7c7a3100902160338084a3db00fc03e51eb830e03dc188917ca3d3019c8b351e780ce0104247807ea3cb10441a0517d80ce468c43187f5056a004c003917ca347019c3d387cf2345465e8cb82baa3c7019c0c381708fff218c3ff51e184ee0c1a8efc119238d20be40f882ea36346c40675187878e033c8c381c0a3bb46f411f51db8f461eba8ecc11502d50b861e382e0a3af024c1704817916a205a8eac06701ee081c11f816b23a746643f151d18ffe218c3d9479190c61e428afc51d0b1e457a3ccc799109d473e28c8614a25b1cd43ab4853916a214a453c8a9114d1ef63de80ce909722d442547f98ff244b419d51cd84b610728abc223081522de45c88b722ad472e27980eca39313fc30647ed81fa1fb28e3c071044e0e5c0be47b7819e1edc3fd51c591621fe28e1c61b0af9470611580eca37f22843f851bd8fc61e8e45087a2a36b01ac8da51bb830e08fa3c6c0690f1946e6085862704cd1f2e074840a8f1b033c3dc878d0f9605ca8dbc7fb233a0cfa8dac03d00f91eb645987aca2ef1c4c8bb8874a36722cc3fd5197a32e1fc28d3c06b234d46c63da88b10f55464e07a82f7067d1fb604b804f01711e4e027805103fd1e1e3f687f50f0e1e4c3cf882d232546be3dc80cea35b033c3da87b90f0e1e343cf88292327464c04051ab914220a28d4c7f510c620b28d3c26f056d46962128474835301440d451a380fa00140b551a181460cec8cfc7ad233b22cc401519b813a13b40765195a32a033a8ccc8a10f95465e45087b8a32b1eec892816a90131e4c4045193801211ba3e3c8b10f8d460e0349182a32301a401f80f7030e459e03e80cf22ce1e7a3edc8870fb5463e1ca840aa2f345e43f6518d841a05aa8c5c8b10fd91f5e45987d6904b22c44125189819e461e3eb87b791661eda8c2c0fb047e033c8b387de83ab02640ea5183822a460606787b90f1a1f2c0b6517f823205f23e6c7cd110e1fca8bec16b00fa45ee3e3917991621e7a3e1c8b30f8545de45c8898a2eb03ec8b4517389e203b28b8c397081545be3c987f4a2db1fd406787930f79076604c81d8a2d709bc15a41d9824207628b4c33b019e20048b3c8b10f69459606a916381ae102a449c54d02bd1e5e3cb8892911b22343b74795914e1e5444886fea2c303f404550e98e6a1dbc8748754a26f178430950ed81320762202c73521d9100e20280e708052056371877c8f37164434b913685031e6c40a427f84fe0a04394515f8a7e457642787590f331e64456515ba29a1e763ce88b6a26b44d43ac51598e6e1a3c3aa51578e6a1dc2405c8b510151e763ce88a30eb145565d583cd1731454e45b879d10ce184a3afc72b0ebd454639a8758a29f09ec01b514d8e7a1dc2407c8b9101d452e3099149909622d443451478e5e148c2ce85db0296154a8a2c5cf0ecd227644e8712a2871d043be4851917221428a0c5b50e262154454889ca27f10741af834d01d944f638b90f6a2770cb417551398eda223637f88b71172223289bc755226b184c28cc8a7115221aa287c50f01b21462899c01f00661172898c5710ad204aa888c42f222144be19f87ed225b22c4400512b81aa036430687490af944a603a874d08f906a603781050352022a893c82b224b221c3e6512381be039401b427b84f209ec39445798e9a15e403a84f508f944863a2875ea23f06dc2d5511d820a086c0ce825ea23713fc07651198e3a1c8c2bd485b820a01bc0da808a84d322c442d426384d2035413151178d921d9a88ac61f222713c428b5111813a13d425a457f8afe1c7c2bc510f8c4a1d9a886c6190ecd43fe04e842921fd442e277910980ea109c23e510789de145a882c21f0c3e13c4306510380de13bc23e510180de041c04550ff898a13b425a50fd8e7216543ac50fb8d9243e638c90f78bba1d9a87ac27d05d543ce4528877916a21da878c5d50ecd43be33a90e0a1db1d5c875c76f21d3228c873c8b9116d439639c8758964b2c941e683d916212c9659283d319ad438e2938529006d438613e832b0591) (ReplayFast.packedGroup 6 0x42c96550358422083c81a53218f5a209a98fc42509124c76237921da43a020298dc21f021645ca893c069113a449c0b953198f8e1eaa98bc1e301450fc6189841107e14c5602080f9091e0202989c63d0d594c462eb8200a61f487403f404f809e02ea2ffc5ff0a561702986c22102420742985c6c909b94c2609381d0a60f084c1c3816aa60b14ac2e585ed0b81079e08d821903ce0742956c6b925594c0e0e881d5025217028dbc2ef04da46da980c0eb0a254bfe3108766a5fb1c0c28b52498c8a492297dc66b0ce21ca297cc5d925ef1cbc3b352f58bb61d9a979c74b0ef54bc621984310e51461e0498319230d1ede0498319078e1eda8bcd179056d47661c391d90f9a0ad2977c42b08b907d60fa8766a5db13bc23e48818a46154242ac88110aa16ca975c6e90ef54ba613591ed22f20ad2973c071044e03b2972c7490bee1dfa971c22902f94b860cf825ea5bf1aec35952dd8de61dea96dc41508014b6631b8652a5af1adc96ac6dd0d6148b6038922ca5a712dc05252d18e0a1d9a967c0f1007601f2966c0eb0a214b2e30f8264a59308ac20052c789aa1d9a962c6c10ecd4b0e3618308a5830c9c1159224a57f1b0487b511b8456446a95ec6f9257718f435952b98dbe03b295bc06108b94946113807124a14ad632e847c8fc3090405287ad0fc14ace2158460a54713fc95152b1870a0aea957c3110cc21bf436a511b866a446a956c6370d654aae3e287aea55318f433f52a78f9a0aea952c6b70d6546f68de8240a5471de494a51d185e647427efc5d90aa53f667ec86631fbd4a860b6912500314a7e2778510a4d749ac3cf529d884e117294dc03508bd4a662488084a52f1cac3b3512f8622198437e912f056d4a5619a86f8a52700c415752918a7604ea943c3b508111f0694387c0a5034a04200528f8d6618dc32282aea51b1de4205528b8bb21d9a884c4fd22114a263cf92878f8e05b2942c7310e560ef2029c05301154a0e20184010e924a0619a877aa4ff1d243bd527d8d7a0c1293dc33524f313f407651b7861e46dc1715277a24a05b293ac6bb0ecd49ce106816ca4e31de419a84088f631f1c8c6423f822a08143d787b123321f940b5823f070a49be2068400a4db1e8c03e526b8f8e2222934c10309a602f2933c42708c1499608180b8a3a3011413680a323a20b8a931d19902d91fe604982ef04da1fe2930d17b00f9497e2ea8264885710b421587288603016418084db0179497603e917b231948ce10e826724531004201833524331d242fb877aa413057c2ed81fca40703d402282f7234148060858510a23b03d4188804504d60bdc15a87ef23161eb440080a30676076c206911ca3ff1fcc8928172a3fb061c8c651f3879e04e28f5c6fb2481479615d91b1a35211ba8d2c11502e51fe618787f8a343023c8d05197811e46c28b6c06b22d946460359196a243014404548b9812a480245ac31123fd1e1e03687869167081c8c845798af215ea1fac06b07e90b8604982e091630c4c8f248a9812a4862450c4eb23f9227e18e9208913b138c8d248998e56448244ac2072465222e03a92289113081c8fc4887840e47aa441c08f24050206033808080fb019c03e408380ce020a03fc06700fd070604881c0856b01ac15a40a7811e029a171c09305c5070e04881c2838f02440e3447180da11c2237c06d08dd028e04780a289430254250446d80da11b223ac06d08e911ce0368472838b02440e242b980d60ae215ec06b05790aee03582ba82e701a40b9416d80d205b20b7c06902dd05c6034817082d701a40b5449f812a127a251c0950945029604780a485cb024c17244a5812a1292440c8a91139204e454881290f322a443c4841916a21023c5c8a10f151fa645087e88f8b22843e24871916247ca3c2c8b10f0920de4588882904722c441b480d904620323e9c8230fa521be438886e90b321c442c484f90e2213a423c871108d20d64388834908b22544224833912a20ca43dc89510f51e3e45c878e903f207c445487f903e2202432c81f10c9218e431888890c3218c43f47eb90c61faa1f0c88707c1206644388608fcb221c3f2478991661e223f3c8b30fcd1c4e44f87128f1f226438943e190320f8200cc78f00311e2e3c580188f131e2400c47858f0a00628bfc0f700ce45fa92dc3c7041e0c641f8525980ce081407c818d007a07748bf521780d6485a8c6c11500d2463292bc38100ba06ac0ac524b840a492a89dc09b2275441e0839106a22b042c88a44b5813a12d205ec09701791956396865487071cc41c150ef80e643ba164c07305910bae04d82eaa1eb026c87a45538e5e154a23ec07508f905f6038817c8177025c05d40b9812e02e205fc097017d194e39686528cb71cb432d46578e5a195a32cc72d0cb1156639785588aab1cbc2aa45518e5e15422abc72f0aad074e04c81d283a302640e841d78132075a8efc19923bd49563a1875ea4a7015442d50e180e64382928c33523951fe63fc82e2a49f1b143b3524d832609028eec0710436067c0be517fa3ba01f20cbc21b00e2065c8bf524b8122044c0ee81c0a493190c01b51b581f246d2923c071043606740be4fbd9f7a077c0ee8f9e9f7b3ef40f09006a33b0c4c07d841106751fee8ce87faa3b3083c035838723b14586027806f22c1491630786fb0a2d)) (q (ReplayFast.packedGroup 6 0x23f4099890e92b704c4097895aa867229443b864ca2830d9c0df9140a8631b8ca17c7470ef550b639b8754a857148ca14c7510e51509e293845ea84b1c3c1bd54238e960fdc3bf54218a5617047f68580a83f111434a864ca83b08749c8541b8e6a1d52a0cc5850d26505e2239350a82b223c38054138eca50460fe81fb00ae02f2a07c4ad09b94d7632a865300c24d72a06c7510aed502e1b78145070550262f085b2a80f1b2405b8306a80b169c9ab52bb813a026c95d489190f22242155c09701361b1c1558308a807025c04d834f053a0c0aa00c697133545e68bc8080902b1d1c40a53ff92ee04d449153fd8e4616029fdc0df01a2145a9fcc09d013217442e253d387a24f4a9fbc5230bee1d242bd53df813a026c9568097005e007435d93dea5ab1adc96a47138e264fd6427853ca7e31afc3b34fb58b963ed29e9c3d311f120369f8880d27a60eb41e78926a7bf118426e53d3869e4f427d4cfaf27be0f1c7d453d1812e026c91b49a585420c0a406d3f112560edc9e8897f101a26944845047812e026c1ab8ff6934b0eb49e9480da7d6411c4d2828927ea04b41c0894906ca0dec40688af21fa0ed446c53f5812e026c04c81f903fe106c9f9c765060d4fc61e893f0a7d7025c04c93eaa7e30eb41ed8948a7df174c2cc933ea7db139436b88630f79420e1f584049f53025c04c8fa927bd3f3617982ef1f993f0e7e182f121053ed604e80990be217127d7c09b1f5e3ed40ef81e11ffd3ed67d7809701363e540ee8fb4a7d7175c12d81fca09316244afc51d0a7d244604e80990b9a4122474c91112be235409a88e892bf04c4097895e9223232c480813312214f469e889b2a7ab0f444a05209812e00ac00e8099241207e29e8c3ad27a9412629285c6a08f025c04d809906060c2420d8fad8eca07f27d4cfad070e3f9481181e31f513fd606d802b02fa0ed49e84fad812e02648238ff503c63eb27fbc6c3060d3ebe04b809b01323ebc82481e31fed4c7e270931ea7d31d949f1c09b012e4f8a9f3c09d01324f9629586010b914b5604e809b25a94f8e1a78306a7c30a7418453df812e02647d8cfb91f614f3e39c93dea09709749ec4fb9a79e40040f08fb89f633ec4825428185020e2a9efc38b0eb20a0614088aea7b317dc31453d1a7b24f441e983cd12154f762f085b4a473027404c9238a7b300ac06d93d902f94f6e04b80990bae09540fe53d9812e02640cf819903f14f5e1e689cca7ab0f3c4bb53d18056036c0be819900564f444848097013247740fc53d1a7a24f4e1ee8948a7a300ac06d83b102f93ec67fc81e31f614f3e0ee81df1f310a0e14182850e514f36270842508ea4f2e90984a48a2b043428a478580d609ac3c253c989ca10943338474a78f199c23953c5812a138c43853c3863a085c8d753c181ea03ec76653bf844607429dec73b0edd4eee08493b9843a03b217cc32305f24ede13b82eaa76b106420053b38d2a1a446d653b18d161a3c3438da6916f22dc45153af8d2219448798756a75b0f5c6a853ab8a5a15bc2198728a73f01c49cf53a98bae1664993c523264d27a687082dc93b31ce43aa49cf93b2273c22389e893b3112422189d8a74f1e5c45553a5914a212c29f53a3a61e11b20c5cfa103163e2a9d0c6b50d7612d29cfc0750afd4e7627e877aa43b4874239539b8abe10cc3bd866b08f94e6602e815ea72f19d416441c1841a04540e05395925a0f544935393a4da1eba969d1db01454b2e078803b2596187c28881db25a54a460259290a723026c19680eca71f1aec357538d822204547c6538b824e43b29c4c41708014e1e06b8400a30301a48c0538580c200da9c1c26d05e6475a3fdc30f06761fec8eb5365861e09b417782e29fdf13a432f846e9fdb13d49b24feb9fda3fbc2af8feaa703088c1968400a6ff184c434886b1096229c2a2853f09021c2c3aa537d8b32117217fc2ff020202f28adc3eb22b54dee2ee80b704014de6873876ca6ef0f5460b5375982e0f6c5d0537396120f6466653718c2a4dbe43788bea6db174c3b3536b8ba615429b4c73522bd4d9e29585c282c7046c0e8415d82c6007c0ae5365885e11f2232c72b2661116e22d802308c94d8e2668464a6c3040c05e535f80b613349aec42908b94d6e35b8766a6b3178430a53578b9a14942a95355895a4c129a9c4c50d594d4642588770c9a1c3429e534f8a4a155a9a6c72d0ecd4d0e2e787350c6e12b42e093430d594d2e2298556a6931d442c0534786b61c1a9a2c5230aa94d0e36585df0ed94d061b283e907154cfe2918552a67b1cc43b3533b8c6e1ab299cc5cf095a170299bc8690c254cd631d8036a6671cc4998c6bd0ecd493e396924ea65f21a4435884b114e14fc3858758a65b08f430b4a058c7618e401b49f98b0e14fc0968201045e185a4f6c5250b8126ae38f85c08dd71bac076496b84b20924076493782aa0e0a48ec14b0aa5215e42b89370ece1cc44b583cf1355215e4d58091012a023c1e9891d0bb617442ee89f9140a27b49928857108a12fa995c095011e12fa49bc6bd126e0f444d5532989e21434076532782aa154a992c51d0b6d455e1969156a64701ac41691ab22de46bc00782b6a09f02542728870a06b173c2e3502780b602ea812d025041a40d2812d027204a085482750278426083c10b9026a597) (q (ReplayFast.packedGroup 6 0x3bc430d806f25163bc2138c27304e21e3a2b0c06f0c1e1a04468897326fe3bc4945806f1de201cc7738ef300ea3bb430788d10052006c2ce85611dea12043318eeb08c25184510528b81ca034c28888db00de37fc945537f92e6183c468868100ea01bca4488db29263dda4b9c60f11a20394070807500e2160c2c8858513f615fc86f860d12e64d5a4e3c6cb00ea01cc32f867d11e208f49a389c6930b152c4c24f899f1212047b94a2194424dfc4fb515991ea1d648ac875b0e6623c434a9464a9131a04a4454958c6a1952a44c8db01ca034c28888d12912524e0d885ab0e5e2602508c68f0d2a2842a44c06f29121d9c70c84851c295226012801b0bb21774a44948ea9231c8c38e857ca91f009400d815f02b6523639890f6906b20d4456548b863a482a4b9c5910b0a164c4fd88f5029e052c4b983dd124126fe3a689bea90f03940698483090e432486e85170a2212dc262948121b5521646881b10b56152c46885ab130b1cbc4c548d781ca034c03a90d30a2e4aac3a688d68d031a0407280d300ea5214a438491091e26147599483217d26164688075263a06c475389850b5552261d88160a90f234407280e101a601d401290d70a22521c2c185910b0a164c24689fb11ea430c86f85470296131430681d12069521e03a88db1d6e234486a81b1130216aaa42c68111a2039406984830912121ca4290c91d5e06c428888db25174a2c2d55485890e2344340931d091203940698511099e236c75f87668d030394069868109061224a3d90172907144446d9466a903109427080e501c21974955860d0b5a51fe8ff84748d03039406980751c8e407428888db091e519c809467d8d021c7433e547d8bb24cfa909c0e101a6484aa3dc02900361cbc39684611c8951e601d9166a727004423a50a180764e4c052504d83c642827d9cfb3209a07847dd4fb383c607747d949ef8e5a1d9c36286bf13dd51de03a80712056060c8025475807a0444a39d26111114d2e29185d9269551c63a69460a8df1cd43b6546d895a1ab2a35c26b28b151a6014801b0d821afc22f531d836215342d552ab8e8e51aa909c1b704cd47fe909849ea30708348c151f381c2009487b81d2a28b147429e884910a216d40ee91f32495437e3a489be943317343b3493f927e25cc1458a18a1b3436476681e11e1543660f181dd1d95428605292ab0275427e00b80072639426635f8652a0ff18b4326507d8b9e4cf24a8c951079e2662822c79f104a11b2817c1330a8923463a288d10ebd235e07280e100ea01c446b860c937f01d403885230af9235e295857c91a3235c4df88d09fd747fc15e49d7a1ee246a4dfc0e501c2183439580e501a6144446d91449317236c3b348d18b3623424c2c8db1303152c3b348db81ca034c28b86c10a212346468817f0e56039406980250036261446d89810a2e144495f815a91b70edc0bf80250036236c4b4898a91b701d40389045207e40bc24488da9317060c0c39008930301c40378f0713023ca24c2c17f01c2034c1db82669303060477949698766057a4adc95b213e426432f90a092b7256c86b866121b1256e331866721bd23462d188d092974de443348dfa2a61dc2468c3b3076e234246bc5a307660edc46888df11ae0eac3a083b70766168c03a807300de009400d895b129608f44b189850b36057c4df898b130204cc4b48ef30ef21a024c2c07300e201bc012801b1df60604773859b02bd252e1db88df11ae0ecc2d1807300de009400d894b130a271c2cd815f137e51a44c5c07500de009400d815f137e04cc77686631de926161d98741076e252c1d588df12b6235c2d1807500e601bc012801b0d02166c0af89bf02663bcc7738779130301c403780250036057c4df81331dc20e1c774495b930a08f44c048df91ae03842d180d30e820edc13383ab01ca01d4039806f1e363cac791866311be51b44c548df8e82168c07080d3076e099c46b806f1e5201d47918f2b00e63c6c33180711df20ecc1c38f1f0ef21a044b448d787660edc46b89bb07aa254246dc9d711be08f44dd48d7804a168c00d83b30b36057c07080d30e820edc13383ab0b0601c4a37896911ae256c468c8db07aa23424adc187031a3fc42448fea91af009400d815f01ca034c03a807300e214444ad903120f241f4830900b0cce060c83f88d70ef20e1c836495b804a006c0af807500e21224247902b200a41bc0c1895b09a6133c100546f81ca034ca36d46b0a2d25a64e383d512d151ae03a80730dc61a02a34c1331dcd519e2678766a8cb518447748fd91fa256aa31c5d10ecd26fe47289f3047a26faa30c07500e618d433f545fa8324cdaa2ec6a90d5619e21f8c20907e1516e8bd8170a8b30c448b647878f0e0adaa2bc7230e4e0a1aa2ac26b28a70c7c15b5451a24611f2a27c4fd08f95136377944b8c7a19e2266c4cd289310a425a54478e961df22dec5bd21d9511630090eca88716c40e351a5841a4692a20c069042a1ef221bc52d086e1ca2a1fc317057950f60f68162a877084c0b954398b9e129c2ff53f78e62445a1cdc1fd2622046c87641978bee4864972859927de4f649fb81970736148c39785770aa2442c3358728a86f50dca1c8a3902662d2aa1cc12f026a2abaa1bca6515da04c462854358a0e117a4adc8c911ca04d446848fd92b6) (ReplayFast.packedGroup 6 0x4d5c2bf85df0bda23444f3c9f30b2227ea4e3c04303c204ea3f0c0290036174c92745a58baa4b12290c1e30fc106ae7088766829f0394069807500de053c86494650a42283c28888db13ce06ac2d28eec8357279c46d80e501a6145c03a807300e201bc273949b1dd63cfc77f8f71036206ac10a86631e4252747ab87030cfa3e244e38a0aa93b198c18880fb264611d4008801728b1526e4f380e501a6144446d806f09023bd42d2c1b10b49526677885aa941f148486489e70c42283aa4bced7292742243b34a0f8ece1adc07280d3141d422607280d309ae4224289523380ea01cc3a6867ea03b039406985130d7e22024f3c06f004a006c398872f1bfe06c40af49cf80e201bc2a0ceff09023c22290c521219248cc2a0862100ea273c7238766939f06c44f34541a46615042478521219201d480e80e501a614440d889cf0b49523e1c38886a37b061c8de807ca46715042478521246601d480e54838f3e01f2919c5410082123c29090c9029e01d40388025003606c4820821511b6404c307907901ee061c03e87a50fca09040ed859902b5408617b80a6a027189c46d4981882e48ca2a0c07528ca1484864901301ca034c2a0851111b601d40d88ea70b4b2604a47454180ea519429090c9202606c40389037004a006c313906f030e150447988f50b4a25a2479c68f0d2e1a5447888f311de1afc80bc6350ca51506a32852100ea430a290c48909065194a4190c90906519424485410c4e14840c390748a8314840bf84890906519403890170a82061c81d4541939e236c83a81ab83561d9a290d0c928ca120c24485210362405a290c14f28ca120c2449483042a139c29088c100ea01cc0329095217e42ac381867d20424332290c14f2192519424184892906139c07280d30a2e08542c1860f0b3e166447a88e50eb6229442585410a4214740b685e710ca1f42a41c0712075519686494830052006c22e854928c9522613582b4a90b01d403887230e3a1602a41c4cf28cb134486ac9f50ecd1e6639387210b0107ce3cc853c8357038406981f303560982864c14f218f177c9cf50bf81f20c444b9c87123021e7c002807c92c738543b34561890a122c7b4454f8a9e42fc24890c28a9f12344b142738906122424390c8829f09cc0a7856112e64354241848728ca153c30c90c6a8cb25cc86a856128c951ee137916ca8cb120c243946528d327d47555465890e1224241876709a2432286ac14f0ac225cca3280750c3251ec75990d5091e51a485f54818cc251528d3c317234d51ee4b98491091a053c2b094650c3201d48618eb728d31d9c268c0e501a61344a348512a8cb01d4869849121ad4de6109920aa5ef22dc896454f8052006c2a7924f8baa1172810c66711e125ce0a7856112e60394069807500de4084289924f26f212142458e1125ee3da29bcd24f26f24a2a9bfc7e710054de64fa80d301ca144c97bd46922194a2e03a806f1ef73dec23f8f70a49f034c07285130c3201bc70a80751eee1d9c7c2946909023db2844c01b26c241ce3618766a043053c2b08973204241cc84450c188023d7a844c6bb221941ce03a806f1c2a384423f8e0ea07338542428e10a043053c2b0897309a227d4886501b8e821d7a7c3c189040e090a7c1c6ed0ef927d6014801b0e5e1cb4230497380de01d47bc8f83090a3e1a2b0c14f04e601d403780290036158430d8f7903623e1c24089731edd273e012801b0e62273a4f3d33d004a006c97b815e939f1cbc0af4881939e279c22289f48ac3053c2b08483091e01d430d90d68ac3053c13985610c362202504c02900361184362845c910300a400d8881141206c44b9c54d08c225cc22e4a098c4e41ca4b9c6c5291d2206440807500e2009400d80f71412430481f854d0362081c0af815b0702076c4b990889413122431085991412432a507c6bb0a252826014801b08c2493c22e4973a37a47b2440c029004a006c0bf88810a9a118422e815b12271cb436290f6910301c430d86272072061c839414f829e5214139414f91021584489814f0912121c4b980730cd242724c2c71d0d59053e489856111a2283403789bf14161a3c0a78f8492e726fc505466991a2283433486670eaa437c4519379141d244e440856111a2283403789f30b16244c4b98f6d09023e124b9c56111a228344f9858b00de244c7c188810052006c22e84b700de03940698517098a3dfc039806f1e8a3e14a4086631415244e2b088d1141a27cc2c58881090612244f989730eb5235e2448483219122062b088d1141a09cc03a806f11ae22044f9858b12263ddc85f8963891e4352489c8d1036216aa440c273130a235c07280d30a22176444048d78ac223445068273122627cc2c5931d11a2283403a90d511ae1a3c50549138ac209cc4688a0d203201d42a6845314121a5486a814f8ac2234450682730b2e23b40a5814f12260f744b1501981ca034c2884973914a212c2a2427384e615844b94ef18bb23b9e291855692e701bc03a8eed2036407424890190c362344506868f12e509ce07280d304e6120c244848728f6407c80b90210c36520a510d26b23d909ce13988d10d031d142cf875e84e701bc0398ee71de615841398681141a3bd433189738d2a282ca388a088d0301c4037861f0b4206ea139c06f04e6121477a427380de)))) (q (q (ReplayFast.packedGroup 6 0x3eac072851113e6236c4b1482190de2082312c06f1c2a053c07080d302fe060479390130c4a3eac1334625825a40ac312855911f940ae07280e101a6144446d90f704c1404e037814f03023c9c0378e1509a2443c26880e501a6519c28842b18086023c0888207027203cc3d787ab23321e2c43882b102d53f6e10381391fa7498c3d74fc78a224fbc22e4e6189a2039406984d30a221f863f08766847f00a400d84d9047d188e1038535822205b221ec21502d904ee088926a803304ec00c814f00ea188c7e3843d215a1244857443d9f8e10f44fa813b029e006429a8e609ca70bd4147453580ea039406985351ca6443c2884e619fa604440c180f9025a039407080d300ea01cc0328fdb1fba3984248909b21a20c448da879f0f421f1c3d693072176105c965901321ad39860c180f901ca0384069807500e6019484b8e61219e0c448da84170f3e1e843d692cb2026434a7eec0290036131487f935708b93f6e7ee84911fb5404e10a93c49fa701d4038903d092241027e3c43d13ea3bac09d4fbb870a0ef221ec13b003201d421e8eeb0a9d3b9e2ed8ee69f57187c9cf48fd84ba096c1d688fc9dd7039407080d3036e404c313826121ee1442730c0f900ea01cc038903d212e42e418893788c47398421e86229cc3404c729c07509a2153a311c075025a039406980290036394c311854f0a22117422f86250aa61c8c16a86548c47106c90986230ecd394e20d876713e7038406985dd24bd14d6269854e887b01d44fa89f28357123c753413b8032053c03a81ab1ca6419409d843d20f201d473480e501a6124483b89c70a2110f603a8eeb20f104ee03a807120560444039905d025a51dc01e80650052006c7dd808f01e23eac73087af014a12dc16a905923da09ac3d087890f8610f409d906f0a6a1172730c0751f7603c409694771cc13eae03a81db1f66009407081d09ca7053c03a81ab003203840128e5303b63eac0e88fb29f57053c00c81ab00ea394c0ed812d28ee01cc82e91b50f4e202418880f901a6006c05c82ed07b20cea775c48f09a641ba729c07500e240ac088812d28ee01cc82e91b50f421f0c3d680f9007a04ec29a8e5320de123c83c4e5380ea00a400d845d096e134c0528fba860304441804a0f840e45fa4fdc0f7007a51ca30cc0f700f90c0693591b4847f152422e41e9840e03dc8de41ab83d2081c0388075041640fc7298019029e0634037812d047e443430d8619035606ec8448201119108fe0388075031a03dc01e80e501a6144425b9041091e40dc03e84d30f423eac3d6813883d300640a7818d01ee00f407280e101a601d401281e90a22236c25b830113f6283c3b385dd0b9e133c0e98fb3047e123c77587af02723f72775c18d01ee398601e926c847f038c070807500e23f4c81b90510272044411f87af216646649834a0f825a01d4038872d0ec627d47298ea71c5a080408881e3209a111c48b49fb81ca034c46d851100ea134c26a876713e73a9c2478eb6860303940698511003201d40a7807306023f1c2699091091e426a180c07100ea01cc819811101ca034c28884b7007a04e43d79199111107a600c814f031a03dc01e830103d1271e3109492860349b43f141e98c1e00640a7818d01ee09040d5c0e103b6009403a814f003206ac7d981d30b96078c0f484d11fa6123c7ee41e980ea38b43b341ab83ba076c03a80e101a6009400d80bb0baa134c0d581d303d23a9ca4941e981a6006c05d84cb0baa01d424681e90e323acc30d85c083d3034c00d80bb0baa524a0d5c0751cc2524a00cc07500de053c0388e111e0204440d58f7703d23c8c0c0820702da46643f180190c420c04079949686031884307806f00ea01c478082070302384412081e3292d0066037807500e23c040a781e91e46081c088818102da1f3c40491250f9201bc03a8f2301ca034c28888db0a2e1bec00c83010086012c76b84d31ed10c0625b87ad00de01d40388f01022201cc7a0806502723b5c2698f6909960c047ba8f5108461f02180c0d3003602e4176807300ea01bc7a082fb1eb20c4407d833e8273078c1804019896e1f0c3d6806f00ea01c47808f23030204440398f41025a019400d802703b64dec1dc8ed709a6132c7b48f750096108c09c809500320ddc1358f3125b20aba3e0c09304de1e221dcc043060303cc05241e980ea01bc0d58f771c22039406981e90602144446d90f6860301d403781ab0c4e3dda0f4c1b701c2034c3138260835701bc03a80e101a600a400d81e90a6a161429d858b1ed2117418087c1035617541328261077228323e0c06f00ea01c478081850b0604b407080250376271c4768f150afe17b40e941ab941206aa180c1e90a6a00a400d807500de14ec7b4845d141217740d5c06f00ea06aa0f4c06f00ea01c478081850b0604b4070802513e61f0476b83011e2a074c0f781e903764cfc472430180de01d40388f01030a04b44f987c11dae3844069801b060202ec05c86c9258d271e037807500e23c040c28583025a3c8c0dd81dd11910c06037807500e23c040c28111041a05b43e487c30f823b5c2c1812d03b604ec02580491ed23cc418081bb11ca176c99f430181a60c0403780751c2207d23e0c06f00ea01c4780811113f63c5410687c1138d27ee070802521d927ce2c1807500e2) (ReplayFast.packedGroup 6 0x38e0a7812d27dd029e3ce876c80cb010c29040278032053c1b480a7004e038c1dc89f5087606dc0bf88d7096e133c26b80430b060444039806f00ca3c6c7a180f30c650196021809f00de19a478e8f2527820c44270842500ca08341098f0b1e3e1c1441384750cc63caa382c0250f5a02940ed93be80cb01943348043013e023c088806f004a46544c183870f5a3c7c05281db277e4362334c04302223f6a1dcc1b702fe0444039806f0f0a3b647668ecf012a138433483b91da119a646b84cf13ea135e968866888d304441dc40e386d2038c01343b986222312071c4c511ad009e0538369036e05fc0a7811100320394069806f0e0a009c234820701c6144425b84cb09ae3b540f18fd30771135e07280d30a22132c25b8207022201bc025848113061eb409c8ede85631c6438a858081c705fc0db84d708d20444307861b0b4e038c210804b05622204396901d25fd0ac6103806f096e132c15880c509ce148476e42b180e601bc03287891e760ac47684789840e0444039806f01f6148476788c31db9038e103807300de3cfc7ab8f6f062203ec2739180804f00641b480a709ae1c140db817f029e0444071807300de019401387c51e4a3d0c7b58f5b040e108402580fb13061eb43c487c104d63d4c79982eb05da0bf498b8ed8918b081c48147c5803210942708369014e135c38281b702fe053c07280d300de1f14462851111b612dc26e898f0ec617742e785d9009612048f990d9121e14e42238917118e168c10380a702fe0da42c1814f022201cc0378065124251c43ad816d1236228c3e487370f5a1e2409c82711d9d231e03780731e363c7478593c10622083446348c5836e01bc310861b0b4e231410382151e512316462876709c21aec4a1498f80e601bc0328f3f1e420ac476a494380e601bc80e8f3f1e423d5ca4e8f70918b01bc3b0872d1c1e137444047c589c20444039806f0f8a186c4e38e171c06381c70588c3842a250a3e2c0e501a6144446d84d500de1f143b344d7931e025403788c309aa132c26b8e130ecd230e07280d300de144446185a7138e23142218e0e931f023c0378ed509023b7a4c1c7c902d924fe1c29380918f04448c04705814e0da400c814f00de1f1433487031f1201cc03a867d0e0a0eec037811100e601941a982d50762196c49f8f491ee23cdc3338421009609ac463879128a924fe0378481142224fc797466981ca034c28985170cd2188488b47c59c321204707466981c6034c1da836088d301bc79084811e55029e1b481b70032120c2448669014e1e1483a40a78cd200642448369036e01cc83086690032053c01e83690222029c24481b702fe3f0423482d520b5029e3348369036e00640a787c5014e03c407c8fb6814f235c25b81b702fe044407280d3131e46d43cf87c7087a029c4c18fbf0df6186c28b48d781ca034c014801b0a22169c22e40a7a36a1e843d6803d11ae029a4c7c48920cd260e24491b506221e9c404833f1f82235e1768111236a1e7c3e393070912009c178906d2276418a3e2c669003212242418369036e41d2334c0190912120c0a7817f06d2039406986690c42144425b84cf09aa235a334c0190912120c0a7817f06d219a446d87c50f0a23ae75787668f8b03940698511096e122424187c511af03dc7eb81e321411f164fa898a8cd3081c07b803d02fe0444014801b0c1e186c2d388490482117425b85210cd210f47f14241840e04443e291990fc609040f18fd6909303dc3c292610f8b10f4865478593ea3982334c0f724c118ce09c904d09c210943d787ab0f8a46643ea8823087a451424f446984d6023c07891ed0f3e1f1c8c5878502da11a406482b688d7053c08889fa83e714740f943698cd2053c23581830032120c01e8487022204b4039807100de01944c181bb1182431c46b93ef0bee17b447288f711d6147429e884910a216cc2da84e1084a08340b687c90fa21f5c3c4882f08ea1cec31982710f1e417c1b4924a93073eac33448d78032122424390dc8cd3431c00c866908d6053c0c1812d00e201bc46888f503762344243848328d20394069851111b61d9c03989f3099e105c1d29093216a0e1c4c746698032260c863846b01ca034c288848711ae133c28b86fb096e1224039802900364274a438a0b0cd227bc230498381ca034c28884b7003211ac243848328d2053c0c18489025a01cc032875b115a21bc139909d1fba398486d8fe109c21094158861692c721bc30b462581ca038403a80710052006c2bf896308ba4d5c86f860c88d7053c2358019025a18947d580e501a614444b1c07500e215fca3e85df11a2279c2c2858b141918960c2812d00ea01c403781bb0afe177c4b193ef0bda1894014801b13ea398426888fd23e611724b1c8ed11a2164447a48fd825a01bc86c81f911911896242928a88d7053c0888019025a01c4037862511fa3c9c0dd820712c611ac27088f102da3dfc4df87c91fba23943d68f6d0886012c471813909963b6a4b1c62500de053c096807111fa06ec7938e1500e63d1400c80e501a601947c284811eda3f747308f7f1db6109415881e3096e2324988851092870c44481c0fb230123f60378e1500e63d140a780e501a63eac28888db11fa105c7b1902b0ece0e1c1d283af04a617644c18903026a250a47ec06f01a6)) (q (ReplayFast.packedGroup 6 0x3f0629787289f7f4d444524fb7826a04cc5184fab80c211827c4d15d0a893dfe1ea8cd89ee3161c2a24f6f86aa0c2a7abc3d519993d2660483cd18393cee45b87589e6f0d3c1854f2f95ea0f646154f25914e44b278fc21901d93c762c285871b513c6e1ea8d369e17111c9d74ef9914a1d52778c2a1061528265198a08952708dc5494eeb98260f4c5784edf8e821dfa76dc2391ad93b561e78a2e9da30d441854ecd9d9a0f74767c3cf16193b3660683d315d5398660c8df1879e0f745844c1995d20f4c6044a3387aa0f741e78b0294231cd439c8c0094132824506c3d9079a2b82505c5850b0e30ea504cae307a6300a4fdcc19079a30124fbcae507a630121cdc5d7073527d62b2939a93e71cf48ad49ef8d764d0a4f3c20f230d1ede10787b693af03d48d040298d0e00a2032c0f300c9273e7e68fc2938f01ac9e149bf81ee49324c7c215224d262e18e91d89307041c890454f808a4082139c2730a9d258e108944292af173ca0749438e5e50aa49dc4e9278d24ce34393b2925f0c9c9dd49218b42412a170c31905c122c607d88b09237138445448a1842e228244ec06d113911ae112846a8273010c09c49178baa4f7a0cbc749032d243e1999396920708ac938489580d22252441c0f1110523f635c933a8b7b08942de48f7865643d247ac6670f0d23ce27f88f1865e03b2477c3d5079e2652476c3cf07b624a244bc6bd0d7224ca43cc3db125d211e1a791cc90870f6c49d42f591da1af449289530d6e25bc42386b912ca111404a808f097e210c43c869305ea1942423c8470d6e25ba423c897108e23b64ab86c911d9225e44b89650d8e23b649288e587a2251a44bc69312a5211e9958847112e1c02471c3f7288d1ee63dc800300224e8a46dc7490ef9235e230947d08bd2326392867e918f18dc35c865491874e8435748c1840e22060c3948a909303e43c34823884211c205fc103017d1f86177919c8f0f427c3c347c589fe08ac3bc860c8f8309bca1f47ab8c024d9a3cec3cf079a296a3c4c05d02c11e169b983cd07a62c6a3aec13514ba162c5354733946a28cc2c58a3e8e0b174c2a946698d261a3434b8df08c8330d46c38135166518ce34286930d2236ba312cda927623692268c03b09a116f609485bc8c331f340b840fd84d60c7415a404f81fa013a2f3cad515b2112456b45418a4a170a290c7290856135e320803689a303c4969807c8943088c1cb83b90242455c0d390ed0a5651143a485768933101c979840088d713dc2df860c877304848e343018d76190c25586ac847f175c839414f84ea0b22072c055011500a639b862d28661d5a00dc66728a50066038814f0032006c01480e5090e122482140e580e201bc0968e011e0a11fc77f84d10fc21892014c07100de006c00c802901ca38047758ef881cb120c11f848900e23bac81840298052006c00c80e50906122411f9019131601c4267903a81cb00a407280d30a22053c00d807100de0c0476480430052006425b81390f56208c46d83b9099e131c77f8f030842138425043b980de01c4700876686d3177410043018036006403780710f0a1502014c01b003200a42418489047e1884038876709a240ea11fc07113ea3942014c07100de006c00c8e0125fe13444e740278f5e1fa4147401b804e0da400d8eeb0c4e1cbc39585aa8037009c0a7801b0306230400c8489090600a41b48111025a03940698073047e145c2888ef10b56234483a9095042a139c07b8301230242ac18f8703219909062ec8556847f053c00d818300321224241803d00520da4088860f0c3641d407b88490481006e014802706d2053c00c806f003606041dc86271c0608fc2408f20877304b407280d3077216ac29185570bb214421dcc0e501a61cac2cd88d10bbe236c288948524660ee200dc029004e0da40a7846b003616ac46884990bbe521200dc12d01c2034c03780250036148c2ab85db0bb2173413088c903a602ec86c449980de166c91988e511b623c432988ef088e1a247b8446b804e0da4235859f11e911ae1b48583004e00a4479875b115620cc0a7812d27de239424c8443088e238c477872d0d8a4bfa0f9c6c50e5a43c2071c51d0a7900a61b48019029e07cc07184d1030600a42a490d4805327d4014801b08c211745049471077301cc037823f0772198c7758f1a877327dc09889d6847f01bc7758f2a81c70da4071859b06d2038c3ae81f30876009c2c1807500e223942cf88ed11a2177c2c0851b0a7a212c434861681c7009c071836913ea16ac50487e081c7009c0f983690b06038c476915912c622b20f9c43b004e0da42c1814f022204b40c0820703e6183c11f85ab11ea4564455816d106644943d283b9269623bc34a8499007a18621dcc1f30c1e406211fc1f30c1e053c0c0822f13ea009c1b4807500e200a400d875d11a2177c2cd858108ba282429591f30ece08fc23588fc83e7053c0c0802706d223b42cf814f0302009c476820708760da42c18111003200a400d88f501c61184472816d0fa2219426b83b90eb2139c0f985e689af1ccc39b946111e10ee60138369029e060447a80e311ca2304103843b0b06044400c807500e61d6445288ab1146212c41990e7077223dc3b8876d0d9613a4190867d230223c407b865f09310ee603a80710e9217dc2c0851b0a79) (q (ReplayFast.packedGroup 6 0x2f0c5f1858517b9541629594e2aa0713cc288550186e600daa7fc4f10a2153f6a7e8a9d0b2a3612a7ec58f0b0e2a7a875c73521d5029e39a80a6a17f01ac85f54f98e1614f2a73c15529f1525ea73939ea81f33641f58ca09b433684a0794971b9d53ee66d83cf185553e6a05838306da00daa7bc7510a5e0dcc39454f58bb6438c01b81430aa550b62ef8f249bdb37b46d1cda3285932e668283cf18b132d665c8cb4a85750ac69b8d510b0a357aa15d42b0b16161c6974ded9b6e37842c28dec9b47162c2c38da2a9e70f9454454f186ea1ca23dcc06d0f7153be66683eb192953b61f483e719194d260bd9348917b355c2f08d5e9027204c45e54eb823a047c39454e981b203a4133424584a20912a73c21f03f553962ee930aa9c717442e054e184ce07e23dbc26f0f6d51ce2f09472a9bf02ac0fe54dd92d603b4055839aa9b714cc2e154d997e20fac60154d785420c22792cf2528dd535635e94d38bae1d9aa68ca61299f165c6174a49a99e162c2c78a48a99f2edc2cb8a4ca98300aca6054cd8e9a19eaa65c57d25c615da662c7350e723312a64c6870d2231caa63c0d701aa1022a5cd4b918f137ee3448dfaa98b4fd43aa54a187aa2dba9e1d3c3294152fe22494bea97704b4a5d54c38bee50c2a60c01d02be4e8aa5fc4471afd52f622484471ae952c6284850101d92f5ea588bd6a977027c10054b98d2630ea26bc74d0e5218fc26b54b7889a155aa5ac6cb0ef53cee39a8f3aa9670a5415180368b67177c24d85b2a9630f6c62854af8dc650c49608706a95b18243bd54ab85460e0aa54c449088e35f2a53c583109e038aa52c449088e35da99ac0b306d1498699a9260a8bf06f40fd53718b0a517a5f0cbe118b51dc69b88770a527017494953178bba4c5aa51c28907054f0e1ea93c2a9435284613494b92961852a50c3db175d21ce3e98872a93f0554100527980ea49e28acc3db177945168ac83d5228945668ac8c22a36b0f548da549d83f607f4a4dc05702bd43ae8758758a92f164c6c6549381d21442a43c58d1865521619788daa8fb14b485054778a5a1ca2a39c4430b0a51c68a580e2a8d3510ca33c05b03fd51969a193a7205541260999048a8c31afca4a54538d7e196a8aec73922ba038aa22c44301c5510e0fd81ff01fe02f2a1fc021006a11729eec51d27b936866d0940ea4d7161c2c5858f153d498e9359262a1bf35441ea8c56983b434c86f8c1ca8670f6c5e14da18b1216346d0542d9ba216446c74cb999721614657542ba856352a505ca0b1876319c2c28c56941750b45058591185d50b6619858b189d50ae2c88d2aa81f2b04a06caa70b0a2ad29fac7350e721cdc66153f18b2229729efc597186546d68da8b6ea78f0f5c5b353c396f60f5c61353c185aa10729ddc21d03f54ece34b8c36a763034406d826724114e8e04c809703fd4e8613381fca73f07ec0ff80ff04cd4e6e39693f0a72f1ce43cd537987b62fb29b9c6970eb54d2e12b841c8c7718ec31a9450a6871b3434586fea6771e54896533587b60f545d445b7837a16da81bc523206d22be45790e4a62f1b0494b50378b3640da931d26318514bce02b810101714b4e1ed8baca39f473c3ac50f3a1e61d52965c63b052e1952963c74d0e5114863a78520a1bf0f5c5b850d9a7ea21f2868d0d107aa0f7486f4ad987ba2b62868d0d121b14b16431882ca51730941eb8b78a4d70f549355261a4c23082938c3db17cd49b6224935097c30f6c5f0526b87b62ec2931c3d716f949861eb8b74a49f493c92fc3d507b62eca927cb7f07ae30aa926c3d51abd48860988a6ca3e71c5438b867895d32dc41ef8ae890c3218441651d9826642be857887ca37b0f7456a51b587ae306a8d0c3df15d9461e38f877e88af196c32a84572669168e2d18898a2b714aca06515987b62eaa8a2c3d716ed449e1ae9220a1eb1d043bd50df87b62b4286ccacd07ae2b8a855c7372155097612e8628a1af0b4438347e98fd20a32868c3d921a143561ed8ad6a1a70f541ed8ba695b30f6c56c50d187be2daa867c45d0cb14326343942ca18f0c14183829f2173040c05d50af909e1512856cae707b2306a855c6870ead241e224802891ff23fc1ee83cf120d23fe47f83d3128d011e02389d6a1431d24394509f89da145a84dc239046a2aea84bc3d315c9425604e90e30aa2154c2148143006d404e348869518713f8e8098fe2a1231a4434a8b3695272a4c5905089a112366c2cb8abaa11316442ca8aa0a0ef03a420445198c2a14643aa49fba0ee27ea0f3c1e70c5141de1ea83cf199126ee00c89baa0cf096c1cd4f7f879e3dfa832c0330046057a831c3cd181541862c389f90eb5417e1e68c109eaf30341e68c209e933d241e78f56a0bb0f5482dc3cf199d41661ea8d64a0a3161c3aa88a513f221dc386864f05123cda826c13322bd412e1a9830aa0871cf41f4876e848b09140765041837a07fa81fc7090ea927e62ee88a5115a212c43789f8a07b042c0fe50378e8a15da819c7470d053c9679288bca0571a2ca1650218d2e1d5280ec6cd0d1643a280cc22103a704840e947118e2214fa809c3dd07aa2c9a7f1caf307b230a27eec8a50ead3f4e452875a9e5f3f4c7974fdb8a5e04642c04ef1869e3bc27ebc73b0d9a1db27e9c3dd07aa2ca27e6c135026629027e1c51d2811) (ReplayFast.packedGroup 6 0x1c5438c807100ea15f2b05c763048a03b40808200ac131b9cab655418ec61c5c38a8629265215c4aa056078ec61cb439787311542366c32082550c5158163a7839cac07513c2c056018d7a18f435755ef8d6e1b74af78706abf7580454883ad2bf54b2619692c8a5eb1cbc97a5601879a2a0aaffd3511df157f63768678a537008494d55fb94c657e61e78a82abef1bb4471465585421b1c32a555faabe00daafac7490c161dfaaf9c7470dda19eaaf8c4110626480a8f7d1ef23d928663978a18abdf43d49609142abdb1784a37559d8bb65672af5d3ef0ba6166402f8550aa7318f4a9c520f8fde46fc3f38805241d57a6362865aabcf132c02b9360abcb046c08f85c2abc7176c2ab51398d0a1b3439d9138abc31b6c98955df81360cbcab655dd8ec607eaaedc31d05754796331831d23c932766b58cd507d6327247ac4e911e94e9eab4877ea55311143264e5d821618a270fd2a91cba078c70f52a983c207747104ffb9ff63e72802d2a90df13fee80281df1ff546c613784e9236125069d387008fd7286c4a0828b12ed009e02282f7004e153a3d9c7eb0f655766397936c85070a0c17555d784464c0a7bccf790b623dd2aeac4870912407aae9c283227547be8f7833aaba3043428955cf884a138423755cd81aa03a428955cb8066007c35d86b908bd57261e78b9c9fcb3f940c38ee28ff709b417787fa8ff33e5c7c887f91f29474e01a803306ea10aa0b5c20723a605aaae3c30f06814e7e9cf821b03f50146028815eab8b041413355c38cc251543fb887f0d355706991846f2b7f00445adc01722d929065208d61153208dc5944a4194822d6c11a8ac2948308f411c8a40ab7b197c23a92c50da956ee2758612ab731afc9a355858d7256121c6c06900d60e32adbc6c3060952862e585f10b851b3e36785e30ed941c62f784ed0b812f4619b8700979f17343d54bcba9422f445e58bce979b0f745b74bcba9422f445e68b6f176a1a548388bcaab6b0ccc0a751bd84b60ef2838d071237956be1e78b90ab5b0d2c1ae82d101da1b9433d54a1876e2e94a508bcd979a0ecc5e84bcdab5a2f343478bb4ab5b56bcad655b3858603b2ad8c1310a8956be1529461179f2f3c34b8bb4ab5b2f2c34a8bb48c7f18fc23c867eab57174494b55a989ee12d2ad3c7270e4215ea527d5a7149e161c5264be397ba2f8c2c48a52ab4f16542c78bd4ab4b1b343459082ab47111437f88910c995686162840aab3f18f433d559da1c61542acdc4ed0dbe1ab28e0c50b23813b3e25985c095d72c7c1d68ecf15d556661ab841cab2f1804a824849862221221bcc877109619441bc8542ab2b4c6c2778576a3f7019c8fd5593842a14d2ac8c10700de08ac8b9558f81360cac076558d89c21094236558b822608140e1428585d60a1435649bf8c22082c4df5589842a05ca98cc13926322252ac3c1070c3653faac2c6370d5d560e36e8706ab031b7435745418b9a1502abfc0f9010155f624d86ac923b176c48e51cf8b0e473aabdc52b0c0216029d3d3a70ead55e60c181811e554e969d28754aaef1b0c1ab8706aaeb09ac3c880fc8c47060431155398d6e54e2a72c0b729c955ce1ea8a0c8a9f03d42a749578d76255aa9dc5cb2a75536e2e894daa7db02549f6519580d246523aec1310eb946c633391b1003555c63f987a500fa001c15b51838122460a1a2c355068a03b2ab7c6cb0dfd117602f845caadb042c8e5556b8d7e1952375c6e90dd555a61fd83f901d9065e2e98196916f22dca0d55678bc245327b7c0ab1edd559602d805f03f14e8604c80972741558e04b809d09b9558604c809d0b8d547e1398f6d2a3e3e12aafd5012a21538604c809701a2036ca70555d878e16c44d1555b8e3e1c84095539ba0e217749cd50718d7e41c415086370ca955462e89550aab30f544e650718e5a1afc97a9070857f0afc14355578fae1e82aaac6730e51554e12d931094df0f9c53750718d7e18dc9ae9070aaa3538c2e385ff044a03b2aa7ca0b2a9b0f54a1554e788b2539a9d8c5db2746052c9d8554b843243b2aa4c20103fa046c9cc554780be057a663ccc71ae1551610e81f8a59b035c96644398a5a10e2aa1d4930c1951de3a89476aa831b9c33c553f8dc21abaa9ec3cd16d154ee2f69366a80b052ca0255398db61aba7e0c74d1f81548647b94cca0e3548483853a181a2036c9d05529813a54a2a9bc14904a20802a9ac3e907ce2e02a99c3e51801536e0e694daa85314aca14553186460ca4357552f86460baaa49c0d5292510161f18404aa5b0884090817caa57088c8765529885200daa93c4292a4b13b425a5515aa2a338c2c58cfaaa2b161ca8a5071a0e223f292cc3db079e2e5a867c3d1079e2dfa838c6bf0c6e543c0108035219d40b61ab830a9e4f161c53f4f059e4e3c140c6902c9e4f06040c18f26a0a741c47b690a9202a49648294435886a12d2a91c4fb08f9331e69383e5198d548631b86bf11fa1acc13b950e992f325c2f08c98aa3f12047bb551d8396170aa81cca71956161c65754edaa061c1a140c73505024542a07d4ed281d546e192867aaa330f9c6405517884e5422a8ac59119bd544e6a883e71a0554463a88fc0aa1f1acc37082eaaa1b050401b550b9776161c5db550986da0dbc01b54e788a2539aa80c3712a0149a602d9268aa0f))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc07d81110c463adc3e49199220e13bc28987ad0f861f8c30784b70a9e4a447c38e3503b602e4044806f0e2a1d8438c82db0366068c74f83051ce215f42bd841109f63a94115939080974de4025817503a61e862468eae83a74de402580a482730c4415b40a582ea1cbc3988eaf0a764ffa025c19d0096160c38a8719014a067c88a857a814b1cbc396845b09a612dc21d817f196a121c052946f1cd238b43d087ad02710296397872d08b6134c09687630402160c0dd84c5096e05fc38c84ef0ae2583c31485c10a2e074c0778e1f00fa1e843d287ad0fca029471089bf1c6532d6397872d08b6134c09687630402160c0dd84c5096e05fc39587310e32020c78e879f0f4220943d68cb50ae2583c31485c11416074ca9f8e1f0b0e2cb265ace2f027232d2717ce2d2b1a38baa9fcd85026a2cc2a37c72d0e5e020c03e848701e23a9c9268e2ca7ff30bc1ea8d2aa6f305d470c404b8e5a1cbc01e80430096383c6fe924d89a6116a813d24d18cd39ae2699026996b39a4ac68e6a8c831cb4395873118de04d45ae419d876a06740ba86410b0632d4b0693ff0a0a09349bc80ec849b1d8c12694338bf218a29ffc72d0e5e026404d801d005e11847578e631d2a3a9429d83c713414de69bc87170ec254fa9bcc34b0ec20cbc3834f1d8e561cbc3988d8d187604d459c4cb58752160c0ce8f1d26f2583465a537981ba100278ec763049a08ac3144f1b8e2a1c642bd4cb5833a190420186eb24312a9e30492ea917f585cb0687150e32565407646418a1a0672128c7310e561cbc505872d2a0e0a2c6eb8f1d1bcd0676398872b0e5e282c1da954c82eb05d40ce87310e561cbc5058245879e54520bac251048a160c0ba8485091619020bac251033a09142c1960d0ec61cb4397876102ea14ec6c389d30d0e362445f86290bf22a9c99448bf8a1a14143b0824d117d05d60ba8640954b06fc4cd46418e5a1c5439787190a0e116c75386410c3e067c2bd464187520ed437d812d0ec61d843148e670ae206ec72882db0c461c1c74b87cf120620244588ea082eb583439687150e5e1d8438c84670afa15dc0bb81750bee3fd428685072652187c22d834b076a550473387071d2e0ccc9288e851d42198c2088c9c84a3067412285832c1a1c5439787610e621c64b08825129fa190428684670afa15dc2fc93290c3e0d2c383925123e227ea320c19d04a258441228583025a1cb439787310c8214ec54e8d87185e063c0c88687025e36245968aa5262245847014aa58a0a58343b096172c122a944b54641833a0944b0882450b061cb4397850708b63a9c320858f031e361c7338687196a3622320c19d0e5e1cb4122850708b60944b0885832c1a04b43b1872b0e6229745508a9d0d0e04d409b8aa30e66190470780830f3e1f1c65a86291cce15c43118e50996b583438b87150ec2585cb0495ad0e0d19063b1871722c20b4c0ff8201299a0864b0442518e5a1cbc2c5961e833b09142c1960d0e5a1cac397876127fe09442428491091606746d085050a1a141c22d8ea71c1e022c01192ed0c82585c45fd609154a03b20cec583033a22fc65a4ddd80aa499a65ad3ff0b06583409687150e561cbc3b087191bba021c78d9159034615ec72883a905a60b6c65a8e850e0e0e1c88d8ea0a2b31cb439792669e37160c38a8719034615f26eed60d0ec2583c7078e1109de442c0768aa78dce2a961a58706917f1cb439780891c1e142c22d419d8e5a1c5439787190a0e116c7078641033a187c2bd4641a7fe58343b187610c5217e4994834b0dc21c1a128c72b0e5e1cc46c68c3b02662a9c1da8f1a848b160cb06812d0e5a1c5439587310e322a9432093ff10b214ec45f8db3187636a431981351672377412882450bbe15dc23d851684a31d8c396872b0e5e035c06a80d904a2582c1da8201285602ac056950708b60ce474b42458b061d8c39687150e5e1c6412285770af63ab423c846100b6067c10042458b06583438b871522b2091423d84ff0cf1091612280ed044a57728acc71705861bc4a664ddd8e561cc461d876304aa18a498885f50206144c26584d329ca50ca45fc64110b22a942c1812d0ec61cb439587310b0a22fc6378de7026a2d7412a8629262217d408185130996134ca729270917f216409687630e561cc43498c791bd604d45b082550c524c442fa81030a26132c26994e526f12166396872b0e5e3772320c72d0e5e1904b0e86950d2e3752320caa502fe160c096872d0e5e1cc429b858b0b0e21646cd8641186a581c12a85f52622040c28984cb09a653948ac4859ac1a04b43b187170e62404c3488933026a2cdc6cf89e304aa4f6431493112bba36d42ef85f50bf217b408181bd01da365c2da82c310b2533445f86cb28dd2a96396961b2c42162c2c78aa50d222a82b10c72d0e5e5874b0fc5970d2a2abab0ec72d0e5e361c3488d8aac371cb4395872f2c3658746eecdd71bba1a4c6c6561d82665862b0dc72d0e562b1c5658693154d5866395873114d6163461d56178e2a1c6410f821b0af5372e6e5859515615856395872f0e62315c55a812f16a12af62c3858f1579584e5a8813315e5584609687630e5e1cc49d188e8957f161c2c78abe99ff33fc1e78c52ac1f1c5438c81750af6087c0dd53ff825a1d8c395872f0e624e8c9ff89fcac1b) (ReplayFast.packedGroup 6 0x27f450d8893005e007423189f1089227942428f6c8383037c068809d013254ec81a8510817302e446680a101ba036c8b840b98cba224c04e80991dee3c1c78185b109ce1094a3f809d1e06025c764802f003a0712050c8cd112601b404e8097011a00bc00e809b013202e41d58ff5144e273c81281c11dee3b2477e8f071e0616c427384250142127c0e2c4b70972117c77f40a1863216c41e3883d107620fc3ff87db0f7e258c0e280a100260b820f0c0df01b61a0430641c1944e084c32e806d013a025c046802b0136026444e8f811dba3c647aa84e1078e0c644c88827235646cc3eb91af270607040798f3503b6078479492571de5264604e8f81084a138423a489d84261d0c32e809d005e007404d809909ce227478b8f53078e0c644c8847508423dac81b84609323027404d8f53012e3b64273806d011a209c8d591b3235e4e0c07a8f3305aa3d6a44ec65d012e026444e88270fae27544c88ecb078e04544b149d5913a20ac40c912509ce084c04d80991e1e04542d891a513aa0fac2f549918cba22748d584e7042601b406f80dd011a026418c8991235e03d478882d10cfa1c0c8024a278cba027404c8f611e26273c4c88f64939f1d0c4e7861b0ebd273e04e80df01b6034404c923b0c1a173c28849918b624f3205cc8cd0cba224c04e809b144e26444d982c5140e27341f38f611e9a3cf427084250172469a4c8c8cd144e19744498991140e27341f489cf07aa25da4e7c09d1ec21094270809b1e9a025c769837708ea209c41687e722de469c79e82cd05a23cb44e7804504da0a32512d559140f0e8c4064a03935226bc349899a93d7259c4b8869312a9275604d80991e1e3d5444e921b12c52636512869313c923363a3863d2bf9224e4c68893119a27463b292ba919b27444ea874728961de446649d593a227acab08a0701323c5404d8f511b9e26cc4ea83c71ebd27ae06e80db0e3e1c8ca25867f119a1de48c749d581ba036c4d98407037e4fac49149d181323c5404e8a74919b026478a809b1ea23d7c1e389b29127026c7a88097076e0eec1d983ab13a20b4416688931eb20c0c79882ef1199274632e80991e2a026c7a880dd01b600740168f4104de469c3f791b313aa3cc415782ed13a1275604d8f5104de026478a80971dae037406d82f313a30b84860489381b600ac1d583bb02fa3c041d9809b1ea2034404b82d1059a3d641818f3105de24d43258f690d02224c1338f22931b036c068802f005600744c68de113a227544f58689076e0eec1d983ab02fa3c0447088931e4650d41334893805600740c081891dda224c7bb49eb81323c5406e80db013a00ac01683b707760eac0be82c913123c047a083870cc23d7c7be840927ce240c7bc8a0293ab27ac4ee868513c5274604b8ed7013a3dd400e809b005a3da425c89d113aa192c79883b305aa0abc9f9930a93ab27544ee89eb8d121a3450b49d5813a025c76b8f751ed212e44e880991e2a036c36095630b9e17744ea848b0d12547c48c83b70776077c8dc8f2293ab026478a89d5154a24324e8c9eb0d1227426f0ca1b0d1227926e7ca1b01be036c04e802f003a02646e7923b0c1a173c48889f108c627f42248f689b9f026478a809d1ef2281c65ac52b0b9129d62e28f79140d263651180dd01b600ac01683ab059226347a083b7077605f478083872181115e362845694af00d401983748ca71b1432945ef894e17bc2e04a2d8d8e4d324dfc09b013a4ab2441c3090203040405d47c3853a0c123d6c6932b4514ee300927e8a6f476c441419d820a014a0c7ca5714ea04d45164175a99231ac3458c6c810f484433d404b82ea04b4396804b010e063c29d85370f5a04cc3e1858b1542063c09681750096021c29d85370f5a04cc3e1858b137e58442c1960d0e5e53f40ce8aa8937f063c09681750096021c29d85370f5a04cc3e1873506f23f723e1c72b0e5e50343958ac10f861cb4397850708b63aba3e1c72b15821cb456387ad0e2e1d845658379111e1bfc36586ad07aa2a5caa984cb8996040c27685128f5b586439884698b16163c52e418f80961cac3978731031e2984a678c56831f063c025872b0e5e11a455a8591153911a6395818f0e5e164c2ca8d8c831f160cb06818f0e5e012c3958dcf155a165ca7e418f810e012cb0881750b0604b40ce818f0e5e0f6c52684692aa60f5454644698e5e2a743968aaf016e2aac22d84451d5d063e043804b02ea04b4395872f030a063c0c887c31bc21eb48b08e0108d20e8c1cb95131c191eb639587312aa63eec3d647c383220614043804b02ea04b439785971b1e1cd489688a3101e1f0caa987ad268234aa3e1d1611c311eb63b182011c320b6c16c82d31cb21d7674f8e811c6a447474544698e561cc48de8e02833b1d8c972921927b20cd4b0b956c8113096c314408780961cbc39580870112067409a873283a745dc326419d81121cc4395875d14550296972921927b20fe41fd956c81131cac398858f026604c4579408780961cbc3989615010e0f74a684087ac2a1cbc51a85971659012e1da81750096021c04491590e5e1cb42308429014902e68d48474814b05fc16d81b305a6068c75b8ebb1d3e39c47458e59012a138423440898096021c044819d02fe05d42c180a505b606cc16c81a31d5e3a7c7388e811cb2)) (q (ReplayFast.packedGroup 6 0x64242fc95502aa243241ec6c51079064631d80a114062264348819107a6247a0c8c63b10be280c08a80970132064244cc63b10be280c08a80970132226448c81919f5a19ac1e88190913318ec1e98a028a7f1474098853e90bf18ec0e289ea8c7726fc31d885f1132224c1e6892a90bf18ec1d683d710bd2266449889890bf026ca9c885e91330eb44964893812e026c36193e090bf02844e28687139119ae04b809b27c118ee4df81c50142026c4b386872a7225b20e2c3dd038a045404b80990c7607e4335463b86ee0454015801d0c7519ae1ea83db1216411c47c41c58142071434b866b07ba243241ec5d908a6558a335c377022a482231dd20902b1071608a837707ba482448f4115814204540e285a30c7619ac4f1868f143e18d432a83db127919ae0e2863b0142285c34a89e28c7704540e285a301421a4434b868b13ba278431a865507b624c22d1c0a112e21a5c4aa44b98d8e3bc212fc25f124e0f444a4425f879e0f6c49541c5940e045412f89bf0172071404b809b258502e600e802d0171097e4df8115003a00b412f885d055d097e5038115012e026c18181c5a72a0f6c1eb894e822b045406d80d1080e097c13385d7274605540e2812d0972168c1e888851259071608a840701b60344133825f0bae4e8c0968155097207141e680a1138a1a444e541c5822a036c068840704be099c2eb93a302aa0aac09684b9038a168e08a840701b60344133825f0bae4e8c0968155079a12e60508997134223644d184b91372457c39b89ad24320f5c371892b0556280a25cc9a111b24da44d14407873e2032132c3d1135d0646050893d0d2224d208ac0db01a2045404c953b04c104562e89238814302844d981910142224a05cc353055d0286050801d005e00b401594510172034408a801d01b60edc1dd8267012e02640fc802b1132166c4b4411587761d0c08a81df8b361d7a08ac3ab0056034406f80a10e861cac05c802d022a4fec92a855d0766144436087070cd653c208ac0d1076e037c05080b901ba036c08a84092036157ca188516822b02e41db801d0056056c3a180d101160ecc47488cb01b605f4132802f01421cac04e8097005a02641ba82d105aa22642ae855f0e523b7c2e48115080e18ec0ef846103c212e2203c09d013240048048ff32aba401a0efc0dd01b6101c0688265013229040ef8ff910be168c1f388d883bf20f44704115813a025c04c8eef1dc63b947638ee11de63ba427180f303be01a408a89e69197036c068826501363ebc7ff88cb121608f448a48e183be242205cc681017123761a9870691ab1af495d489d8d9243da05cc0b927d6248c1e989b2814302841d9889c91931c843928678913b02844d981918322500c9eb4191a7aa26ca050c0a10322224e5128976910b0d4c42ec09701363fda413d2bd0d6106461db819107560eec42e80db005605f40688097003a02640ac825f104e168e03b85a303060634811485f91ba253c06d80d10056007404c815904be242c09785a39fca3fca0c8c5a30322217690483b701b60344340826683230edc06d80d104be0074015815901b621744748191075605f20c8c59b00ee217c0c88f0490bf025c04c88279196209c24488e090bb00740158159013a025c04c885d104e3ef442f83dd11a9217e1db8489137a037404b802d046a3e3c078803b07564c7c32e866305923ff242ec901076e0f54485483d907a0f1c42e483d81363ebc7ff883d1fcd217604b8fb920023fa441ec187119520ee36380970136535a413cfb31ff502864df80a0838b0f4449641c1812e026c4d240a1814207040e247ff81ba036c41341c5838a1ffa413c80d08011ffe40680b88faf1c8446444b9812e02640fc898912323ea44d4449f81a2007404542e185de3e5a0f0cf910c963e6a0e2c0d1003a0eec04541c1875607041d189cc83830eac1e689b281734f5c4d940a1817202840e083ab1bc107061d58a228173028444980b90382198c40689c9079a26b20e0c0dd005a0b2406d809b01323ce4786840b1e7a20341e3899712fe0fa44dc40b981ba00b4164809d01361da405c81c11e723d0c7a584e1084a197c18d86d91426221496b91ab143e1a4c23741c18cc6288c80d866314260274017801d0136166c4f0846109021a4c7a78f6b1ee60c5c27084252b7902e605c86631446198c1db83b313920f544b640b981ba00b416480b91446406c017801d0b36278423084811e7d02e606e802d059202e47fa8efa8173037401682c90ed202e47a3877901363ce404c8f0d1e7a0f1c017801d13361a24242848114363d1479f859b08c102e604c8f0d041a02747a1842509c200bc00e85b10bd6217c42e91ab107211b424f8481096e117c79f40a181ba036c46680a101721d3c20540b98382071405c816527fa19fc05088cd01ba036cad041c18142233406e80db013a02640f081c10b91078646680a103c2037c06d809d0132274491d41e181ba036c04e80990b96171c0e0c71f0e46568433f40b98cba224c04e8097005e007405c81c11d923c0c0e285ad122207842308efe83c310942708481097247fc23741c58382233406f80db0c1a07843a687d70c36286c17081c48faf148c2cc857c8383233406f80db005e00742b58563038218340f08a1b13a20b840e2845f0aa10b86283898c838b) (q (ReplayFast.packedGroup 6 0x284082806f0d323e6c24584f30f763e7421088231f2a50741978f99263648b47d18f8b09ce0e1c8f248239f263e943dd8f9d0cc61a647cd848b234e1fdc4178822867f09bc18b8f9b1f22078402682ef067e4dfc14747bb9f2606745d88f9504de3e9434c81050366014c0458f9103c2008c01c82e1a89e19748d387ef0fce0a3c16d82e0833b067434cc1b300aa1eea0cecfa51f263e9c7cd8c8b033a3e8424582d9184106767d38c8b1f363e947c98661020a06d40ce8f9103c23084a2a84810fee3e7443f84ef0c4e1a642888753293106760da819c99173e9437e886098433e440f095c298074a9c0b84be3891e2ece23e84271f352ec627e810500de026ca0e832f1f3203b4916831d04323e2c7c68387234a1f3c8b7948914512d3603795de95df028433186611f3a49ec7d342bd842601a41c38aef235e1e348df801305792bbe006800f1fd52b5e049826f28b12ab61868325064e3e4c7cc826f070e0af43e691a4954b3e9c07580d709d213ac7ce8fa308f218f4a9c88c30bda145a53aca7514ef041c7634a758cea3e747d280ef007e1224040879f238a04349b28f9694df10544814a4f82fe061c0be8f8a949b0c3c177926f23dd29062448fa4946f124407c879f010a064c51ac10b1f1d28ce1668f90883f0c7c083841f1f3a13bc1468a330cc23e92146c06f0fde1fcc8d987e7224a05c40b68387000a4e347cc809905b2088c9c88f9101da3e54193828d1f2d28cea2a8a2985b23e42513c015002e05b43e682b6883f041c18f866709d228949e489af08ea3e7c7cd841f09da131402a8fc6944b20ac416912522de05b4511c013056d287e243861b1f41286e0ed81d0942f0824189887094270c4418b8f97242a3e52215c42b2709187692981b50c3a041491f958722264c5ca4c49e3840e278a501c5631f41273627389cd1f4527f600982b490c30b6c7cb433f85de0cfa34dc65f1f3607842408fef10c21a6a4f8c2191f1d27ae049947a93cb3e549c08f8c93c7158c7c549e18cce13a48d591bf08de005c00d49d580de041c4e8d11b139f02847d249cd89c23e7c04e959091d319844e488e893973e2c2b88fa29393000c0079178938b3e2c0c5920a9303068c0d38ec7090e3e82250c20309423e3c8ee819f02423e341078f99082e4e1c4c044a18406081410582091f1a3e8c7cc952d09423e4c19883b5080112862b884a11f2a3e74a9681a31d8e069c7d0848702fe27147d38335251927168d8893b00124c3a4dec01b1f3926e605086fd1f2e0c9c44549af8cce10842748474851b09b4177828d079e475a4d6c0ab040126a63609412934b2a9c07649a39b422686a7e926b0b2e16445564997946a28dc2c38a3e932353ec1e69376931b163c2ca8dc893132ec41e68b9e92ff1b0c1a987c292e324441e883d71805253e4a7896912da00a4663496d993a34841f28cc292d333046b383e51a35253ea078565005225264a48c9b07d6334a4a4c3e907ce32222b2cc9d07d20f9c645455d8aca1574394493d927a2e0c5c683eb176524f6a9a8b8b07ca2e822b7c5690ade09fa49cc4d529e62a6226ac4d514ed24d6a078cc6926332641f58cd0925b03dc8dd492b879a2e4a493ca4f17c5248e4688ab6923f15d439449199232247c56b81331599247e097813116e124665268a29026a290a48ac5d12a3924461ea83db079e2e32486c79d14f20f5452c490b9cfa012c71d49099d8a3adc3338e8a9203016c396872f26c523e602f816091d30c7c3da48e181720c2246cc8d90cc2198c75c48d99d1a197c74348cb80b64562449c7430f8b1b6cacf476d94762d340998aee89ab29bc53843a78e56045435b910d0e8a1d7c3b388cb09aa1f1438386db0d960e9c449855b0b06177c46c83070d4e1ca41d5837d14663cbcab9876d184123661d986b7022a0e9c44990d091a33f349108af49197045435b872b221a1d9c3e284d506160e9c44983b321a1135608184d529fd1f1635b872b221a1d9c381810d29fe131c35686b10c8a0d4ca9743a7822a1adc395910d0ece0e9c3e287072aee04341a694ff098e226614286b08f8b1adc395910d0ece13c437087030f8a180c2e79201081610723e2d1050f8a1072449c72b221a13c4ad593172a851dce1f383e9190d1db6309886721ce1dcc3b6873b193922161f4951890bf32dc68283e51aa5077e3a281de90770f641e68b048c770f5c1ec8ad2880f34cc1e68ce684bf4d7422d41c1852e231a0c8c03508c1045680d92d50dba57bc87a85df0c362342050c115076202840e0939b04be064486842658a464b1a12fc80d0382411c1cf825e8143028413286950c7624c41ed883b0142099434a89bd080e255241dc63b079a0f5c49545a382aa168a31dc8850381099613289670c760f544e2463b84ca259c0e0904707b624d2132c9a90382224c1e889348383070431d883b04ca24f231dc83b01421a5c31d83d1133518ee05086971261168e2ed93a2855705249d141c5813a026c95241c18382028434a8697142d070605089e30d2227720c8c3530381045608a863b014250044d74115822a18ec0e285a2822b045404b809910be07e40c882ab27a5217e0c8863b038a217c4b882ab07a224f242fc3d30322071408a80a1012e00ac00e80990d2e1a2c42f815b02be3eb41558899292a0f4449c4899854a) (ReplayFast.packedGroup 6 0x3e8488584851f3908a67d281e10451097e880805503723e842428f9d084e235a114c14f1f263e4413580e11d8e06747c780fb06223e9406a8f9b067e0134240848b1f2a3e747d081b90116008401191030cba0adc3f791bf0fce201414788b105da44ec7cc421ba24a2222070cfa5029e3e4c11480f71f1e086c10c821d1f163e347cc838701c227c44c587cf224a001c8b787a519861974aed40e1845203dc7c780f91f2e03a406a80e10f763e9c31392fc845321fc0a78f93040608a47ce86630912570418e8f990d36208c8bd80848453053c7c982291f4621fc101825f1f3e025418b87bb0d363e644e391bf0faa159c7c547d5863a0e1c15a80130f191a6e10e82271f1e061c7c5431784be3e7c04a814f1f2608a47d1887f04061a6c7d387d523ce47b403e8f9b1f22001c885865d22da516418b8f9705f23e523eac095029e3e4c035820301d203543cf87a50f461f549e287e5138e0c447cc8f97043a089c11187031f1e3e2c7c68517271a16c430781c7079a090a682cf8d271a49ca12fc42f029e3e4c0748fed2252197412f8f9b0082123c040879f2316469c7ca88818c7a1aa433d425f9fda03a406a84c52926144c9f786b70c7a097a43fc0e901aa03146828fa704523e8c27384e31f3a3e7c43f848f1fda3e6c26286db0a2521fe6828fa7018a08a47d184e71f3a21fc3cf84e31f3e10bc04280810f7600e40208f9b098a4df4a494229829e3e4c10182290456087c7c588811f31341606280cd029e3e4c10184eb19163e8c114822b138a3e6215dc0cd029e3e4c33184e705763e8c114822b1f160e1c7cc487fa3161f1c066814f1f2621fc32e91a7056e0aec7ca80131a0a3e2c1c38f99043a22247c74d0584523e8c2718cc78d523e7a43fc7c7018a053c7c98203198e3e6443f8fa30452087c7c5888191023e3a663c21d044e088c7c78f8b271a222243fc4e3103b3fb47cf414f8406053c40e8f8f033a086410f821d1d8e3e347d18f9901c202447d382d1059a3e947cb8f9101f20c4c01f887f23f6139c2718f9d1f3e19d47f6487f891e12247cd8f9d0cea442a40ecb4d029e080c0c387bb01ee3e2c113822104520b341688f991f1a3e8c7d28f911f2e0c4c048803f0ace3e7424484e723f5053e610814f07e303ec07c8f8f033a3b1a0a7c81d04060b4c1668ec71f4a3e44033814f10fe1e9c7d18809198e3e6418993c51f3e0fc47c5821b1f1e10443f082e11f2a1aa47d343f185a6331c7d2887f1f4620743e383f11f1e08649c6843c998f20743e388238406089c1118f8b271a05b240ec79f029e2d32170c3151045053e7d28c21103a039c07c808523da12442448f911f423e740a786751f4e159c1708f8a903b0b3440e4cc38106123c2448c9d9f36442c7ce481d9f22207461049f1843608647c5918d1f1920761698ec7007e0e1407c807d0f3e1f1c40e83991f4a3e2c92e83f113e23e3240ec21d044e088c7c7881d1f15326e1ca8f9890ff08a4115821f1f160fc47c7485b903220aa3ddcfa10316064c10d8f8e81c31eec0708fa48f7713ac6458fa30452062a070c0e901aa03847c9831f0cc21eec7c5818b030e3e3c10f821d1f463e643b5838705761fdc40f91eb0dad1eee18f820304363e3c07b819311d221fc7d040e180ce01dc10182e101c21eec7c58f990442086c7c68f8f012203dc438880110b5322e27484eb1f3a157c7d1487f8912159c7ce42e185c208747c7887f030e2d361698ec685c30b4c76382e101223e3410c8f8f030e2d32170cec71f320c8410182e1030e3e3c16882cd043e3e5c7d28f911f4603e437e803f09d61daca2091fb10c6122424786d71f3a3e6c32e910a85c33b1c7cc8321169a3e3c10c821f1f1a3e8c2758c8b007e3e4416582e101f23e5a645c21f1f4613ac19080690406459c07c8c2185a23e5a5a6c3f11f4921fe169822b1f4613ac1118f8d1d8e03dc070918287e30b441f8481da3fa3e321f8cb4d1f4e3b1c07b8f99040603a40738f97062610445d88385103a468c3b487f110120fc48ce834105da1bec47b86f91f2a19d41e38f9d0ff23e3443f82251f452ec67638f9908220c4c07b82cd1f2200fc8f782ef1f2a43bc8708f9d0cba1aa498f8f9e969b3b1c07b8f9905a23e5c37e88b1100a2bbe16687a323da3e4240ec0f7082220741f9487f81ee080c24484e70f720c4c1658f9690b70b447cb841110471bf41a042e18122080c17091e88f77087411382231f1e3e2c7c680f7030e460a070c0e901aa038476380c306360c8418a8f951f323e5ca0e822704463e3c7c5938d030e0b2c5108f908d37019c18f866122da21c400394828d3301d405080ed27220c3419883271f2a3e4c7cb826f15de0adc3fb881f255d18760868f968843122406680c3061a1094210865d029e3e4401f904501011086061931f05c300fc51942b986260c847cb8fa7021a13cc90841b59f36108434d419d85a63e940828f93033a1a647d081b524a60ae47ce8bb110b6014c7ca802300723e440f0826f05c10ae634c8fa10c3a3e8c9298f9b033a3e4c7d280a100de198c240842109ce11bc416916f234e3e5419782b91f16086cab642b99f263e9433186991f42494c7cd8481084218747d184e708de20b48b791a71f2a20ac892819d05720e1c7cc821d16990ae615c80132b111a660ce8f931f4a)))) (q (q (ReplayFast.packedGroup 6 0xd047cc825f02f2102a16bd2052321097e015802500a608cc07680ef06823e6418c8f9300d604847c68091024a048c0648e1d0ed21ddc3bc87291f4608443528f9f09c616c406788190bd508ce25083411f320c647c981211f1a049402987bb1f4e13bc27884ed1f3a3e8c2e48f9f0cce16c41198ec701f203dc7cb8f8f083207847d0848704be3652119cf8d09da3e7c2788fa30b6213bc7d3819d03f219f40ce8f8f01f63e5c7c984ef1f3a199c5aa823305ae2ae400a8f9089430d047cc84a3072e1282251c4ed02423e3404880c909be0c647c9806b0f7e20fc2b98f9f09be0244064806b0f7e20fc47e84a30b6213c47d144a389be00cc00f84a50946108c25b845f1f3515ce26f84fd09fe13e47ce8fa31f3e16c4454441f8fde0b968d982e48683107c1a087bb02423e3418c8f9302460494403806b1c3a15cc39486a70f6d0d0620f87bb02423e3404880c9041e0c647c9806b0246049440387bf107e0d043ed810f1c3a3e8c4118f9f0b62258c1e38f950d4e1ca425284250aea3e72411cf8d00d61aa43dbc7b71f29201e70e88071f46139c2718f9d1f3e206e352891e900f38742b88f9d100e13847cf48078d4a15cc39447d58ae23e721a0c0330246049420f81211f1a083c04880c906323e4c03587bb019e00ac012805309be03b440d8fa3100e1fcc70e810b244a3e3c7cb841106821bec3ea8f9d09c23e7c411865d234e216e3548f9490471be435287750e511f5670e87d4903738742738f9d0fab4beca2747bb804a00ac02980ef2395107e0908f8d06323e4c012802b00a63e9c20f80ef01da13bc27884ed1f3a3e8c7cf85b12792216c450441f9f4e04847c6820f06323e4c03580910192107c19f91af235619bc7ce86670d572d6c23a466f80664bb220fc74d024a048c70e83f38c7a1ca219fc123024213ac2748fa322623e7218cc399024a048c0188e1d05920c647ce83218cde19dc39443199c3a0494091803105920fcc7d3865d02423e3418c82d31d8e13a427684f11f3e3e8c7d284250b6212249e5846e86330094015805301da29dc015802500a603b40778125024600c416481211f1a032470e83f31f4e13a432e80911f4a122425091ac819300c470e830d067e0c847d3841f059203247c58123024a0fca064c02b061a009402983211f4e00c419f841f05921bbc07680c9021e0c640838ec702da1a6e0c38a34863300ac186802500a60c847d38031067e107c16486ef01da3e9418c8f9d018644943d286198216041c7c78ec7030e1224042441f867e0b447cb831319350c6619f8e1d06323e7c20f83211f4d107e018890f0d4a53da190c41f067d0c6619f861919360dcc70e832106323e9c7ca86a72a2119b6012802b020e489a30cc49b067e0c3401882c9121e18f498986b50d7a0baa20fc31518410fce3369554867f00947c98317863e3e9c02984f314250c0e4c2877a8577085c25083971f310ae63b48f8f040e0e1407780d11f2e014c0c383951f320ae420883f315de206a00acf9304d63e7400d87f30fee449441784e90cce05fc23a8473002a0aec0a78fa2857705fc21e8f8b034a3e842428fa4851b0ca48e5407f81ee064c03f425f8d96119c33e41e1834246e20a7c8611f4a053c278810703c23e8430d85172b0e1b0419b8706829f01bc278810700a60284076830d03c23e840ce8f8f13c6053c7ce8333065e3e4c7ca8663234e158c12f41e1820e13c40a78f9d033a3e3c03780531f4a028424280ed05b63e5c07d81e113aa0ccc1978f991f263e5410484110cc6469c3f991bf0fca201412192452b8d07867d28f9d1f4e197c7cb806f020e014c05080ed061a0784ac782cf05863e541818f9105de2efa0f0cfa51f3a3e9c32f84e9033a3e3c7cb80fb1f2619f4ae08aa3040e0a320a7cfa5029e008c083808b03c20a360d18f8a83c3053c2138f9b00a6157c7d0848b00de13ec017810701da0c34011808b086606747c782d905b60ed40f086571f2e34c42088f9913aa3e9c0ce8f8f040e0b4c16c8f931f220a34a40414f89f601bc0299523029e3e4c7d280a1020e56ca147c3870c32576a0a7c19d1f1e13ec2b88f8b040e548c32e806f00a6041c0a78fa713aa3e947cc80a1070e03b40b8832f0f9e3e54114d16f0f81053e0ce8f8f1f16081c20f40e18046022a029c0531f2e038407ec2db1d8d014e0708ec7029e3e4c07480d50452145cae685d500a60a3c15d8f9905b2068c7c88f8b070e03f215dc22b033a06e4314428f82fe053c7c98311040603a406a81a304bf0a347c5405381d2035411485172b9a17540a78f9306223e940708ec72202022c02981e12bd2008c01c8f9104d6097c15b87ef0fce0a3c1778f950d76137435486ab1f4e533437e8dee84bf1974331833e84530384763819d1f1e03ec0a78f9306223e94035820301aa1bec16c8f91045209ac12f910101160784a29802313b62a8418b8805100246fc43882b70576197419fd1031f390c5e7c780fb029e3e4c18888b106823e6411a822303f22cca12fc14f1f2603847638fa505b23e44135819d1f1e03ec188806b040603a406a817f03463e2c12f880511623e64111822b1f1a3e8c04891af051a0aec27182b71f3a3e7c32e8fec84bf053c7c98311233246fc15a83871f32088c68242298df63e940708ec70452440412f81b928c2) (ReplayFast.packedGroup 6 0x3e2c106809100d203243de87bf22de20bc00d434182da3e7427481211f160834064809102de3e4c3339190864305b47ce84e902de3e4c33381211f16083404880c9070a464416bc16d1f3a04847c5810f004a00ac02980ef01da13c42768fa3131e3e7a0b7c16d1f3a04847c5810f004a00ac018805302de0b5c07783f11f2e0c94908828d244a0b242768fa71f460e147cf8fa50cbe263a16bc1bd02de0b5c0908f8b041a02440b68f9d01920c847d382d31f4a3b1c32f91f6864302440908f8b041a03240de816f05ae043c018833323ea0b2216bc16d1f3a048401884e91f4e0ccc1648373083105be0de812102da05bc0de82d706620c840908f8b041a05b47ce810f004a00ac02984f32ada3e940768f8f0c32041c3cf8ec70f8e47e2190c16d02421eec0b742d785ae3e92172c1211f160244106810f01921e3216bc1bd02da3e740908f8b004a00ac029816f06661eec16b84df01da042c30c810d020e3e3c3cf8f971d8e1f1c8fe8187070a2ec216bc12102da06f40b783330f7619740908f8b041a02440b68f9d01920b4c8fb8ec682df556c46486790e4604aa0b6c1211f1601a40648e1d02de19bc32e816d05ae3e4c33a8fa71f4a0b947c68091041a0d043de880910c60c847cc82d11f2e1bf417083e90dad0c860908f8b00d205b470e866f05ae3e4c1728f8d041a03240488fa50cea3e9c16186770cba05bc1c280250056014c4dc8320868319bc16b8f9305860094015805301de489a190c40b0ed21dec36b84fb103e03b407787be85cb049c094832085af0b94763866f0cba05bc1c281211f160e1c1a08f9901820854103820d02d23e8c7c78f8d082e4e047ca91a723161e7c042855f05ae3e921a0c1211f1605bc1c38f99019219bc32e816d067e0e14029834125b63e5a20cc52f02550d060908f8b02de0e1c7cc82e51d8e19bc32e80c9021e0fc41a084171f1e061c93b9570868319bc064816d0cba04847c5816f070e3e6419f838500a6100219fc327065a3e5c7ca83f113d50b960b781211f160cfc029866f02da04847c5819d1f1e081c336865d064e0b0c1968f971f263e541f88ad682db05b4763816f02423e2c172833f9f320e1c18cc2d31f250b960b68ec709be19bc012802b00a6041c0769391066a2a920b6c16f070a04847c5803100a605b40c5818719163e3c7d3890f1f260e1c7cc8335271105b617280c5019619bc32e81211f160324087808502da4494ab88f930cea3e9c7d28c8b05ad0b9608780cb02424a247c542b582423e2c012802b00a64b040868f9924220e1c7c94233819243847ca809323f505be27781211f160324019801f00a611f432e816f1d8e067433681071f1e022c10382c302fe300c7c9416f84663e5c019852f08fa04847c5810f00a638740b7855f1f4608540b99125056a05fc0c38f8f0216189c28b8511257e098215ac3f10cba04847c580c91c3a55c47c983210cea049c7d38f8d09d6460a0b7c2331f2e0fc4019852f225204847d0857b031605bc89287a525323e92003d57f000e0ad20b7c1211f16043c2af818b02dd09be4e49190846704847c5810f006608cc192832706463e4c7cc8f9508fa1974a1d825f8f9a1f02119c02b00a6222a107c2d11f2508163ec91bf04de04961c382b4824303240878e1d0242048c0928f8d012208cc102820f1f4e0ca419a832f06663e5c7cc8f951f260fc41e3806b04be3e742b88fa310363e7c4b184e32311097e119820f1f4e0ccc7c9832f1f2a09bc064825f056e0b3e3318fa484bf08cc1078fa706663e4c0908f8d066a3e641978f95078e09bc064841e841f08cc1078f9706460c947ca8f9304be1fbc167865d234d0b3e12f87ef0466083c7cb83251f260c8c7ca826f137a08cc075924284bf04847c68233041e3e5c1938f9906463e541e383251f2609bc06482e4841f097c7ce820f1f2608cc0758033058611f212fc20f1f26097c763806702423e3411983311f320cac7ca83f1040a035c04880c9021e014c27487bd13ce20240ed82cf081a10449708f8e859f0fc41708fa484bf04847c68233041e3e4c1988f9906563e541e38f99033a3e3c20883f10ff60b3c7c8420f87e2081411980eb02423e340488033041e3e8c275825f1d8e0cfc7ce92b507e20c6219fc3f10cce0c66a358a2884bf081403581211f1a024406491af23561ef48b7825f1f3a199c00dc4190035097e10281211f1a0244064823301d6097c7d2856705af12447d0425f8f6a47ec32e821180822eca107c20f09d21f52107c06b07e2081411981211f1a024406487bd101245bc1078f9904223b1c0ce8f8f11621bf47d24211840a01ac0908f8d012203248d785711f3a097c4f0420f865a3e54137801b0fa9081611980d702423e340648025005603041088205041e3e8c7c78f99223606741988fa71d8e3e4c2b88f9d11ea097e2438a02846700ac0128053046603b451a825f1f4e0cfc0908f8d040a0d0412f8fa700560094029823301da03bc18c8f9300d6024406487bd10c60b5c36c434189423e74119803325690b5e0908f8d040a08cc2508f9d00661da495a83191f2604847c68091019200ac0128053046603b4077834105ae3e62250c25f1f4e00ac0128053046603b407783191f2604847c680910192199c274810b1f1e081499186aa8833005c23a425f80a6)) (q (ReplayFast.packedGroup 6 0xfc400d80530f4646fc042800702fe062c1c2817c839b3e2c10989c4838f121c2468c9c818b442c7cd40c381ee3e3c0cf80c301420fc47cb805300ee06ec4458f9d091203bc038828d1f4e197c912801b02fa1d442bb87230cf22a8a061c0f71f1e014c0e681e08183071c7c580a107e23e5c02980770376222c7ce8489018a0304061820d1f4648940398f930cc6289c512846e841b071c7c580a107e23e5c02980770376222c7ce8489018a08340c4847300e6198c7c9420d891220ac41791250f5210f40028082839b0fc47cb80f708363e3a0e3c0f71f1e0fc47cb805302fe062c20d91b883773b1c1f88f9706520c941918fa71f263e5433091a70fee20bc0dd8f9d091224ea0ddcec707e23e5c1928f9306523e9c33083231f2a469c3f98819064e3e6407b8f8f0376067c0b7c01b00a605f42b883851f461dac45083f50b5a05ba0ddc0f71f1e0fc47cb80531f16106c0dd817f2372062a0ddc3f11f2e0c947c983271f320ca47d3866101820a3a0c4c05301de02841f88f97051a3e9c44580ed1f3a13b40b684251f3d05ce35e830a82df43b47c6416d89123fba0b5c20b2789053e30884110485043e086828c81fb3e3c7638187018a032c066810f00e603f47c98f97029e3e64537838522f9053e06280cb00e60486a458f92821f273c029810f0652489207ec02500a601cc07e8f92821f3e3c7638f97004a061c06280cb09be014c076810f1f2604847cc841102da0e1415c814f0c1e186c994816b04863e8437c80050fc619d43d18f9d2baa01fa0a7c3851f1e1044763802502ca032c26f80531c3a18340a78f8d23c61f3c3f8925b1f2a1a9c1c8942882db3b1c0c38bb11f49053e26f80531c3a18342358f9f09c23e7433a855f0ade053c16441219f1e3b1c08781211f25053e7d081bb26ae0eac4d1412180a61de4012918e821f009402980fd910e523c1c2928d1f31032632e9570804b0ccc19a8f93291e3e6200dc0531c3a00ac012803302423e2c0b68f9d00363e3409381290192137c27484e709c23e9c7d18f9f0b7e12d435287290eea44142358f8f0c3652c47d0833306520cd40c48f931f2e3e640a7948f1d8d032600d8f8d02423e2c064810f004a00ac02980fd1f4605cc0b78fa7038e13fc076810b2462041c7c78f971d8e061c462416f82da3e740e68f930cce03f47d18173041a04847c580c9004a00ac0b7820726363e3a0b9c1cd1f2605b47ce81211f160324119817304be3e9c33382bd1f320cb47ca91a70fee20bc9e489af1f3e43fc7cd417381d607347c980fd1f4605b47ce81211f16043c06083f11f2e0ad4194832302e63e9c7ca87cf0cce08a212fc1cd1f2604847c580c9021e0cd41978f991f2a084c1c3921e846707347c980fd1f46006c7c681211f16032408785bf1f3e0254119825f1f4e0cd47cc8213240d097e00d8f8d01fa3e8c2df8f9f0b5a07347c9816d1f3a199c9e6423381d603f47d181211f16043c06083f11f2e0ad40b987c91072097a0e6c23306563e5404980c9064a3e5c1f881211f1601a41988f99042646bc8cc810f039a3e3c4448b4c84bf006c7c6816d1f3a16b42df891b1f3d07360ce8ec704660c947cb83f102423e2c1988f9904260cac7ca80930666035c07e8fa300363e34064810f230205fc0c5923f039a236c882423381fa3e8c10681211f1600940158053263613c47c780ed040e041c763818701fa3e8c00d8f8d02da3e740908f8b0192043c8c087b9012a120c7cf8f9b0b7e43fa106c0250056014c077917281fb08cc0b68f9d021e04847c595890fa220bc07e8f93042a0324168820d1f2e11b41f880110f1908ce07e8f9302423e2c10a816d1f3a03241c282d11f2e0fc416982cd041a3b1c7c8803f01021ea411991fb105e19749c9420d85a63e942448ec681fb0b947cb816d1f3a03f47d3866704be04847c58053041a0b5c1c2841884bf04847c5810f06460c9c7ca8f99070e097cac440fd85ca3e5c0908f8b042a0324087805306521eec0e3878d01fa0e141c38f8f276a3e6207ec2e51f2e0ca43dd81211f160854064810f2302061c07e43218cce05ba172c3f1041b04847c5821502da3e740648205859e05ba0e3c093012a331c7ca416fa64656fc23a401b82de006c7d380250056014c194920d003613cc7d3416f80363e9c2798f9707e204847c5820d0192024403482e50f7e21940b78f93040a0e1c7cc8385038e006c7d38053251a3e8c20581211f16006c7d3820d006638743b485eb0b5a16c47cf84b50d3e131c3b342e582423e2c0b78f93040a0e1c7cc83851f2e071c00d8fa702da3e7402984e7251a3e8a102cf97038e05bc7c9816d1f3a04847c580250056014c1028f9905ca137c4e680ed02163b1c4438f8e85cb3e5c1f882e4840b071c1f8816f1f2604847c5889f02423e2c012802b00a6137c076810702163b1ca478f8e838f0fc400d8fa702de3e4c09081bd2ab63e2c106816d1f3a03240878053066a0cbc7cc8f95070e0f1c10282e5038e139c2d68fa30dea472429791c2803705bc7c981211f1608340b68f9d0192199c274801b06423e5c1f88341070e0cfc7cc4321803605b47ce816f1f26199c0908f8b06462ab47ca401b82da3e740b78f930cce04847c580530642006c1f882d71f2e10661c392db1f31006e0b68f9d09d205bc7c986670242) (q (ReplayFast.packedGroup 6 0x17a42758fa70dda3fb2008cf97004a3e4c188806f0f3e20948c58011059e0adc00b8470802301bc3cf8f97004a3e4c18880151d8e121c7d082cf0ac600447d1406f802a3b1c00480ef0036014c037817d02fe2604042406f802a3b1c7cb80251f26002407780d301a2006c70e875100de3e8c2b585631f42121c0f08081010a3e4402080c104f610ac7cd406f86220024273806f041628d2037c00901de0812012c01b00a600941cc817c804b3e5c00480d7002a3b1c0298e1d02ee00947ce85670ada15d42b88fa104fe3e8c164890f0cba3e9c7d284eb062a28dc37e88370dae1da43b592871f3100960bf800901de005476380250f3e2904042402582fe3e5c00480ef002a3b1c4128981059a56347c88f9f23da05c432e847309d23e9c53a885a8023139c412800901de0054763806708ea0044085820d10e1002601280091f3a01d403780c31f260c4400a8ec707e2019c02984ef00e23e9405080ed065e3e5404980cd235e27ac3d1865d262a0312066c07100123e7403a84ef00a63e9405080ed066a0332038cfa500e23e7c04a8fa700123e74277802500de030c7c98311002a3b1c1f8806700a61bf433086991f3203349f6904f23220fa440082e0819b3e641098217139501c60048f9d1fda197406180091f3a01bc7d380711f3200947c98311002a3b1c1f882bd1f16159c2b88fa11f46085c7d2849111d1030600d805302fe0e4c0be407180123e74277802500ea0054763806f01863e4c1f8805327223e547f6865d0182469c56b8f9b231601043cf957f091a3e842b3855f1f1608547d1402580123e7406680251f4e139440e402580a600247ce8075019a3e9c2728f9f2336137c03780c31f260c441f880151d8e01c401281cd1f324e4455240cd819a3e8c03780c31f260c441f880151d8e01c401281cd1f3200247ce807513a1033603780c31f260c441f880151d8e01c401281cd1f3200247ce807500a613ac2718fa71f3e0cd48cd402580e23e2c26f80091f3a01d403780151d8e014c6458fa7019a3e8c2718f9f23363fb401286e724823e3a066c009045101c60048f9d00ea0054763806f01863e4c00d80531c3a01c40be83850ada159c2b88fa11f4613ac2718fa71f3e3e944e7842f233612441978f95242e462c3cf957f262a00e47cd95010a42442a038c0cb00123e7400a8ec700de030c7c983f102fe159c2b88fa11f4613ac7d38fa5139e124492880071f321f8c0cf814f1f1d002603880cb001101c600a8ec700de0fc40618f9306220b3c0c48fa480130334038816d09c2139c7cf80091f4505b603780c31f260c441f88204801313c400a8ec700a6466c0048483143e05b2004c06f01863e4c18880151d8e0fc447a8fa71f4a0cbc3318f95234e1fdc8c5882f0f3e11c4004957e819b119c03780c31f260c4400a8ec707e23e2c066865d02de3e9c7d280a1091206242738fa301fa187c0c58f992236105c90994912465062e1c395db0fe6462c892879f28760014abf416f80de030c7c9831107e205ba066c06f01863e4c18883f1019a3e9c0b7c4e9064103367c5806f01863e4c18880151d8e014c7d284f30cc6122442b8849117222d47cf8fa301fa187c0668f95234e462c3cf931502db3e6c2628510819b277caef40c381860cac7ca83331f4e01bc1f88fa50dfa0b348db8f90818354e406040c380e6014c8cd8f9f019a030c7ce40cd80e6014c27780cc818701cc02980c31f4613c4066c9cf01d9030e0398fa500de0fc400a8ec700a6028407684f31f4e197c18a88b9057608547c5406f80de3e5a060c4c50a2501be0378fa48107293c7c7406f841e01bc05080530cc2198c7d38f9d065249e2037c0151d8e01bc038807300ea03047c98f9d09120b547c8826b007e02043cf882523160adc066847280df01bc7d380a1002a3b1c029819d01063e4c33e831f018620a40768f9503760c9c04991a71f321fcc8df918b10321e7c0b6808502fe05bc7c5818b04260e1c645826e82db005476384911f42157c64589c71f45020e0ce806f1f4e028400a8ec70036014c908847b1f3a12242768f9f084a05b441787a9058a0b2c7c8803f036a020c060817f02f906760ce820e836b00547638489007e137c90e419d80de3e9c05080151d8e014c18f80c3105203b47ca81bb234e462c3cf819d1f3a13a40c4419d802a3b1c5f180151d8e084404040c3863e028400a8ec700a603ac26f80c30312222c7ce418989121e1a061c0151d8e006c02980c10312030c416817f22de4ac40be406f8142014c087401590c20b647d281b51f4e0284037810700a6005427780ed1f220c647d286fd061a0fc40ce8f8f0cc209ac15b912f237e0bbc4028f9511620cb47cc41b59f4a0284037810700a6005427780ed07e20cdc0ce8f8f065e0cd47cc841105b21fe200ac1071f4a02840ce8f8f00de014c7ce8233002a3e9c27980ed06660cbc19a8f931f2a3e648d391bf100a1f8451440159f3a3e9437e82d91f2206d488082d3002908ce0838fa5014201bc02986630cbe3e4c7d38333239508a62af8f9c841b082c7c74171859a3e443d38809041a3e640b88f8b073208a20b8c79f041a3e641668f910f4e20243e3821304520e140b84229a1c23e5408587e11f1d083606b82cd1f2203bc029839521c229347ca41e1807e03bc04040078622) (ReplayFast.packedGroup 6 0x4b721fad551096203b41f8c60312290e6637693130d6a1af447b412382460dd21cbc6b30d5a0cbc37c43918bb21542147c54d051d0d061d483a102b90cfe31a92c684cf0424133432b879e2db2193c05f0a9a44cc0af432586620b22191c3d315a50c861e78b9e86331ae432d431786ce226a187c60105cb14ac99c42e19b0e163c55042d7a952362c2228dba859f31e41e78d228597061c50742bd825e04cc58d42bbaad257d437542b985722b441e68ace85730f5c915407580ea545a15ac1d103ae08942e0428f80be4194230428d804200c40ad427d806200d4a1f845708c109ee61a8275985a1124617426f80be4aca134c3812731097e3b6825f026204d4533425f956204bc62942438dba238a120c4e708e908ce940877e84530f941f58d3884371b0c50c421180ae42e2107c0ff00ae02ea106c5e112950816359830909f213320e3c6b70d7a0d82004c0090cd2071c34a868f1bdd071e33481c71be907862f98914839b1aeca3641c78c8e19a46fd41bb81061a5487941b5806a0bac1978300833f06bc4c1419d8d8626a20c5ca050cad062643b880b284a193a0b8c6c3053e412a0b7c6dd0ef905b635b95e12a724444a2e416b8dc24ae20a7d50907050486224864c81fb115412040ef82a20e0a069c6c90615033666783d31639032e67083cd1a590326019802302b1031e063813102662bc2063cb4f025e3152062cabd1b9500460088fcf1f8a0bbc7e540c38d8e1962060c7150ecd024e1e88c0c810b0f3c68940838d2a1942038c4ad25bd01be36382a12929014e19a93b88037135449c83e907d629e200bc1e32be1005608883872ae9004e1c388950f9a576a008c01121460bcc842401185ee0bc4840400f84465512006c3290e060d82004c625126618cc6d940078df213e435940058d764c4a001c00d1f260b440038385001a3e4c00a8ec700063e5c18a830f000a3e9c7ca8f9d1f4a4384210867328ba3e7a003c00d1f26001c7c580151d8e00447c7818700060024077801b00a601bc7cb830f062600147ca8f991f3a3e9413e8489010a003c3cf87b11f19003e9df913b21da17444d6400d800600240698316800b000c1898f99061e3e5418a8fa706223e4c1ca90ee800700240858003002a00347cf8f8f00263e740038f8b1d8e01c47c980050f3e1f1c8c58fed0cba288c444400d800e3e2c00a84e509c60032002cf8f00e23e4c0038f8b002a3b1c0c38009002e000c0098f9d01de01f400780051f36442c32e821b2ae101c651980071f160054763818700de3e5c00b800901de035c02991ed0f4e20240388f950fc229347cc40718f4e20243cf883700de3e5c00b800300263e7400480ef21c243bc32e8fa71f4a1bf417088b1081a3e64a6387690da501be0868008802f000c1c280171f26001c7c58009002a3b1c085810d1f1e221c7cb4017870a032c0038f8b001203bc00a8ec7059a3e440858f8f030e516c8f64013800e3e2c004801509d2139c085800d9f4e03f47d1400380063e4c00680071f16002406b80151d8e014c00981871f1e0e549c44013818600340018f93002e004c7cb80071f16002407780151d8e019c8b38039000a010401f91951f363e441c28070802f006c0298e1d012602540488f951f3e3e3413e913b21da1af42dc87668007001c7c58009002a3b1c34d800d000e3e2c00480ef002a3b1c00b8f9700de103400187a50f4e105c3f288091f1e0cec10383df1259000e00480ef002a3b1c03e80c30006020a037c00d000e3e2c004806f0182020a061c009000e3e2c060c2071469020e00b8f97000e3e2c00a90bf1d8d01be0038f8b001203bc00a8ec7012602440638f951f1a24fc8be4017801a001c7c5800901de005476381091f1e081c8be8385082a004c049809113c9004e0038f8b001204247c7820701de0054763806712e500360038f8b001203bc00a8ec71f32084c0068f9702123e3c0c381211842003600480ef002a3b1c03380071f163e64109800d235e46fc8cc80171f260e1c09280132875005e00b80071f163e6410980151d8e019c00480ef001a21c43cf800f1f3601bc01c803f1f2201c613a800901ae034c06880151d8e006c164865d006e54a42138f9f1f3a22e47d2406f802e001c7c58f99042600547638067001203bc006801b00a601bc8b3400f802a3b1c0208070801b005c7cc80071f16000c007800d1f2201c43cf918b024a0b347c94071801203bc00a8ec70036014c03e806f8216020a006c009146a0054763800d000e3e2c00480ef030e288200bcf990012187400b80911f1a00341c280071f16002400a8ec70036014c0858f8f0822286c8ea402585da23da00bc385000e3e2c109800901de0054763806710e246bc3ef9199000e3e2c1098009002a3b1c00d8053021604347c78f9723fa10447c68a1b125900460858008800f002408680111f3a159c2b685751f42001c3cf800901de034c06880151d8e006c70e810b1f1e064c04291ed00fa071c7c8803908f2453a003c0111f3a159c7d08f97004a3e4c18880151d8e002407780070216005c7c781c70fca064c064400780223e742b380151d8e3e5c0128f93000e1f8c00bc26900223e742b88fa30ace3e847cb80251f260c4400a8ec7001203bc033810b1f1e064c105861102d6090c7cf840d08223e641cb94c70ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f437686b4863700244c28aa30ed2147422490a514824154862849d15620f1c1e490b70ef21ad4866862b0c860c6c0e995232186199436c95ce956333ac67387370bd617dc6714a758d7a1acc38b876694df2a9466f4a37949e3392350ca3714de1cac8a186a10ecd29be51b8a6f14ea2ab666e83d1176929d651b8a6f14e92a9e67083d1177129d653a87471f0529d622d8009130a29d4551ccdf07a22eda53ac44911d61a8446d46d9a58a1b621e2cce91b6636b41e287370c5a074a4c2c98519c929be35e8861001229d45378cdc94eb1af4430800908b629d435e8aa314de337a552c3cd1a552a8e35e8a77889223aa53ac00919ca29be3b38e63077e3a92527c3cd1a6129360818512946f0cb451b87610d7a1d241414a41a19643142d89054946f4a5c22d87670e2e1ab43bc86ed00123aec7318ec31d5e16c46c994bd1b0528d62e784ad2bae1712519cd8d297e36a2514c0190a623b3c01b4a278e52289600c92489447126c25d4a218be21dea50fc5cf24e9286e2248d2a9427190cad44a0f8d6e560a501c74926ce54b4a1049fd8b9e12b435d93390b8a43e429981d093e317c431449ed8b96160c3d549eb913a2e3a4f3c6010af5062e00c818a93cb1bb4a1749e3aa960802226ca9f0be22aa21c8c44d0721266600c81512a19254635d85d5267900664cc8019075a25424f0c5df0111277e30986ff0bbe52d24e4c9c9070524de0aa89370e4e578a4edc155126e1c9c2a949d58e7a0fac3b8416982d2085c9e744bd8bc212f24e7c9cf070527460c381811bfd273e3938704939b0554af149cb8b9a4d3a4e4c7270aad271e2f6942093770a7449b4821816e034a209c821082526664dd8019079a26624e2c6c3267926f60e68723267126e631686850c9926be12b94de9353017ca33498f95b246845bb498b95b60f745bd432387a20c8a4c2c3d11779260635686b3065e0a0a4b9c3df160925c62ed855885770aecab488da92d3026478f412b8e321c6c095496384f631442218c4492970f3c5c949498ef6102a49fc3cf1a3916ee2dd84f7086924ee1f58cd6927351dcaaf49338e5214c62998531006d24b631b881f072d248e3bf80530c51083639d820c8f9f42b41ea87ce923f111425d480587a60f3c579449981aa035c2f884990f0118461c3919d0626184440241dd83ba555c468491d8d7a191417486ae9237186c28748f3813623ca47ccd7b1b72111c6e0481d81aa03a428b47f3903a1fcc58a48239046446247ac58b0b0e2eea478c7650d6523a60638a3d026a29a2471cbe917da1a145f348d783f208042e8952a91a300f407b818d00f922e60868516916b1c9c2938529296624da454c449215e0482453c7210e4a19ea450c2a10185227e344862d25510afe1748645057d22561748286800b12b400241d5912a0754a438c4e912b2974531858514c107562c98589185d04a60eb81d5203204a401980e9111311f42c04887844a07522a7c54f233e464a43fc88519d921ae2c3895e90c31bb4989485b843a57d2424c4f9096920fe150835328a620de334830a905b1d242fb877f27b20874119482b91a2248c5a9812f18b120960bc812a9047548ca48481f8de24c4a40ec7f324452066149829f006d1fce3f988191651206e89988f890330fac57c47db90321f6c52c4819825e04c460448158a464daa403c8072c2604c40978c56900f2ad451f813514d5079e2cc81e727dd1fee1f483e717dd1fe6a998c168fef404ca5c47f387ce0f9458047f1a01655e481847e5872615f23f1c6370ca91f6e3ed8b09026628ba3edc135025e29fa3d5c52b0c021eac3a4930d0af51f566b183cd1a2d1f3e1ee8b18824b0c44135843d02491f366f58edb16c11f263de94208f83358c1ea8c6c8f7b158c98693668f7725244b441e7aa7617b40f347b98dba14ea3dbccd307b22c3a3daceeb079e0f7458847b18d221a5c67287af87a62cca3d4c60927391e9637688c28f470ad42e3478d824e075a3c3c7210ef505361e78c5e827f04fc0a68036873318f41cc40538216014a092c31d024909963978264840f081c496476d8d6e566a375c5a32761195e32b881488ab043422a46e78d9241f20d7c1af22411b5e1768970801b043400646d38bb252da2f7c5cb0bdd1aae31e95f2849b1684126469b86ae56da31fc74d0c7d06160c2959283bb0774ac546998d6e5602039c0732b1d19de361902c841f17344f641f183e2083a339c6b925b119be3a48aa68cdb1adcaf042218a4657aa0ecc22103b119a60818e6a8cb714acaa846598d6e543a32bd2ab295d18ce1fc94848c4b176c84a4431884e10c42ab461f8d5a1acc27e88f08c3b01748a74619835a260a308d199237e27f4983460d80ba00dc0ac9399055e1144ace460584464e42301d1112a764a7a2f9d4a30ca117ae22485872bfd16e62c8861310d221ac43b88a7207e507a2bacfbf0eb515ce36192f48adf046c1b4456b87d64072290c60525d513ee2f088de89ab1a54a0b8fd2899b169c48e44bd8a3a257c2da812d28bd128e24d84bc8113175c04444a18fd21eba239c58b288911c611181d480a713cc029418b852e062a237ce5d0a2506460308191055d11b6047806701e251e222ac4f325f910f613582f701ea011490744258416082445b4421a606171220fc41901da181c9d344198c0a) (ReplayFast.packedGroup 6 0x508a1e1cceb19ca0f0c64085f10e7225cc2c1808913d925ce9368ef88bd327ec664818512e61b9c2f4497399be061466e83a112e527ae2c78a7492e733942248ceb0b660f0c2f8802913ca339a42ac8551609150ea8a8cea830b27ac0c2854312e60c8c0c2854313d625cc360948d065525ce5c789730d8252344644a13876a29ea4f5c1850a86241c50989ea94ef0f4c59c4a4f879e30ea509c4c710e927ae0c28543120e2c141ee84c7180926e624d866c920f006444e835310ba501c38b87150dba05bc3b682e723821dea2dbc0b729ca07fc24d85b6898f2714263830291bb0f5461a478387a62cda195c3d10655150e2a183b70f0523261ed8c0490eb0f3c84b485587ba30123c1c5430e56061442a878290cb1aec3584855879a19941e9889d162d1e0e3958cc910760f5c4f54543830a150c66f86a387a20f3c1e98bb7185e1a8c5964543830a150c3c187d119d51e0e2d9878307a20f3c1e9869117821fdc35190908b6733943488ce88a87150c0c288650b661f461e883cf07a62f0c61d86a3167116ce0c285430fa221941e883cf07a616cc5dc8c310d462cba2d9c3d3079e0f440c2851d0b6625545b68ae5016e227438a885520c230ca42ac01910a916ce1cf87310a3a0f4c35d948d21e22bec59887390b0e1d544528853062e18b459a88610b662792432cceb0032338428e899b075a30141ed83dd171e2c1405b889d20c21c54671885584b60e6c06a80e90bfa4e9a428c3af14f51f460c28ce50f070f441e783d3177a30d459986a38e6222722a1c1850a861a8a36cc6c9016e0c222a1c6650d92150a351c185093b332424e86c90bd30f5c5c745bb879a16d669a86911a6d150e1e683d313f6523458b449d999227eca46883a878300649944285865a0a144c295d284871b0c46e4185848604540c243bfa5ae284c34c4243830a0efc6ba8cdd1ae60f0469483c51afe35ec39b8d790c5a147436e86b7048632941b38317114a12742ef914110aa2cac24d86ad0e2e534c1da8d7721fa2a6a24ec6dd24fd0f061e68cdc877f06141e083be88cb0f3c6174435876a268a1e0c6b70dba4d1a1dfc3bf154a0f141e081850dba10d469b8d330e6e1a1c2f592191a5d10d61e683be8607006435b86dd141e4b5418186ad25821c740b743c1949e0efe0c28ce519be33846758449077e337c36e82430f5e457464043bf99be11246708cdf0dba1ebc07189fb109e1cc445690c921ca339c64087470c7a19b41b589850e510e661e68d3506370f3c1d68c38837f55bca174185919206fc0c286ed0c7a1d1c3bd877d045616f4a95938b00661ca4ad487610d5906160c28d751afe33746be8d731af235ec28e862d0d460c6a0c2c399078206fc1cc800903b206f422d8769077e112481d849d08ca10d46ca8daf030a048438485eb1b3a175c1e98b34893b11246cb8dad030a41fa232c1d9089240ec2248eaf086a0f443b386bd177d10d622481bd0ed226e443d88ab030a42ac6cc418590fa213c43a88510a3a4c9407185b50a86127410a81850fa221942f4860f0a1d0efe1cc84650db2241a1cccce51546337a0dfc8c9037e1c8c38f83bf0dda10d41cc86830ad2279221ac7230e3e10d488885bb01d603a48198783058a252253ad26d1fa51ebe90c9514878b2334355911107310efe0df851b077e35fc66e8d7d1ae635e46bd862d0d461c641e8933117690efe00481bf14ea0efc1e0c3c107910efe0df800914ea1c8c28d845b077e1d94232844920aa26143d786ad1b2e0f145208779216d261638f84350b764b721dfc1bf001229d438c851b08b60efa483d33113090efe00483d1120e1d9c35e8985177e11241df9054920f0f346988d37120e34ca53ac45b19ca337c6708ceb19ce112439b8ab10bd6290467184350de648620dfc1bf11930edc16bc3b313f506fe16b87630eca06fc3a3863d0dda21843949111119106fe16b81bf1aea35fc66e8d7d1ae635e46bd851d0c5a1a8e39b83cd079e0f4c6948c2d1656175c6bb85872056229418b839f194906fe16b81bf19be0f061e98a75165906fe004845b157a4444351844920aa2ab455c851d089229dc0df8aa7077e0f0255ec00908b61a8c22490550f5e365c55ccce91b6636b40df8737166e17ac2eb8d9e8f5f1ebc556cce11b32365439b85eb07a636442eb8b2e8f5f112482a851d14822ac40df87af077e2a9e59a8a758bae143a1dfc62d20fe0efc43a47af88920f041e68d32878341fc1e6887b0f5e34dc455902a877f0f041df878f216e1cdc39f83f7195d1ebea1585d7162d1a8e67284658a1e175c3d742d788ca0b5c66e831b87a22ed435e83cf0ece1cc461642d78636444446682d6878733946758c8119c61ce42f542d78636444422d800905ae33846c98d831b323654a5e873720aa17ac1e18d91214a1aa490c42d785ae337c1e4c3d1154e1af45db42d78d46002422d851d14ea33a46d98dad1b4e0b5c39b862d20aa42941e481d294eb1a8c004845b14ea112482a90a5078629de2248ce7156226e443e8749294e15da53ac9850d7a29d2351c6a314ee337c553c3cf267a30ba53bc00908b629dc53a4aa3889233ac0148ce694eb33943b386d98e621a861e78c3486370c6c232c465076e0f1e1e3866587a20f345d143c7971e0f5c664431b8d4229d45568a75078e116c18d8aa6878f)) (q (ReplayFast.packedGroup 6 0x29ec0a4c25502924c1444dc4cb26212216640873912e6287c66e487fa1d24074365800519cd1ec605b89568f0716cc3d8878290a3337c2c7885090ab17549fb46f199da0f4c59d432b865632022dbc12d06c514e6653858f075e29ca1e3c9e125ed032e1d680ca86c717742db40cb8bd216ec06583b1024329bc090858f0791048642a8a8a81970f1c03a8229080642f41d885ab0bae0a748438a3714de0f243ad80cb114a04b443b93510706192429c836306de226c0f680b70241032e3ad88a51096257c06546ef8dde1bc407645bb8b6616ec51b422990fe324443f8229199113d6377944d09ea4c4a43fc87f07ca221465842858dba1adc142816e92ab29dc67548f3956223ca195c3d315f50426195810892470f1c2b985e890ab0f3453d43bf8e9218043bf4285850a0efa3ffc87510a901d603a83d307ba1ffc602407580ea1ffc43a8b048fff0eb43ff48c388764eba41dc9230ef51ffe03a85e88a53155c4e485290a4e0aa414c80368b6b18042da47a586860d4407645e9907617a4664478781160b72304c60901d915662ed93570aa614a40f641f1944a1ad2052c3f70ffe2a6a03ac0a503e201d217fc5fd0efd07c62ed872f24e907b64f181fe80eb01d405285db0e5e1d9c56c899b028605540a9852303da15643a4895515de28940fe90a104ae091c0f8877f0efa182437a80ec83e32a6c30486f30f0d07b6291874902a605540a185db0e5e1d9c04b81ed03e202f417f8a25179e035c06c841d21420a0c1fb91df14ae230c3d287792c05266e2ed872f0ece148caf195cb28d22bbc2acd5970d3e14ea218c5db26ae154c2ac85290a4e117c218805b13c525564aa899a95df54acafa90ec92ab0f3c4aa4ad9814a2af62ed89a98e5e4cc2464c5fb0bfa0fe43e847058bb605544ed89710e0a0184a1346f7862a08c4375c23b22d101d60528abd0dd601d44fd44319352117a084c8c9171d01d603a8abd014a176c0aa83c7053a0ec4084838287930f246754109a92e0894300938a80eb27ec1d080a5157a2b641d881550bb61cbc45a85570e921e0457285810862513c97d867500ea016c03080551352080416e84fd02121bdc4b44ae5aa5a4e7a56cc3a115b116ce2d98cea95b302942ed815515a24a0a56bca4f19d52b4e38680ed02064c42568c22327752af60cb80a495735734119466f8bb613340a585a704aa18a42de81fa85774d2c33782ba95630f741ef8b6c91e72b941ed8ad2803300644794969803225a2499c019126514c600c8530924700644914939803224e230ec0190c3922d600c88b49033006440c413f803204fa30fc0190c3d0fd600c83f480a7006402946058032181220fc019083d183600c860c955b0064893414f8032053a13ec01904f9135e00c84d6954f006489f416b803205aa15dc01905752a9600c919a88570064215410f8032043a4d2c0191349281600c8a04954700649d3434580320d1254dc0192ad129d600c956c8cb7006432d49f9803254a24d5c01929e925ae00c9508925f0064a734921803252c2414c0192a011f4600c94dc88af006422b4625803218923e4c01910511ebe00c93908f570064497470d803225aa371c01926351a8e00c911a8ccb006491240ed803203b201bc019006d193e00c90e28c77190ca3e45bf88922a6a1e1c63b162e0f7c5d143238be24ce218dcd3707b22ce20c2c449165502960c2831b014a0f0c19186dd2aed061618d80a5030a148600c85d10dba1adc96a935b0e2a1c5c290816f0ef61ab4ab485bf04ae57744d795e703f90c6e1e1831b0bd30f341e98b168b871b7491a877b0e3e1c743a585c327021a622dac7490f921eaa253c9ab14410c6e0c285d1014a27ec16bc73126b5029605283b705ae02961e180a506361f421e4c3cd1a6d0c6e05283c3030a0c6c1e883cf17821b9c61c431b814a17a41e1818507920c6c30080190b9e129c2c189a30f561d249f39439274e02b4a9b83cf1415129ea1183d1079e1a8c2538739170a1b9c5f944a787a20f3c2da86910eaa2a8c43a832b0d92129a2dacbbb0dce30ca253c0b70b9e22944fc88770a361c342e0864f094e0a2445c830a879300640c280a50be23ed418d85090a021d249d3431b830a02941e186650dce27ea052c3c3030a02941e98b2d0ba20f22052c50f0b6a0f0c052831a82431c2439c8121194902960c285b50bd20f0c1e780a5037f0eb461d40a58032172c7da80a50d2217c4a1185cb0bde329439c875511561e5c0df8a03075e30b22f7c69114e916d61e18aa50bd20f0c2f783cd1a5234dca1585b50bd634ba2f7c1850786172c332933313f517a61e186a107860f341d68d30814b160c05243c387860edc16b83c2893b1c3409043c3830a0f0c24e86c120fa30141ed8b8f120e0f74582449d830a33941e1849d19d6337c66e86e30be2172ca1894231242280a24ecceb0bd2127466e45e999be17a43a585ef0dc7338ca8a85eb0d0e339c371853a8bd711242f587090e16436432645ef8dba28822f4ccdf0892320439c802919ce1d1c37194310f5e28842ef913519c50f0e6758ce5030a16cc2f483c30bde27b464045ef8b9e337c4cd8739154630141ed8b8f0d920f743b38b05016e17bc8288ce28bdf006438a87190be217bc28493a695471cc450f43c38bd233ac2d98cdf030a33741e189ed8c02) (q (ReplayFast.packedGroup 6 0xe8c86847fd8e5a18dca7b46df8dbe5122281c50b0a0603b217fc74b07fe0bfa292c3cf19cd119629284648fef0f5494547e9975a0f4466a47b187a62c823c1c3dd161d1cce1e88cd28e0b2aec2c38aae880f101c38283d5079a0e8460747058746334c1e783a1184510d61e683d71735101e21a86950d0e0e8c20346f18b961d9a373c01f01791b0629185808d431a3c6f943f18a560fc2337c6ad0d5e12d401a82ea8c9354149868cb487fb0ff407642b985720f641ef83d31719183602b830a8bf30f5c5cb454382ae150a2fac50d01d9117e110845e886b10d4162874f0f89067639a819c8b671d94383445f88be205221ac3a3086a1a4434a87531a6a0f342d941d78236075a2f9c3cf162116de2db85e987aa16f61e68c128b770f3c68745b799ae0f3c61345798bee20ea2accc35079e33922a8c5ed22b5150e0a28036889b113457683cf161d14e61e78d1a886b0e8429c843518d914e61d086970ea61a842d9452587aa0f3460744d7981e0f445bb446599a60f3c611444d87a60f746074435879e345a218c52d09ad101659a83df177d0f1e39a83c707c6473419b894087930ed42d543c18d9610121d7c63d04c90cae0658ceb037e0eb452741bf81960f220c0c6db268d032e065818107a606fa065c0cb03022c141d6887485af166440a41bf87ba0eb460241818bd2032e06581bf030109ee2ed9326837f176c397935a833b178489a4181833a06fc21a80cb037e067413d83af07820ed41f590eb0d960d9c140816513e6177c2d581810eca17442ee91190afe4444356418193e60fac8a888a30e720d9c14085df21ce0b5c19581812ace0f441e78bb9138a30c20c0cd85153e36440c0915e85af27cc2ef9151115a21bc39c832b0c2e36446c28a9f209a0b5c61943c1819606fc0ce827b075e1ce421891f107c60ed467191511146439c79d9567078110c66718cdf22a222b4437822f04a6473c9ac83c18bbe0f04670427b833a06fc06580751962320413d83e307a22e14acc822f04a6540c8a888ad10de1cd46558ca7239e4d642ef8ca907831744195d3670a561134a82427b80ea32c4a818cab1e76177c2f08ca90ba24d9c2959505076a11320cec1bf019620342eb825b04f619bc1d7832b08ca160c04485070a1a1c14218814313060d6c8e6822b0d460f049a395770662067416e85bd0c1a4a6c2a844659e76177c2cc808884f706fc065880d075e14941da825b04f6160c04485f50bf2143455386a32aee0f44524427b8a0e0eb42329151114a212c42083cf04f630b40718c310976126c982452599ca337c292858f1425149612d85d722a22294420884b0a0e337422484c3297615121d7c07519da0eb41e78c3c86570f8c1ad91cc8453168c45a41bf8196248c0df832b04520ebc1e689fb285634bc4f985df0bc234b42e893670a5654141d8844c875f0ebc0654229819601d4114832b075e150c6718f3b0bbe178467085d10a564d9ca82844d076227ea226c5ab2a5a15fc2bc84791fd90ebe4fd83758bae0b5a195c07519da0f3469c42e3816e17740fe426d8d8252320dfcc91079a3202065c0cb024333ac1e683cf037e34da065c0cb02421ffa12ec2370c2d048606583ad0bd1032e0908109157a032a107c431016e15620a4d4db06e9048606585db02421ce40aa8149065609741e683d1041e160c4ed897108621564144843b016e4ebc5e0420f841e0eb469a420f87d60d9c2d1815506ee1a44a0d90e9116e229445186d10bbe21dc40b90e7075e11342928541041e578c0de842908760f2c32885f304da0b8c4b587fd00721fa2226c3ad1a590ebeab393a9075a34ba12ec0cb02420524195873900ea33a42d9844d0b060ebc670825d075a08a212ec1550a4a578c21d941b114a210445b887f0bbe097466e444d82aa176c4ed89710512230a1d7d41b115a21bc9d4913719c50cae2d181550bb633941e88bbd0a5210ec99f93a90b06366c87289f3114a177c2f088411b26278412eca23041d052603a8ced079a0eb469c412199020f341e78c91075a2fca065c0cb15ae032c03a89fb0212048443a83cf187a30bc61a8c3917e61cd43fb83eb04ba25cc2b590e9029230b461b86cb000a30c212ec583078e282a0a4c51d0e6a25cc45b93a5185a178409680b72aa630ca090c0cb021227ec03a8ce519be32046028ced0b661cf41ee8365225a2c1445288a30242338412e85830292545212ec97326a2337421d87b08243214c28e878f06f2192421d8449031216dc66e40cb82422554090878300ea0484378832b0bd2032c1d783d307a22cb4599844d0b06161c2c78b310e66172c2f6825c889b1cf44b98b2b0b9e27821d7c5e919ca337c6748b0510a217bc1ef8cdd0dce2e3a090c12119d60f341d68d36829317b4044412182420eb42dd4121819601d444283cd1336160c1d781210a720fac1e383b113450486a15814902410ebe2c18d8f1a7237b42c3858f01120ebc226499b87a217444cd941b114a205c4ee89e313a6329c6c58bb706ce0fac2b590e9116e27246c449e38e6a25cc1e885d113c31cc499e8a1f0d7a2ed24eed41b114a205c2e889dd1b4e32b45de836707d615ac87488b71b4a272636585df2c022474a6d82df14520f2c05881512081266e03a8dab1b6a363c5e285ef0dce3602442c73119ca337c442858f2a2a) (ReplayFast.packedGroup 6 0x11142238dbc95832d841ec8d6c846b08dc11a8d5e84732b0411c8a96958b2b145654c33a16a3d8c24790bc984317bc58c4ac58d2e1a545624c13952e0f345434c1180123d9c85d8487217907c6ae6851301d60bac0f84c039a220f4c5ac4bd992d606d45ec4bf38aca1a243dd489988fa513c7f680eb11312fb6a9c863d0db65482547ca8f0bc22a4232cc6b70cb21ab25f4c0e701aa0d825f1c7490de652b25ecc725179e25aa5a2ccf707a62d125eac643173e448c37c4bcf89564b7a2ffc4b10bfd2f1e9fa875697871aec0034bc1888a111c5e3445f8b320b5c213845e977f2f9c3498bec970b29fc11b8b0895df4c742d587f195de0e0a2b0c7f1031a061c7f84273aa3e09cc2b08b84977b18f4218cfc1086200da524ca4911af2f742c68a528f67235c20e4291808a0bdc3fa87b305212ece362948c976355e47844acb95961a4c5634baf8bb213725d6c6bd1e6d2ea618c89f9255907c628984f3154a037c0f84007800e1aba5d1c32f05d52e7e35786b1013a28925ccc05f08c12e46267845a82b700cc011815a971f458c289426181ae09825c6c7cb103a458c28b426181ce09825c5c4ef11712e161398f7a887b09ac21e813896bb2d741e98d18940b2d841e98d228f9703ac3e5487390e60652454c1310d0a18b44544829940a20a44a14b838e9628825c0c07518792dde69f84491a952a3654685950b1e352a199c3330ef929e62248bf493eb27d453c4b6d990a321c64485b919052d6e5fb8bf90b722fd24f8c5cb13e1279e295874913cd12762c3861686f312741bc4b578dfe185c30987012b760c54105918496ab162c4b9436392be038c0968362969b026c04b830891c3162c61c43078d86026c04b88e1060d286e2228a1a956324ac2c385f995620f342fc4b49a0b6307a59dc6c70e5a518a450ca05114113360a584cc92e3034406e83608423084418544cd84aa175c10080b126f613342d3942712e12ac65588ba896730f5c1ea8a42951b2a342c38a9094c329842c38a62966f4fc45314b358b2e260a598c5cb13892c7e2d594ca857b3edc15e8a8c9567054c0a18a049527313c4b98c42949f2a4c58f8bf091d30c5437540c791d2031c559460b949e0f341eb8b908c13182c3044b2f879e332a590c75307792a4e1ea93c695171cc4a6949f587b20f3457b49cd887624be11489cc85370a9414d47a99516426c5498d588bd71ea44fa45798e9215e22dcc5870bd5079e2e581e68a8f1a542dc427d805a09f222bc44f08ad0a6e49785a30535047e2a3811e8f531d243d4463980ea36aa227c639089d1b4e29386d2887b0c4421e4205840a1aba00ac06b00290fd629583f484fb008413e4a1781f6285a45fc10b117d23d647a9506963f0f6c5c14441888218bc3264a8b964228e411e8b5691eb542c47a859117a929be537858f0b162a2a537ca8d0b2e34aa495ca6f07ae24aa57cc58f146328c41ec83cd145d032e3a9875b114a505c0654a7998fe0f4c57c4a3194620f4c53c4b1b963e0f4c668492f8b4624ba58ccb1b19960f4c58c4b2b879a34ea58dc3d9079a2c1a58bc6c32bb12c4636480af1da12c3e85d8f67090642da577c72706fe2bba582c05f08c52aae223844515552ade2c58597156d2c06223844519dd293e5278ba490bf217ca7783e9079a3212577c6d315dd2bee30590ec95df0db42a180fd12d52b662c885972bf52b5e62a83cf1a012b3e3fb894b96e20f4460447f787b6252a3dbc7f725a64a2a1b1c43b06c51ec63d887b6926f257c9ac924b27b91ec61e687b0855b027c261429b82aa24dcaf182ad053525a60ff94e912d127a611b932f0c2d013e02789e8957f13c42798948844f089c3bf498d98c2161c628496da0be30923f4c3cf07aa33522e4c7390e6e32f22b2c56512d9073e2998607039e172221ac4350fd1031606286870e0b26343824ab187a23342557d0cf26e927264e483d1079e2d9a54fc247083929ee33e84d694ef035c06a80d904ae102c5534a7394e60f5c1e68b8094e731fc1e88b829223244436b953d16d529be5d383d11999293e1e88cca946f163c5a44a2387ba4352509c3ad057123e61e78d1490eb110c47c485190a221d24f0c9e129d90a6e14d864e93c71b2497c49e182060c1a4eed16105b9276e1ed8b8a9317262c1e683d71739262e5d783d119ad230e9728509153520ee4c588c31075274e4e983d107a60f3c56649d393a62da41ee8ace93a70f7c1ed8ae093932fbc1ed8b808f832fec1e78c888e671a5c3e046e5a2aa0f5c39942e18dca0b824cdc7530d2a0caa4c1c75301951b962cb858b155d19f61e783db1731194e372847b0cf9113e2278652927f561495686f30969248ea75815a80b3016402e820090ff03143458710872b0e5416e48158c021734a10463588a6194a292c3a31221101e2928815080e0e8431a887f0d164eca45bc3cf14f5149645b86970d16101c31a852491870ddc1ed898a916f22dc3478815079e33a245bc815127e18d420348b587b62f62442c3db17b521fe639868f187121d65bc83d1182121461ed83cf173520fe5bd83d1182520ee1ef8af08e232afc6e68595156518d63968635058a18fca7b86b90e21202e1538297006d1c46050949525960a9c01b437b8eb22294425880b0e220dea08fc11f2a8d2056203939b0d7e20fc203939b0742)))) (q (q (ReplayFast.packedGroup 6 0xeb4008916105b60b640684011875a0ecc05f801106560a0c39881010876071c14e86bd0706100c39281f1129e4bfc60841f19fda442435641c7875a0ecc05f80110656040414183b108760cac004840319563d9c80881c7182219a43138fd120da078c0c68a3b147e00a451c41c7a7de329435d845a8203040404b8011076602fc14183b1075a284c14e86bd0706100c39281b516562a747f684ef072d06d62e9852882030ecc19580bf05060eb439882b9053a1af40da81f10615004630c8381076602fc14183b1075a040416890e10022015c932815b8d7a1f0a008d0e100121cc491b80110786056c656805f281615340e3822d0aa624f4608422d8d76131434e86b2838f3fb4884886508bd056e0da815b0aa624f454e415b85ae056c146847d01d60b22080c381076602fc00483b1075a0b740e3809725e6015c17d834302022f0c0df86430c8a150c65692ed194d071e1d980bf07020b7414183b1075a071c35e830905d208b4656805f28161a744fc82b58d5a0a8e2798396845b1af40df8731036a07c697f822c838f1cc41e181c7195a017ca058295253604340f842958d764be20e3c1b5045a4bfc0869301038d08b613984ef2ba106d62ea86bb190e13747f68272817f0a0c1d880bf05b20b4c0da85d722c2186410083832746092412c86ef114d06d605f82d905b60ec41d6916101a305cc15c40bf81a202fc14185d72665034614180bf2752034422d8295050602fc2eb863d036a08b4a558460852b034405f873107020dfc0aa8151173209f4645422d86de0db439293a3174612b405e40d1817e0a0c068829d045a0e0c39085d70e621af427a910f135a4dec289422d81a202fc141837f053a0ecc1d687310c7a1af446a81bf25fe09cc0eb899925e210bc33886ac83af18f4160889481a302fc14185d70e6203449d181d7052a0a8c1be8bbc83af0e0c059872109de5132059c3830bae4e8c0598bd926c245ac98840b380c602cc52640d1817e0a0c0a0815106fe0e0431e892f075a1cc43a687290a5a075c160899901a2245c0f841d785ba0034a6640bf850602fc9f7837f075d02fe0eb83ad08060ecc1d880bf06362cac1418731045a116c26786690d7613142b4829d0706443c393836f056a3ec458983cd164d15a635d863d1746207c13e422d83ae0eb420183b3076202fc18d8b2b05061cc454e822d08f215a414e86bd11aa053c88780630f9a02d45654569863608b439885691866189c310927515961f322b4c8d70b1a4eb2116cac50d6a42da0ebc3ad07660ec405f82830e620e041bf831b08062cac656874d153a11ec31e89230e52015c29585690ada075c15c86bd221e0c2c184822d021a1f2205fc2830c9a4fbc05f845b12a20a0a05fc64d075a0ecc195828307621cc42018b2b153a11ec23c87f506fa1f5c619862125fe49d435e80bf0a26018c068896a8feb100c54e863d0aba1fd2326c37f075e04b41d683b30656193439883b307620eb4195863d06fe32b414187d508061fd661987d78b2e28c23eac6210aba49d42a98a9c8ecb186c3b247cda01a3d740c690688f531e1461087b08ecb189c116892089934bfc30d84c90b811ad656384471569154ea638c850a2512862ea927485070ec41d983ad0faa0024587916105b60b641698283094216ac0aa892f0bb6494c10044a183b60ddc13d89a321163f84858909d008a1fd417b826b09410a0e3d485530eca1ea429191610e620e0ca0587210e4a0db43e680550a92022c4fc876701ae2f5435a86bd05051d96398854b16c1154e3d491610e6218641c1940b0e4e1c84392836d0aaa154c02a876513f20c2c4c04239847228fa3eacb0f05b20b4c30c8383220e1f5a3e6c5570eca0c2c15c47a984c606fc20189a30b562cac83590bd0f521f543e64b0f96662c3a2b0c56117623bd23eac6970d2a1f5205ec0bd00b607b23e6c6930f992d863b386bd05712cce398850f0bb249d2587c3b3075a0ec4398850f161e268c2d581bf1922100c1318b2b18663d8c8358cad031a403a587c5dd24e9262664e8988953b2a745874aa19fda226401a8c34830b2cb40c28b32953b2a747ae848921652a7624784811ebd16fe54e85bf154121d65658b610d1e21d25f9cbf310be1eec2238caa995b056c5cc4cab8aca24d400d87bb20fe4fd42cb90f28d3b191434e4ca7880604b432690b721762c3c23f819f21792cae3f9885f194e1932580c4451602111c5954ca9854a231a40fc63d103e4edc3594c9399260fac1f48cca9927320c1f38c92973f427c26e469d944a1a7404d8b9e994f04c400d4ca59fda22642198477072d02f61b781ed17b2510c05e80d521d932761e883d719b1326e4c586910dc93246201801b158a42f2645c02f1779321e35d92fe990b03ac83b4c8196020f445e0465f8cc2197c8464c7390961eec42f926d12be34f467883e71b7d317ea6288a50dca24ac936860a85570aac9d04c3b854a0c6261cc035085a2e8c14e845510412f3e32181b5836a2f3a1f2cd131ac20f9465d4bd581ae036437c469d944a1a9c34e80dd17a930d632186588c7336c46db86870c712d8634786951ba5220e44183048c9b1eec49a885f186a1a542238545109a213c43d88ad0eaa1c243264acb95962d846eb4c35926a162c42f4ba38d764b7c5d186ac96c3110c2238dc29597) (ReplayFast.packedGroup 6 0x5bc00d83a10d7a19ac05e801082df0eb400d83a100220a741c187210e4a05bc0da801b053a0e0c1b783b1044e0e840088753075a08b44d1810082fb05f48e395f4845b1c84393875325ca17dc9148be3238e160406a885b08fa0024011808b045906d600d829d07061c9439083ad074200440da816f8dba05bc34c92c90ef508b62b08a30836b006c35e866b045a06d4287422d80360a741c1872507421af4008822d138a1b742e695270d5908b600d829d0d7a1cc411689cf0a1d08b62a48766844f006c14e88c680370e8400d82271766284a113c01b054a30ec0088a13053650fc899822d02a2089a116cc3b054a0a6ca1f86b90c6e26fc1c18721045a1abc89d877c845b1cc41c187210e4e260421486a90de6518c11642298eea56a43564227975227e417586f511f905ae0b586ae805f00bc2309562837b13fc1cb41578b4215e20a2c6010e92279c11382328197283ca9780352a4902f6291873106fe05140ab81bc8037032c1d080110e62284c2ed8155125e08a42d182710e8e18f400d8729281602f430089e484e3032c509892f075a10ec37280290869070e2e685b4837b289485040cb8742004439880cb037a1b743a487b9038509b636e81c3850a1dea0dec3ad019609b415c40cb87420eb400880cb0e6206f20dfc5f1064628d48c341bd93160ae4372892b0942175c30585ef0b0620b2065c3a1075a326c372892b1562032a0b3c6ed2431033e16a8a0e819b1a5c4c1401b859a1aaa008cca900220eb406686b715160ae41d680cf002203341d989350d6e2a2c3f987bb0762006c5988b1710aa217c0df858d02621a546398fd2819f004406683ad08060ec41d98731019e1b0c58b83750f0a06fc3d88a31088e16342d2845b25fe42d2067c3ad00220dd415c40cd87660eb41d880cd126a006c3dd82910b2a059c456886f265a0eb41d8801107660a3414e835302e6033449a87bb0522006c2ca8167114a210404f80cf19b60f4c3f988211a92070c01484c113721592067c3ad076200441d9828d053a0d4c42e817312fe033449a87bb05220b9c1bb80cf07d627d441080ab192606f42a381be837b0fd464b40cf926a0a4400d85950f76059c456886f04b20bb463f8995132606f41f683ef03b60f84067823b0c2d0966add85e3014d06f649a87bb0522006c2ca8167115a21bc12e87f282cf1d6c34a81be819b0ecc1d680cd02ce34441e68d5e82cf0334008828d06a60a740b9809f12fe0b7c173885d075a0ec40b383cd07b2342c68981bd161a454441088a519e6210412c8029098226e46864259887611244978cfa82cf05cc04f8d591ac2334464c89c313822a4458d8821015634fc1fa8d5502ce160c13d8a8c82cf0d9c39a8f3b21d6454414088a51146059c40b8841101e0f2c1c485af0b620c7c18b8271098218b431782b708961e420dec3b107660eb45418597037d0336008828d06a60a740b9897f05ce21741d983ad0762033460981bd079a0f6411e8c8d1a4e2c4c39e80ab04b21dc42c1858904f6340a12cc5e107ea34220decc1302e635c466c83d3164e02ac1fa8d57117a06f42c1858904f635420decca122a6559a066c3b3075a03342c881be819b0eb41d8828d00220d4c14e817312fe0b9c42e80cd079a06f45448c8f21ca22b4437932c837b0f3479d91510bc222b443781bd01564cb41fa8a80837b4cb451840cd875a0ec4146801106a60a740b980cd013e06f46b38d4919b6328c1e990e51652229442081c3005213044dc8d6a83870eb421d8449125e354a0dec011051a0d4c14e817312fe0b9c42e83ad1e7606f44fa8259192d06f61d683b1051a00441a9885d12fe0b9c14e81731e760a8c8a888ad10de228c40788a5102e17842f285e30bbe1cd487583b3019a0b7c17684030df606f40ed80ab05060d9c14083cb0712059c18f81c30fba2024431833d0daa1984853428387ea333a0dec7b106120f4c1b38b1d079606f42a082828613097458142a394622a3c12cc0ab07e9033605b8a3113ea165487288a3115a439c437932d04b23cec87595670bbe1b2c4de80cc85230f943b98930851b0ecc1d6898914260eb4148828d142600445f683ad0dca10d43438029139a317a148c58304f62ac2146c01104da284a141c1bf0b56116c58090b4846b08d4141823d16b10a0e54b8235164d0046654801084b3336c1e98b2884931d6443f8756845b0dbc05e84b511e1071e0f080ec81a303441e683d3164d04063d48b2481a32c4c1ec8cd8817f0f341ec8b12816718f49c788f70cf5004614180110bae076c1d980bf00120ec41d683770166458416d82d905a605cc30c832b262207fc1c1824904b2100c9c5808b00aa24bc4ab8bf3210e42dc853908f1fa20bdc1358bc1052102ce14180110bae1cc405993a924ea116a059c0110506175c06893a3076602fc195873101660a7435e83830e4a4bfc887827326f626b47f695cd0c3d02ce008892f050603441d683b3017e0cac1d8873101660df4080840317e64bb454e41018bae190c08082730c4e226c21c41018c863fb427793ab0aba0e5c35d846e81670cac2018bf3153a13bc05940d180220ecc05f83ad02aa06fc0688b9908b610b425586bb05460c02068c01102aa0dfc1d980bf00120a0c1d883ad0e62100c5f98a9d1ece42dc976848d08661f5485e40118762)) (q (ReplayFast.packedGroup 6 0x117c1da800f0aca37c42c784ce8acb12bc2c78c1888bf0a94237800f118e1134007875b114a212c2b283dd079e37c422f8b068acb3064425845f0941013e1a78f37009e0c122a9c35906922034076415582aa154c152415586b60a9434d8677076a05522b0c6e90a1a02922aec7530c721a5435045538db655da0c5c5f10b96280a049d25901250086010818a8a4f1ae42a9416f8c8605ba1c8c5270721012604c85f4802b012400a43f187e228a20c5c02d0315154e075892c8aa3076c3ed454390ee15441ed85428aa3313463b889f1701150e5f58bc5113e2f4a151c2a315d50d7e2e886bd1ede1d9c9f18715083d0d3638f94e28607040c9b0837f003e54aa065c303141e1b741ab834d06be2a941fd877d246a1c5430380ca896b12d4624453787ba0f3c58a41c7a7d6175c83881c68a530f3c67944ffa25a22941bc84f5879e33ea1bcc87706f1133e1ee8ed4898f0f3c3c1446f8e5e11ba260c19d18810a06627828114c512d663285b918a912be51583d314b1128657383d3180d0cae35e832a88df1af49b6445f889253e44b9444b91a6233c5348b5714c510de44f85910c2611142f084bb279a124a21ac5b912e61ce465d437988920de2218c4490ca110b63a98a0b07b623d21f9ca57086d0fc604c809d0b890fbe9fa8755114a21dc42583ef20fe4d4445a8c5287df2f840718bd687db1d4caa743eb879a306a1f2c6ff09760f86365957c874326fc18c87fd07410f661ee8b06879718dc35c86b30dbe56121bac7510b960dd43de85508787261435643b38e462accaf143b18b22165c56143a188b2114441441ed8bb6007c0a981ec87071b9c833437f84b6175ca08437d886200dc39384790b010dd62e589c686df57340e8436da28e2cda1a8c00f13910d0e0078910867b0f4460543338e5a1ae4a69432b87e23dbc2e885ff07ea0d1418dc2e706090c5e1e78b94861f2dbc1e88c068127024c5ba430987ba0f3c57b42df862a03ec10591688593003c3da42b9989a2fd4603856b188d0ade5118ae88557238462a429d853a2b9a152c00f13a50a8e1ef83dd16e90a761ef8bcc85370f745a342918a6e4b3a146c00f1411009e1358026850f069c2c04285956e363c2c78aa88507162c07142818b1e25ca13dc0330062549432c4271815640f2116c9bf03e1089e7f6944f0d6108462ce9344840b13cc278878083e31bd437980ec83871654793417d91ce2d5a0adcf8509a23f820a8c58f150505164cb8595146d05066878cf51a2e16e4680410199f62e1430b40bf87f60742039c633276d00463618656801f0ecc1d083b1001e1d3439880bf0a5600441bf83f2802302fc00883ad028201cc2d5814480e70eb400880bf02824f9c9ab89cb02020a74577807282834b94a9d8223245102fe0a88101017e0044007814107890546008800f0e9a0eb4a6185f70202215455c4073801e0e8400887470d7a1bb446a9601078a4c4c44084b1096601ca007c3b3001d053e29590a0801f02fc0078731094204040a0c3ad0bba0aac14e83b116220842068d10105b902f65658a3280371acc35686f5276d003e007814f0d7a19ac1d083b1003617441f885ff0f4a056a00dc01b029e0a7446383b30742004400787b907620eb40e181450b0602f2007c14f07420044398800f06fe18ec113837f0d7a19ac14e81510282266451282e9045a0a1a007c14f0d7a19ac14e83a100220ec41d9801b075a1cc41c187270e4a0dbc0be80d129a6003c0adc29d02b605540b9417d874200440a7829d07060dbc39286bd0cd61d241d883b300360eb406885db125e05f40f681f1040a02ac36082e70c1109be16483250665032e181826d01961c7434c40a9a5c602a205ec0bd1409089e1d980bf80360eb406840bd96ba02fc05e4101875a04020a7c3ad0766040600d8988817b2c9c54b8d691a8e22a46a840a9a38e1dfa00dc01b0742004405e86ed123a18f43a386bd0cd60a7439880a906021aac168830b016a053ca7580368153006c1d086bd002202f443087470cd60a7435588cd09ea0f14217807380e60b440b940738dda247431e87470e6201cc1bf8057126501ce3769601029e02a40398607285d02f6080826f0762089c05e426f80360e842638010844f1cc400d83ad0d7a43c414e8b110cd6084605b88210db20d0c174821113320c042558c3929c908462ee896906d102f6398801b075a0e8435e8011020243c43a983b1053a2c44113866b04c61d2418780bd04220b6c1a1860904e20dfc3a9832b0b5609bc5c5827284e30e0c393836f0f1a00244d185ab163e41ec7c2901f20ae43747f681dd0b62436a108c01b053a0e840808b110d7a0c2c0ad80b5042102f605e87f082ab43844ee41018202006c1d086bd0cd6004414e873102aa0dfc0a881410c7628944cc90a105d2515c116c2d102b505561d8810102aa006c1d080110e621af4a69866b053a1d4c1c187270e4a0dbc116834306a20fd4007c7490d7a003c17d86b322222c7a007cbe30f4a003cafa422d80360a741d086bd0616056c05580b1042343843c341b58c0e24520b7c4af0de61ab20aac01b0742004439883ad0d7a534c14e89bb02aa24bca0585db0e421c940f88ae50d82205457d94968203006c35e829d02de04041a9821082030ec41d681b502022be43c24101875a06d41138100836b) (q (ReplayFast.packedGroup 6 0x44b4456886f115620cc452884110ee024c21b823b05030f6cad7423ba25a22b443788ab10662294420887704760f445b742418502310a118c0af04620d3c120427ba3be0ee40fd4231815e03149f595cd046247341ac834904da2a9432d426d86fe0e0c8764241818a4734118c7cb2b9a2e3a062c24104620314057880d04da1b0c13d80cf1edd09ee1fd83f91536269438e876c84631d4c05780c5078208c2136c35b057508c61da85210d6e0f1436e8231292616ac55088db07f209ec136871d0eda19ba13dc7150e2e0c244a4827b25c644aa1e0c0af018a0d6c8e685612431031606282418e5e02bc2ed935a8477303421b8c06818b191c057823b060e03140578a7706ae1b0ca7640c583020ed436183570bae096c8e6823f0e321c5438b876d018a3dbc0559548818b175c06280ed25ce2b441159065111108ee3238983015e0ed43a9835b03024fd4120823b1346191c35b8a0714ee0c24a318c8107dd0c2638b876d0a2108ee8e683c1047509063238543050a3be211dc6b729a61c5c8e686af0a1a455c1bf40af801e02ba0e7d0bb0cce423a057ca09015e061634a81378c8e260a057c00f015d032e29b8184815f04dc4e98241015e1ce411d40af8612032c3238757114a212c05783dd079e0f6403a40af914a21dc2e784ad015e287c21d87190e2e19443d19339039a01c414481cf16220062184c3090a6d09061fe82410c8e3b3460c85870aea111c03a40af8d9212b450f895727c61c5438b80af0d660b9c20f43fd84820c243238a1118b231a43ab8587114a0f86a0b89828483032c48b8309030a2f8c4614137852a032a089c7350b0e14749ee886b1f8624dc071878f022604dc21187d90c621e2a103c6d10b2244b445190e70e6a1b3c456886f115620cc3cd86170bca1dac07d88710f7e4f3c3ef882f040e090424b4309801e0c221e1d5ed07c25022184c0cb0d764be41e1864713060ed418443d9961605ac5844309a25a229418483cf1832117ca0b43098e6a0c241ee8551183212bc8af8c0a86131cd45708b0b16124134517423b861208ea1e1ca1f0e321c5c14142c998ba05ac62a4283839a4ce4365942c8197191c00780ca82d7111c14140cb82d6032c164416b8942032e06583d5141a032e06583dd141205ac34a86872026060461b416b81960f741ec80cb07a60044144816b0eae229443b8651088a2e020b5c73917dd032e1fe840507861a44343869502d6109406585f2884b2d7c0c08b6287870044144840506121ce41e1440587fa2b8c57a84050d22032c578440595be1ce4008828907870f0c3ab43fd93360f660088289225a0f0e45288770ca211144c142318e460f0a0b5c0751a71051617f874b03e21deca2385fb07f9004600780111411039e89680cd91561e5c9a140c58d6e039c196816a8023231c14e83b5018a03344638011009f2b6403a4011818a0e8c027800f13a600440a280c50746013c00789d300220bb4066840d001e3b343da823106121ce489a85df13c908c6007823121ca08ee5f783d315bd013e02782a4846322b443788ab0f2e2294420800f095e1e5425095bb26561c0430b8315046e08c411d88fb22d10b261e783d8809f1af40274011a08e004214ec00f08990316062800f118e1132062c0c505921644463829d074a260a14ec0c505921654267829c85930a74066840d07ba2baa14ec0c5001e0a742c889f6853b003c0668ecc818b031420386910d0e1a5416486b70302013c20240c5818a14dc062800f030b2bd41e98c16818b03342068185079e0f7457580c5160e0f741ed83cf283622b443788a321ce22ac3cb88a510821cd420682c926561b3c30b87010dfe2414212829b862a45d2062c0cd081a06141ee8aeb07b603142348ad50436067459f4185801e12840c2941b115a21bc45190e711561e5c45288410e6a003c066840d05360bb41648bad1d9a1e5404f86170c261c0436786d1097e130c07d85e10676108c252883910050a6ea0d88ad10de22ac41988a5108221dc14d4185818a003c0668469053a0614621429b801e0a6a234d41b115a21bc4558833114a210443b800f019a231c1d18ecd056f10dc4c1429b854610dc47941818d6e06020c2c21b098103161da80c4828b1a44164410198d231642dc8c4c818b0e8c46380c5030a04041648691098d04060c288c7098e1d4c06680c5030a0f740a2875b115a21bc1e78569019a2c1c3a981450bde04020c2c0cd018a003c4638a1108d20614630898d14ca2bb4a1b89e918a106163488711018e31542b58c48818b003c06688c70aca061435b93470db64fd4062804f07ba0f6c15b85e712323e220c2c565019a10341ee8aeb0ea6051400788c70eb62294425829b286e2d2c5a08f710886061214dc753019a0f740a2875b114a1034575856d05360de45a9456d918e0f743ad88ad10de22ac41988a5108221dc2b68b3d086e2cb22b6c75b114a15d4a0b81848acb003c06688c7142211a435b93470db6031402782b7131e0a74224868704be3e22234c00f1422003c06688c70eae22b4437846918c22634532825d15d911a6007856488bf11a4a684375955616fa0aad3051fda0dd2066c3a3001e15b40aa88c708be131c0668c6c8adb117c463899a8ad711247c445658aca30644b984a08ad30f745a78a3d13d62d0a22fc2a508de) (ReplayFast.packedGroup 6 0x2bc12b8253048e08bc3a9800b00020064062875b115a21bc0a08aaf01264d6418b8b7282831d6c456886f00e30f6c1e88c0d182e4d646054019839a01c400c89fc81cf281c005811300021aec05785dd02921f2c8b280e70e461c5c38e863d2ba64fd494a87570d622294256816881cf039c3e580af02821aec25681cd03861bbc1cb4149800205240574169885a06220a0c42d015e17743ad88a51096214c0a0875b114a214c42580af0bba05a41e881ba82d330340b48c168387177425681cb0b89062605781c303122dfc5bd8b6716d256945bc41c390a6212c0a0c3db028106ee5ba8b7f16e212f45b9418990a6212c05783d1155e024c0b4cc09097a302a062c0c507a2249a0a8c33d16e505262ee840d03b649d420e93c105b60ed47388e811d4a3864104803f22fe0b2c0c68e591c9654b408c949c822700040058113015d05061e78b95172e2e8425e8b92822717749ad8753076a10b4042c5ab1d7d002e000800b015e177435d927521f21c5419180850bf617f42a991cd014a02b48334085a7d614242808aa2801702bc00085dd001602dc364825b009f0ed4aa48f368017002c0578647009e160c4c1858b010a0f6c5ed83c717bd02162c182ab078e3162027c001009e1d6c45283db109602bc04280af0d7643e4323933913060f3c5c9816b1729013e057800114221d5445288ab10961e5c042804e81cf08ac205832d066a4e3a042c5dd24ea186c75f404f815e000435d90f9227a002c12d85dd0c8e142499c850113060b244a086ff066e1b2c8e6938f0d5a181426581fc8017141c000c001001602bc1da8583010a191c02740c58386054467d4085810a02261a7825b27d602248e689f11191021612d808913e217ec2fe8553239a0c0c833400b815e039c55e80af0002039c1a783b500160314042875b114a02bc0a4873910960f3c6798cef14fa41240998cf106f60a240b440c581ce0314080cabd015d031606280010016039c3ad88a511561e5c451880f24da044c1ed88ad10de103405781db02921ce41b2838d02820f3c08041698d7a0c6c1af410199f6267c08041418c8e0f3c0a041498c8e0f3c5b64113869e02bc2eb825b27d60ed48e683f907f609ec2eb87490bee059c5f194210fa1039e0058281018a000400580e70eb60f6c456886f11561e5cae483cf02262e5a073c0010016065c3ad80e71149040630987010dfe185c0b48b5681cf49b43fb400b815e002c97a86bd018a00043ad88a3115a21bc00580af228e4bd4073883f05ea203c4558797081a040439c814906ce0e340c48b751486184c38086ff0c2e05a6275816911d1062600080c50eb6039c4558797115a21bc41f83d102933034089c74913bd04065b383d117dd039e0008197001700043b48647015e03143ad88a511561e5c005808516b61ce454984b5081a22b443782ed01ce30fca0c8b8081cf2104936861326561c0437f861712b213ac16f4085869e175c9f583b5239a0fe41fd8749243217dc55f86ed14061f42005c30f0eb62294936894a800308c4000800b1b4602bc3238983228e0ec2005c0010016039c626400b818a08c411d8001001602bc08081130eb622b443788ab0f2e229442082ed081a021430986170e024cac37f83cf09d6082c18a80fb136a45a2042c0c5046208ec000800b015e02140804113879e3492080c75b115a21bc455879705da10344bd897918d231ec8a386130c2e1c0437f8a6d09d61bda005c0c50462000411d82ed081a040400580e7879e33e2005c75b115a21bc4558797015e076c21a8ddf13fe28046e88cb70c26185c38086ff16ae0d9427581690535000632381bb031208ec00580af03b61034176912d114a21044558797115a21bc0dd82411146439c39a86cf0002203c43b86471306110407386ff1282044c1b283cf071a26741034113879e320a005c0af03b6103411d82ed225a229442088ab0f2e22b443781bb0482228c87387350d9e0004089883310ee2fd460382b9210627cc31e86cb0bbe0c24132891d0291000630986170e024cac37f85e10bca03ec18a833b22d2200c000800b1072275c25284be848303141208c49079e33d2120d12d114a06ec456886f115620cc42088770c8e0ada0ddc113047608c40dd8241015e191c2c18983041e165c0a595f8848302bc15d817f06d906ee11882410a520314118823b048216ec89688ab0f2e229442088770e6a103405781db0c8e1af44c18445283e1bfc0dd862b12821b2c368920309461ab2120c231018a08ec62186bd18ca2fe489688a51082191c606933b2b4a1b2c63193130936247c4c141898b22260a089c241047603141188a07076a044a0bec8ad10de22ac3cb88a510824cac5ab411382260dfc2ca8587079e29fa089c40d05da0dfc89688ad10de228c40788ab0f2e2294429884b10821cd405781db0c8e09641e7814116da0d941c6817d19de29f44ce8113026633c40c48289065505f62f7870126561bfc309861706b205f21bfc4ff0a51090611d82ed018a08c420683b50e6a09041bf859514c10dfe25a8735048244b4452864706fe0f8461f437fa25a228c87387350d9e22b443788ab0f2e229442080af03b617bc380844b26564cec309861712b20d6618a85e50dd50c262f08647056e310211dcaaf046208ea15dc647166a298a11dc6471306))))) (q (q (q (ReplayFast.packedGroup 6 0x81640380af286d071e10e801924320cd420040bf857a2b8a00cc019017e096c15240bf8be2279405f85cb0b69059e345868f061d02fe2f880bf239a1dfc3c08329021a071a05fc9f11f6a0fe405f85f107f62b4c0d894230be2172c0b38a02817f00642f894230b9603ac06c80e909da140410284f304da108200cc5cb0be2115c00c80bf0b823ed4998871507e2288420f86a906aa040c91b41cba0f241d42418f2a803317c47da84570396114c1fc942300322b4ca1e83ad29b653543b0872f06bd00662e58019157d02fe38f8533017e1dfa22bc5cb29421c649984453a39a08141a242df85be2e22225c3cf07950f7e1ee83388797003c19cc44b14ca0ce448983de8673114c1e58a6b08ae0ce453443df94560f7c0618a4288af0f2c2578a6b273610b4532445388962992227c5e128e1112e21683cb14d510d61d180ac885b10b4056890c885b0e8c48643cb94b20f341db8a5a87730edc4864339895e29741dc88ab0f2e0ce21dcc69726e6117c0c48197225a29b219cca5f0d2e231c38083390772296a19cc3390542290a1dcc69703b6233c20683330312298c0be937286c7508c5044277801e4e6c4e941e783e618dc84c86372ad618dc13b85ed03ce14ac1b142778c6e0f2c32a827685d71adc1759584867f1cb419f419b83360ee216fc2df197d10969b7876e876718d4229883d07650d8e2e585c10d7e4264262935c825f04c40978bf684db252413681c78e3e071a028d16100a10b2628e82c883a34bd40e8400186c631b400083a30b6d000600085b686c71f8c41f42af8a3a0d8a016c02d0136007404e82af0d7a1aca0ecc17503b1108e00784f5189d10162ea85d700210ff638683f18be2288419a877e810f035c194808687df0f6c52443e19162285c40043d9801e2b3a03fc04100fd0f1e007879c87870bdc14843c19dce16aa1dcc11906b10ec6007815c873712dc00843999c961d9a0a4c1490e3249d21c1c00f18a1061635e830b24fa02c40c2437f889e202c22b40c38c6e0a84363872d01860dfc1c1439183060a421c1c76709b20c2a1bfc34f06db244c14643679a3e0f3c0078c7486bf0ed479b906510310d662a6954683b30764637433d984a299c11e8c6286771d4c20380ad07790cae9388c6e826b04d45be4323954e095c07641898ea60622190d13b239906260c48a0a863708ac3d7430f873233a2184c73d0712204c8a642f9987a0f3c6764279a21a550a091c27902450bae17c870680a308040fe811b00a109de13b82eb05f21b8435b870685770aec240848f1e450c0e34984450dfe22443284301a55a149c9db42df8516003c5ff42cb86164b4445c42c9914a228c42990e707850afe10e821f1dbd0aee83784891e410ae6a74923c856f193c2aa42ab89e61be214dc01103ad0a5644586828503031c41586cd04bd09ee2f0914b12bd08c61188f7f1829099629889ee82b70dcc0ad42598e761dc212ac61326de3f5a129cc23047a299209acbdd026a2b72120d1d920fd08ee5cf850e84630f341e78c28841f0c444eb41bb86e206ea103c447187d07b62c6902e83b331e43428c7483af201460a83dd162507360e68b7d07a230520e6c3db0641070e3218822837b35b41ea8c7883770a4c15f41498d764ce4256814883130db42ca93de830b0ba4052415b8a5e20920a3c5312671050e05881ec8283111c2228d3a805f007401740e78e4e24e2062c46117324cd2005c1470b06039c35d80af0c8e050c005800f028e02b40628a6f07aa117a09ec0b70bba4dec0a081fc818b039c48b80af028602dc0a385830bba191c12a80c526f607f409e93550736076411295a70afe499ca7284ab1fda20640eb803682870a54056800f028e191c4c1858b1839002e39784cd221e0e44007920926f6002c0a189ab10320ba436c4147801e02b43a983bd015e056c073864704aa4dec4c18695035a051a0b4c2e7280d057e1578277251d056e0568342829306f435640e78c8e003c4cd80e7015a2c82089c7e912d9039e057864701ce160c08981490296083a0a4c0ad07d9044e057914701ce02b493085871839039e0578113113a039c75f4113852a044a0a3c0b705da05fc0ed80e702b5044e3238983015a1d6c45294171839039e0db81b126f502b60078000814b1744a6d83f080e302dc35d8f370bba039caa44001830a000200cc71f20e1002e0a993348003002c14a8000801702bc00086470032002c089804f8bba1b249f1913d21f602dc9bd81fd023601c4027841c80e354ac0e687792671002e00580af015a094c038822f003202943a4877f0bbe051c39c89c8828f146404940a5803202bc0568257014a0fe41238749157d050608d9546815b00041da86bb015e000400c81490bba03041fd83f9001609ec3b38141015a2afc05241418bba10340ed875306d207f408d805102be00e42d589a11c2a39541658e6c809f03043bf877d044a0ca433240198c8e02bc0008019009e044e2ee82532982039e12b82470d9202dc1a78f37280e0b9c07684a929ca29d41808faa809f02bc0008019016e1774364804e818b051c99a40718ea6249c1ed8a610b1e165462740198ea6002c0898001015e039c1178253003218f49fa8249115a21bc0a080c500e205a41e78b7f16f251945bd4169973a2e84a328b9a82831c8c88a93388033) (ReplayFast.packedGroup 6 0x2b40c582ed112e003c0ac88ff02e24bd459d83cf02f1070e4bd83cf136d062e0c5800f124a0f3c494418b87b6003c472417992ba4c944b041778746054a0b8c913265626720acc00f02b105b61e789a6826f04dc00788ef129a056e1e6894682b3269c1e7896482a726541e7800f129905060988338826f0edc4d883b7079e04da047c095011e3f647e44137801e25d2051d0470175027e05780830e5e176c99880ad0bf2028c056808314e6191c39c809f0a8e260a04fc5df015e02b432381371306176c34a84450b221d5c45288ab115a21dc420883310de130c21b8617013e493c117949e826f191c0078075088a00a44f287b6814703fc05680af0106002c0518bb5174a2e1c5e48bcb0e7216443ab88ad10de451c9968a4a814702bc55e80838016020c21194a50c8e260c34a83b08107191c4c180830b0e1352041c1410016020c1ea813e810704dc34a80af03b603fc2c88547088a1d6c01488a5115622b443b8841106621bc22080830976130c249861709c603cc02280a3264211d20a0c00b015a03fc3a9942b02a6050469d8ba7192a34ac50d86bd0e721a5401487591a9a2294455884106aa12ec4dc8d4e8283002c05681591a521a540a0857482b3191c4cd85b882a702b43a9942b00162ddc2118d2f0d2a15d209fc00f187d04a60078f4880b317440c28059014903fe21a800f0dad03f654f832281930ca418c40bb8136027406e80df104d018e8f0830a80bb02b4226405b806a1af432282e90191015e20d826680470ea402b805b06e61af4007802325ea056202bc0230d7a1cbc02f805d00ae088403185d9175e12a416540638756003c011805d02a60a6a011c6bd143202ec35e805b0e4a148c03180fd22221ab427e93ef00461d4423e816d0a1d02ee031829f0175032635788490d6502ee0318523001e03f402d8abd002203fc0eb40638d7a4bd402d837106e61af403180bb0e4a27e435693ef019103fe3a885230b361f92064c6bd08aa20da05dc05b06e20dcc35e8063169a00dc36983a127de148c39789cb056e578c108859b01921af42c1837106e62d3401b8725025210bc23c856708ee1ab405d86dd0a1d02ee35e86ad0d9600441b38955072e0d4c1859161017603fc1d182351826060c09f8445168904fe6fc8de7041a378a094c3930f310326441837306e22d3401b87250abe10e435480c90ea20e3c3be40c9887213dc13c406380b61c941b8837300c6032400783a31411032635e85230bb6578c0ff89f905fa1aca031c05b06e60dc439287510a461cbc04c803700c608940bd934906fa109c09f406380b60dcc35e81d080b7016c06493ef12860ebc00787511352176c2e6812902b60a7c32186370c8a00dc89193d1060e22e202dc05b01920ebc35e87510a461cbc5a68063144e056c0b88523027f272caf1812880c7016c2cd813f074603249f78943075e1af429180fd02ee155caf1818b00c6458416d830a80c700444aa82350d7a190c0318179044e0aec0e541798d4e0bec2d9850e82ef1cbc0b8c5492661016e06493ef1286190c31b8645001e1af43a885230e5e4d147ef817702f2070c5a6803700b605c428741c380c210ac89193d1060e14520bbc1c3128504fe4a181770b3a070a064c751001e250c32286430472032435e813f08d200dc16a8b4c88d3054c504413f8ea2003c4a186450c8608e41a780c98a461cbc9e8813f144e054c0644239928605e40e1872f0a964cc2064c6bd27a2032430e860d02b108d611a823887972b141e5445d8c021924abd4457815a1c120f6c59304b9063e22181ec81a7116c230805b01a504be0c7812f15fa04cc56f42bf857e46e2229c869265910b615f95c4830740a479081832005108682c8c6e883f5064a0a43b9801e0ee41fe43bd801e0ef21feca87001e0ff42168a848803101c3ab43fd801e0ce41ed87e314890fc61e78a84879722dc1e543b18b1615d20dfc6db037d070e31e81c280ff03a41d84031891a01fa010c03100410f060008c7886fb1d341be4287850e16aa114c71d045104a64438128876303ac55f436f880e44b21afc35f1a620eb42ac435f801e2372175c2eb118d030e061957709e64b34a4992012b321b742054329879e055218ccf5701260c646338329015a1f8c63043558f2e211443d92a9088a18ac1f2432987463d5a18cc3b71ead07864258853055d06fe44986b721ad0016ab7800483170f0413141638c4e0ae20aac155001e1f8c0494155801e30340aa81631a22003c68583a3181a02b40aa4163876e334400783d5181905561ea8cd080930d5c4f040198be227947da85cb02ae062c17f8fb50e960fc402480190b962b4c2da40498be2172c27684f3094d00662f885cb2bca012400c85c3037e07841d8815513e216a40b141e186de15020b1c00f02c601240aa81bf0b9617c400c85c32bca27c42d3881b0f12573418c80110842002405e869f11d5058e2f8804914421e0438f94a10446058a024c15513e217c42e580490e3e1c542e084c9018213b400c85f10b96170c34f84990a2501260aa89f1033e172c2f88fb507e22884279852b0b8252840f0804912423fb4259869f29a64a5caec872d0012117403a826d9c32071e75b84831d5d05567da81c70e9609b41fe815484db071c5c184f92609096e5298b7d02662f720e3c1c725c9)) (q (ReplayFast.packedGroup 6 0xd4c1a582d501dd03f638b81c481df00140bf80ef1d1638647628e81063e03f47578483091a3adc75f855f0ace06dc7618e591ce213ac11240fd8e5a1cbc22d84c509a6140c75d8e350406139423640ef800a1cb438b872f0ec203f4077935308b503f63968731091e3814325914481df001438b87611c1e12247538fed0d5902e61a9872d0e561cc405080b90fd63a0206bc05f24cd02ae70089d11c05028e3b08b4d12e101fe15480ee80eb178409b400580ea0edc00780050d7a0422002c07501ae00142eb8285024228b421a835e80eb003c4fd4005801e27ec14280fd050a048c03a8769014601fc187800f01ae048405680cd012600141228188800b22ac3cb88a510a6212c090869102460a1406b80ab079e084466f8ce7055e001467040ab91561e5c09086910246003c03a8735063230bc61b89730c7a30b41648005186101fe176800f00ea1da406b8121012a0d7c0568407012602ac452807f079e0c6461785b91859048e1428abd01ad01d6091864700ea003c17c4123801e042407ec7e306bd035e00787fe81ab45848909310815717740908093080e003c35b913d21f2035405b80ab06ae19dc1d2876d2a92105c07e40d5978a2edc5dd828305922ee2055c34702d101fe1088c0480e70a9c463404f80e6013a019c3d5006501ce03987e300fe02ac041801b019f003c23240ab80fe02ac039890702a6006c0078096815702ac007807f0192161c3a48093115a21bc4558797080e006c00789df0b6d030600780888157006c09440998b160a6a04bc0c908ca101c7a485b9011305c41ea8b2e80ff01fc007804f0112175c00d875302ae0ef203fc04f00e6003c03f80898bae4f6ca60407f85fe006406b814480e7006c1a1404f80360a32019c3d716dd006e01987e30066003c00d891313a5006e00789d301aa00cc46380730e921cb4007804f07ee1ae431b801b07e624fa027c033118e1d243be93c1048e095c116403380660fecafa4033874602b40a781b501aa003c35e809725ea0fe402787150e3a03043bb889d0d5a4fa4a928aa509da0d14019825701561ecc1da9064809f025c1d181b500fe013c1da8088809f17740278257024502261d181b50d7a4bd40448457001e025c03f83f9015a03549f180ed1ede0f1406785c90192092489a80991156177c3cb877b079e1b2c0ba86ff0001025e0da80d50d7a07c404b841d009e0d14379816f0efa08a43c041f1836a0e8c12b880d03e2236a04ccc89181e341c67e8a850e72413204bc099012e4fa40fe4089836a0e8c16582e901124fac06a861b01ae0bac3bf807f15450bae0da82cb0bae1c5499842e987f6211a165c3a3044d034e7d580d2858f2bb419c81ed06310a76056829c836b003c1d1805c81ab180406a41238d7a4f8c06081f115361df206ac00f284602b409182c7059606d453d806384ae03549fc86bd068a02ac0318058836b0b2c9fc8a9b15461e0438f81b503e10b2e258834d08310b1ea1180ad02460a72113c0ad029f003c53d4123858e1cb44f6853b077e0fec0a78123118d053e3a4959727ca117498485eb029d048e3a4872d001e0fcc35286a90d721bb40a78227024655ea163c72d001e27b429d89e70c02192446386a50246053a15dc5d12a910ade1db87e306850a7e0498bc6812b0e8c04a41cf8cbe073a066c0cd012505c61f58c06812705c40498197080e44b40078023155d024e0b88023053e003c049429f880e1d6c2c8817100460a16007810882e3101c3ad81710746003c1f6417187520a142fb800f080e1d6c2c1817106c50a6e2c88422850b101c3ad912d07520a1214cca752aed023604683e084f302349504015811a005213ac08d23d1099e04691fa847302344624235811a46ba112c08d116508860469168842333741bc8cde841b24ec6b7420784ea111410341ff8446089476f41d1801e418a0a6cd09001e05320a8c1d102a1078e62d83cf1a0d03660078b4881af035c06c87d083c304cc1bd41d187b60c5a0e5c299058e0ba4a2b41c383860bcc17b8e8e838739d41788e76831710749424181a93a05720bcc26907024a4a021c18d03c6010c10584d107ae45fa0bbc807080e0812070d2ed020e03820b8c5d7001e53042bc416d817a39120adc44b07f9056622583b882a71b74175413783c24cda061c2a113a502464f1815d016e5522047c4db1f5a080408d8358811b023c007815b0119023e1ea808d8186023c0a98137011a05dc0568159143a1adc048865710ad0246047813702a605dc0568159143a261c39c80910eae1a3c03a415982a6030c0478177026e02b4048912d0302215c347835e818705b409b8153011e10d450a408f801e05b4047896f0fc6210a047c0c302a604dcadc87e3118e05642038673030243fc885926910ae56d4047415982a60e8c0ac416d826e02440b684010eae1a5c4c18137012205b43ab86970d16215c007895300de21e20b6c13702a61ce439a873710ae05b40b8800f2bee25ea0b8c00f128905b609b8739079e25f41e78153026e1cdc42b87352bee26da061c13702a6030c056800f02da259417a872d0fc6518c4e9416d826e054c06180ad02da1f8c47640c3801e024409b836f0186070a0acc091026e054c1ad8181141e2f1a061c9ed02a502560f380c281232294429884102a604dc048809502ee) (q (ReplayFast.packedGroup 6 0xc42af809a804b001c74f8ea50fc246740128e9480f708240038e9f062603e475b80a30102099c3d384e909c220247628ebb0fc21aa474a4061851630a2026c0871c1e01347024053a216004c7408ea51d6e4454016ce19007e001c74f83130ec61cb439787611ce2082401684e11d76240421484c51c6a2c1400b8398805b38640038e9f01f2099c06d82748027001c39687170e2a1cac3b08731002601848ac80b5059a19fc03d8367018a13cc016815f0d660e5c17682e701723adc75d8e191d3e3a2c03684e101f20c44029877f1d4a1b8c738820908220882029c013059a1c5438b806122b219fc03d872b06ce0314398872d005a02d43b0815f0d6602e470c82fd1c6a00ec74580071d3e0c4407c8eb71d76138495180531d8639c4105826708da036e243800c818b2364484407b80260b3438a871700c2456433f80b50e5e013c38b87610569004e002807b000a03140098e19013a026c020872b0e5e1cc42b38e59012216ac30786271ce2061c1ef81e88123001c74f80f90ec61d840bf81b1036e01f41cc813b1ce1004e06284ef000a1cb4395872f091e002424580db059a197470a8e070ace380404883a9036206dc1da8dff1c06004c70683350b42207428b850f0812040c027836910b2111c3204091800a1d8c396872b0e5e1cc456285ab0c4e00ac134817902ba024408d82710a250316002872d0e561cbc7078eaf013a3aac0628567076a394456285ab030e189c73340db8e5a1c5c38a872b00120b3433d40c5800a1cb43958eaf013a002475582cd0cba159c72880c5158a058c0c38e66818b001c74b8e850622001404e8eab01f205fc0d881b72ae2391473391250c4502d6396872f0852131423140ab891e0012051c07700d6071a04ec4910f41026e755848f1d7d021e020803f1cf1021600e926900f709b4035c06b03563842035c4810912383a00ece351c5a12246fe400d8ec61d843988e191ce23afc0c681870732066c72c4007801a0e8c168800d0692001c00e80df01d2026a00ec00d0aa600341da800d003a01ec127806b05b6003400387170e2a386433f8e8b1ce2159c20a80f71cb22304752407b8e561cbc4d18084803b007440e8007001a0d2406d801d0e2e5334396872b079618fc38a867f05b61cbc398824f00d6159cae6841505aa1d9403d815d040a02746ff81871c7101ee396872b079600143b1872f0ec21cc40ed80c5039200aca4d84dd0d52028c03d848f1cf23a847158e91010e3a12051ce051c0e37f47018e0d1c1203cc043c31d23a100ae015848f015500ae0c18e0f031a391200ec35b001b1cc4006835312210036006800717d225c438b8715021a043ca8d8360801b003400387170e2a0b4416a92850cfe028c23d87a5049a2072006c01d02f603a406d8385000e1cb438b871b0e561cbc39882c50752581416d87ab044618fca6687032b9a003425b82e303760d040958037007202d4015809d010e39c40bb8e38813b1cb4395872f0e6239640bb8e36810f03dc396872b030e49741e58e62805737f47018e01263237fa00ec0070e2e1c5400e80dd01d6021a00ec09d000e1d8c39787610e620b1432983a9155a007401580a12c2253040b08398813b001c16287630e5a1cbc3b0810d0136037c017851281371c5c38a810f052901ae3b196172865001e035872d0e561cc4003809b013a07641a783db11c5027604d80070ec61cb4395872f0ec21cc420a841b1d4a39c41a783a301fa0b4416d83b505be3a2c70c815b070e063472c8399023254b40c0409b80d61c5c3b0809b2a620aac38b8761000e03bc1688e8b0e560d9c762809d0d59026e04d87630e5604240ab92e524320ef41ff810e82131cac003836700d61cb4398810903b2416439587310d0a06f2084c72b000e1cb439884210e5601ac0038731037a1cac3978007066e1cc481390df083e0012003c06b000e03bc08487170e5e013c3b1872b0e620a7c452884b02420f046ed83791b8e00140a4816b1bc90486077872f009e0a7c455879717a10426003872d0e6223e463540ef80d602e6396872b0011001e03581670e2e1cbc027806b0ec254c400380ef0d523b1416880b881df1cbc027806b0e2e1d84a9882ab0d5902e6745809d8cce3fb475b409b8e2e1d8404d809d0d6501ae16d82d10e2a1c6c39580ef06b601ac05c836702b64a140848e8b1c320484074817b1cb20e740c387ab1ce104861a5835311163adc333800d1d8904261ad80ef05a21cac03580b906ce056c942834b0212381c090888b0e2a1c6c074817b073a39343d581871cc904861a9800d11b104261ad80ef0e5601ac05c8367250a0d2c1a986630cc204240bd888b001a3ae2084c72b00d60d9c330866305a203bc1ad835d01724a141a987150e360e740908109001a386a090ceb90d460ac2084c35b06a604240068e5a82130b4438d871506b603bc395806b0172056c942839d0696061c0848e73043a222a084c35b06a60032035c72b01de0d6c03580fd080e0ef207ec2d51d0101ae16880ef06b60d2c3b1872f0ec21cc49428385080e3a2c70c806b1d7e012c1cc815d29823afc38188bf1d8a39c418f80f703264ba2035c35b01de0b443959285080e3a2c0358e19070a1cbc3818ec5063e52248df85ab0c36189c7618e7109d6082c07b823481df0d6c07e870305a2) (ReplayFast.packedGroup 6 0x123c01f8e710e561cbc2d581b1000a00ac006803500ca123c3b18761073200d4105872b0e5e16ac0bf87190e2a0a1c2b3800500560034032848f11a21e7c3e385351cb1019601f80070e2a1cac39787191d2e399c07c80650a0e0a1c2d5856702fe06c472894751c89019601f8e670e2a1cac397871900ca0a1c2d5929f0362040c72280431c550196032806709d6138c7588ea90db63fb2033c03f1cce01942b38e51030e141428680071d2e019c37d872b01063ac475780a1011a3a8419a80ed0446397c3018ea90b62077472281b102b5020e00387610d961c1a032c0a3000900d6002802b001a1cb438a872b0e5e1c640328e5701063af42b38287006a3ad2041c0050056124476140659d86001c74e80050e5a1cbc2488489091e3af475a8ead007e232c213845b1cde38cc7d584b7030e0192035c2f7072101961e18e7e806b120c283845b1d5900ae38a8719005615ec2c1802b1c2e0034003872d0e2a1cac39787610562119c2778005006a141c22d8e0f017a01943838e19010a1f1443a4065880e024c41a8496806b3804395872f0b5605fc10a8069000e382c01f81b11c0637fc07d85352332001c00687610e0e1b6c00680070ec21c1c70592ed1fda00d470983a9121e138c7038311046900ae395872f0056014c70a85670b560034396872f0a0e001422d806180d63862029c0071c161cac39787610e62012c6ff811929364e646fe830b1c0a0bdc52480048057069c0cc8e15009637fa00bc72d0e561cbc3208dd680271cb4395873100c23592006c017001a004c003872d0e2e1cac3b0800500120b74015817f00a612dc0408065098a134c3568675003a02d481c40818916123c70a40659c1e12447554053801a004c003872b0e5a0b740048005002e1c5c397876108b609cc27786750a26040c18588f70d5d00ae006872d0e560024009800705ba0b041628005002e1cbc39892850056143c22d827309de19d42898065002205dc0ae816c8057004c003800d0e561cb416e8009058a001456280170e2a1cbc38c802b0cea01ac91794ca80570034396872b0012001400b8013000e1c5c38a87610cf2014c42c802b0b1a0c2c70a88cb0135014e38b87610b2e385435684c5013500ae0028017001a004c003872d0e5621645df858d1cfa385474d82f70136134c7184017801a004c003872d0e2a1cac3978731000a002402282dd058a0b04040801700d613bc33a8053158a16ac942802b02ba019428988210165019600387170ec23dbc19086ae80a706c41da872d0e56002433a80450e2e1d84029872d0e5600241628005000e1d8c3978761061608042d08065177e020c34b8be480cb1d84003830b0e5a0014398806501fe1cca032c0050e5a1cac3988ac10d260caa00bc013000e0034395872d05ba00241628045000a1c5c397876108b612dc26284d300ca062c0bf81b1010e001c00e80c5016a382c7068e05002e380a05ac00709120a4474c82f71cf50196396872f08b6134c25b800d008a004c003872b05ba002416280810586001405087150e3202d40bf81b1076a02e48f9801d12060a1c3078921040603140328e03091239a2062ce47091237fa05cc7150cea157c2d0877b103a102205ac7610e5a1cbc22d84c50e56002438b807b010f19d43564081800a001c396872f0ace069c035818b245e471a012c007038638a471182ef1c4d0036009800d0049014e26586ac804b38647408ebf00620202006ce19000a009400980070e5e00341ca82dd064a00d413e92ed0145003600680531c32011400980071d3e3a0473891f31d8a159c18a84eb044a3962006c0251c3201142c18013000e0e542798005000e1cb43978e9f1d020b7404280a308b6134c00684b7078638d2042c675121e00d423e4053804a004c395872f0e6202140438053009e3b0c278891b0c3616ac28b83b51622498a043c0250026001c19882dc810b004c003839480a73b0c395872f0456186c1e48408808b1cac3978627010a06842d54025804a386201fc72b0e5e021a012c053008a009400980070e561cbc16e82c5007e021e313911e807f001c74f8ea5007e1d8c3b08e7103160824208817f036245fc0f28398810b042c88a86270a2e13bc158407b8e561cbc2d5861b0561014e0098e80808b014c009800500f63afc0028013000e1cb439780811c163834708831300da11fc707845b098a134c25b8e131bfa138402280f505ee465c10482171c06445470b4081800a001c396872b0e5e1d8424684871d4e3a6422d84d3096e0c2c71682f7052205fc524407b9c0a39ec2438e7c80bf0014397809904a1014e70c8ebf00631d8c3b08005013a456402f802d80960e62012c013000e00940188e191d3e3a047528ec301f20c4c01f8217000a00b475f8053013a442c75b402d800e3a7c70c80131d020c4c3138e71005a3fb42b38ebb1cb2138c112402d9ce238640098e81007e3adc016807a80a7121c27382668063143c00980070ec200c4185810309a6001428b84ef04d900c60188715004a1dfc38b8761072e2f3c2628005113209b2026c00701f203c47144031896e0094009800709be13bc00280851c323a7c7408ea51d8600ec07a82f700ce0c4c10b9196804b44540038e9f1c32004c74080f91d4a014c757804d1ce201ec01887a71012009416e40318102)))) (q (q (ReplayFast.packedGroup 6 0xed4a318339002a165c87288a510962af42398c50803f000c361819d28c6005600a801f01b100561db8014803f0f540e8401d8d1a001200bc5930009005600b8015001e418c60f4017a0ba0056007801503c610d40a640158fc6003c0a840138d260012006c4470009002634b8004800f003c6384003802a000c006872d0e2e1c543958017001a186400387630ec200b2003c003000e1d843838013000600343b1872d0e561cbc3b08731003a06942d591612432159c8f980091d8a067c022839904020a0200ec003001a1cb438b87150e560072009c003001a1cb438b87150e56004c00a801d9d7e005e00482d30cf5005600180070ec21c1a009c0130c3600c2009c003001a1c5c0098f1b00f60b4ca6680e08027000c003800d02fe06e40d980131d823a6c72a8ebd1cda044418a84eb0471004e00681b90055000e00687630ec2001400f81b9035a000c7248399090a122c723801d1c89000e00f800d00261d840038003076a0ea4169830505da06b40d181b902fe009c00a872b0e62012c7368e9b1caa3a243088ea3270257747f1401385b20032001c00d003e06b40dc8005002a1cb4395872f0006004c5f38bdd088e005c025803b1d55005e01d8e448027009c006801f035a1d8c00187ed03f60ed41d48015000e005c71d8e411c72004c17784111c7e4e047214017804e003400f81ad0ec6000c3f681fb076a0ea40dc80151216004c02580071d3600bc17793811d25000e006801f035a068c0dc8027002a1d8c1008035004a000c00b804b1cf9005e006801f035a009c3b18201002a005c0dc81a3006a1cac398828b07520ed45798c291c3e4e04025802e8007001c71d8e4105ee000a01ac005001a1cb438a872b0e5e1cc438c8be717ba04d42238e4500aa499c2be401f804e005400680070ec61cac397873105b245840288807006a0b4c068801e804f005400680070ec61cac39787610e6204140d982d90352022c24f916100aa0c2c00f825b100e00943c9832f043229d200fc761000e0c2c3b1872d0e560e6471d8e411c8a000c32582f717cd005600680070ec61cbc3b08731009e009c11781b305b2005400f81a922c20c2c71a8e9f1d020e6417b8042803f1cbc027800d00ee1cb43988407067601346ec8ac918e2330409981950fa622ba00ac6cb00a643ac1f1800d004e0b640d98105000a06a40459161003e00e402a82d300be4a1492380ad00c21a5c3478041002a00fc73e4015800e019474b8e4f1c823a0c21f801480cb0c4c0328e851c4a110c2a7406584d604e43f787e71ca501860038e351d3e3a0474581251cb1017e00680070e2a1c6c1c284070eba0e72029c00d004e06cc3b18761009a1864016404d8e5a1cbc398833b05c1010e52a8bdf02662dfa017c0071d463a6c2088e6c804f00bc01385df0e5e013c365872d000a012c02180a70d2e1a542ae86db1bed010e017804b004e177c397804f0d960034792804303723afa021c00d0ec61cbc3988051105500be00687630ec2001401781b9035a39242c5839900831cb439786970d2a1a3c6ea86db1ba500be002800d000e1d8c39787610e62458416c8051073600d472080031c760b4c1cc8e3d0d2e0c442a7402b835a3922013c02b004e1cbc00687630e2a1cc438c8031005e014201ac00d0e5e1cc40d6815c8057009c0154031801a1cac39781b90b5500ae39780050132003438a87190c3200ac0dc802f834615ea015c72d0e561cbc39885ab1d7e05dc72440278e5e003400387630ec21cc43148107037206bc16c82d322c20354072830b00220e6c26e86a9004a24647208e45073238ec71e80030c96009a00ec00d0e5a1cbc6ee400d803a00ac017800d0a0e00d200ec01d000a00c4017402b8e2a00742c18719005600140178487008215f4018c49100610106025872f0e56268c2b881991c8d00be00e802f1c02014c02581991bfd00be002801d0b0605940178e0f01023862017c01d0b061cb438a872f0e32012c2be80d71bfd007600e8e1500820014030801d0e5e1cb43b0876308b600bc70a80411c2201b40038e0b0056003437d8707098a142c70986a309c23834046803f1c0500ee396872f2499007601580070e5a1cbc00e803b00823a6c755845b1196109c2b884b71c622e647d58e551c9201ac73e40418abe00aa01dc01d000a123c015855f1d7d007600e8035800a1cb4397845b0145007600280a3096e00ac003872d0e561cbc398801d1d663a6430d84d30b5638b40bf829105da0bdc0c88e7a803b0034283872b0e5e1cb43b08763005e00142448ebf0b5605fc0158563001a001c28584c509a601343838e9f003a396475d86a3007613847528313042609d2015c7150e3201042bb8041000a00ac006872d0e5e00d4283845b008500d60158005008200d4021c09d013500d60328041006a00ac00686fb000e1d8c396872f0ec2116c2698427096e00bc5cc8fab01a6242c02f8e311c92153c021830d117e39b2032c041000a00ac0038e9b09223a7a020c72f0e5a010438c87150e56003422d8507050e1314336910a808300fc01a800500560034032848f00ce39c4397872d0e5600142838acb009e123c24180410b061bec003876101ee020c3838eb70d96159c72c818700fa1e9c40488b121d602441ba8ac88107001c74f4067800a00ac006803500ca) (q (ReplayFast.packedGroup 6 0xaa004c01900d61ce400083650eb2228c407838d008a0e14013828903c20f3c02c8753009e0ff4452884b00120ed41ea83db07ba003c9308ba5003605f49e1400987b60f74339843b01c6005435c804b0036002456d404f80d61ce43ac8001070a0164022804f005601cc1da925e80e700ac31b86b91146439c01382a7052e003c039801505920ed49304073937e0992035c0010a4a0d4202cc045066601640f3800f001220ea02cc04506661ae403583d9000244b445283dd07b6212c02681f315aa016400a406b809e003c55740458002002c33e400180020114007800b089901163f182a50003003c0278001008a1f8c5574001808a1f8c0078001159d016623980048003000419980448033162c0024001808a003c00c831900b2005400085df00e607040524001801e000418c87350f36001202cc58703390116027800f00160e0c00380450632161c8a888ad10de011c30b861314f6067411785df069e005402c82930309011e00580ce808b003c005805114f5006600c802f876a00b61d1802a8033003c00580192736303a00cc00f00160f3461187e307a22daa008c2e50029002e0058077157a02bc005802300ed002e00586470031002e2038047005a002c4f583a90771002e008800b018100460238045001600b42038093114a013c0358cf519f2004414487351e160012008c093114a002c03b8011073e00ba035c0770d7a21dc2dc843102aa0a242028030805b011c04988a510ee101c0058077005a01ac2dc843105120e7c0088051019101ae0228047001e024c452800b00ee1d4c1e783d315ce0f04017c05101925064002402d805a0f340278047080e002c6a489eb07522a62016c047080e00b44f583a9078d00b6027804500ee1af405d800b079a01dc6a280cd1a862c64044874f0c7a0dac03f802f039600b2023c047001633bc1e7813e808f024c4558797080e01140078ad700ee01ac7a486ff0e020c54365840d00fa076c452884105da1af4989849b097e011c25d407d801e33fc022800f009e2b5c0668cb880d7003c7304045801e0e8c094807d080e024c452887700d60a241d1800b00ee10c402287ce80fb0e8c005807c80d70e8c04988a510960014035801502d604a2035c077001601ac008407d8c8e025a005c00f0016282401f807680170e8c005407b8b82005203bc435068501b6221800480cf34641e7806680d71b0c0254067801e31ba032c6c90baa00c2030c59f2035017ea39800480bb4dc400240558b1204cc13d4003800641ca029c0032661014600194d4809b000c378404b8006518a022c003047d010e00191168083000c8e9403f8006227201dc00303e900e600192ee806b000ca694033800609fa018c0030ecd00be0018728805b000c39180e6805700a4013800f00321d4c002802b08be0a841f7402b8052013c01382890036003c00c8753000a00ac34b802d078100ae01480270512003c00c802b05422b3c027802f0e6a1ce44ed402f879e1d4c0f083fc805b3314150888503c20f6c528402b804e0064150802b00321ae431b8027003600a4027935d060100ae00c800f004e00a41508acf00321b140138297054e0014007801b0ea60f043ad89bf0c6e00ac0f9873506320b243cd80150bbe051a015c019000a003c013802900560a843ad88ad10de0ce4206804f005a17742ea8af503da0a8a016c01903e6003c014804f004e00643a9801b07821d6c456886f11561e5c19c8005063207b457a849d0dfe08bc3659549099623f2015c753077900a600c8029004e003c06140298052006c2878019137e0b5c2288459005616644d5402b83820062014c3b30031009e4638018803f173c00a401b803218dc32a82770033003c013801b003e001400c8003013e02bca6a8a4f0e72002c0198c1d0d2a2d52013c01f0016006c00c8027236a040400f4027800a007c34a802b004e44b445288771146203c455879710821cd400d8019015e027c2eb844500524aa4328862b0e1e000c1ea935b00020f9435e89410986293c207843d071100ae00f8197013d009e00f801b015e2af492740198ea6007c0578027013e0064a02801b07790066002801f003604a4223858b013e009c00c802b0d2a1d4c005845b12e635241de80190b42100c64990b480571cd439c8ca2804f001400f869500360054013804f0252162c0b5884f115a506c4ec8ca2804f007c057801b0ea6009c0a583bc804f007c9f7809e804b2af48a2401f819e006e1d680ad14f60eb402e8025005602b41a7801b076a20848448027079e055405b83ad22a222b4437819d0c2e00541178abd0575006e00280250056006c056801f198237a439c85910eb2229442583b51b8a0014564818f157a376200fc003004a00ac0568735005a1b0c1da94632112005400f8abb209a2af4211402d8a1e00ae00194d50539009e00d80ad0a71009600180ad075a00145fd8739004a31b40139021114a212c11386bd00560ed4a6a846f0de20ce45768c510a7e0052015c0ad18da2fec39c8027204222b4437802b076a0b1a015c319069e006c0568c7112ce00ac2ef85e1002a54140c294db09662062015c319015a4e5c5fd4025875a02b426b8005075a02b40128319004e006c638801f0899009600283ad015a2fec02e80250a0e3112013c597076a0ce2012c0030d86) (ReplayFast.packedGroup 6 0x22e406481f901ba19cc015817905b900460128010807b003c057402d9daa0ce2002c23d08264cb2000c02d00021b34365802f001e019c12189c88003003c01680050d9a01f435b83850cba1da436580010e0e0204168895b0ed6020c0e7402d8d961b3400780ad048617a2002c3d50d9a1da4365800501820332002c04b0cce1984159805f01b2204441888bb0e760d941c58165229a177c10a8077004e025406f851b0112045c28f857b10fa160c427800d000a40bc2a2803d0059037e316873b009a074a06cc04b0cc2017c43b8089a0fe013603b80d880970f5402f83650d9a1cec3b486cb001201dc013809f018203340258389061201344088379011103061bb8243015902062778fed08fa10cc356405f87b61b3436583d501a20204121805e817f02fc0db80d301810376466855f13c9014619c8b3907b6014206dc0cf00b90366006802681af04cc01340d580de2aba001c04f000502de659813317f901ae1ea806a816302f4005c0b7027a55240054023905604bc1f480b1004605040134045808a1fe403940bf8126025a00dc2970035021e00780ac80db009c006806d010d008e01180be80cb008c0324001874e0002030c0610001034e0df800081a30adc00040cf83fe0002066c0230419032601182bf000100d6011803500010316011836c8187008c08940c18046058a05ec023057102ee011833c8173008c12940b580465382058c023057902be0118a08815b008c48840a7804608ca052c0230f75028e0118990813f1a04000409da62e000204dc02324bd026680d8000812f1d7c00040958e8a0002049c743000102463a08000811b008c6ad408b80462c8a044c0231a89021e0118d40810b008c57140838046100a040c0231ac501fe011826280fb008c613407b8046308a039c023185501c60118a9480d7008c538406980462fc2033c023193d017e0118baa80a3008c523404b80463572024c0231ad5011e4398616808b008c3fd94d880870eec000403b86b20a3c08e833e802f018c00b8422805f0eac00040278252008e1db800080430134287401b84fa008200cc20712c5000603b800f01060004013800f00ce010c2ee808080030ddc040800100ce0ddc01f80828003006c011806b00a20f3c0aa802f00960114000891300de12e402380870162017c0398255009e00ec2ef807b00320122000c02300020ed40ad4001800201ac1e7804500e2011c22480510096055402a8589205e013c426884b108a21a425d86130936177c034407180d60f3c017802306ee0ed4038406b86ee020a033c067004601ac014850e80f300ec19f4027801e009a03bc00f03be020c55e81df010101ce2f0806d28e1014e027805280d7003c1db8051010101a601d807a80cf003c0414065801e309200dc00f0035001624a800480c71634002405f8b0a001202ec5ad21d900562e3801480b714cc00a404f8ba2005201dc52b002900d6030842c8037006c044402d80d209e2013c02700360f02013c02d006a000402f8015004e01cc04080510632178489c86bd00b6021c0028693007651cc1aa86cb009e21b498981430c26160c312402780be005401a8001005a019418c85e1004e0174027405f80be01cc2e7804280bf01dc25b805f0102021403386cb2c021af4173931307ea12c402885d1135e11ac031405f80e600d4000802d010e1b3402f4067806a000402fc03b0009016612e91492b6100d601680350036020404283c100a201bc0438abd1416014418c8abd00ee09542ef950529b612e40588049a6be228201ac0150d8e00b40248319006a0202026c5df0bc20042013c083157a009a024c027122601cc02f8abd009d009e01383d300b100ee349802d0dfe223c420844506060a2401d804900d60d3c156817280930f9c02c403b8d261eb4384888c8067003c0208460805700cc1374029822a003c00d40258c02005200dc0850036020a011c00f0109006e361801b009a00540288023000a0254000904706ae55dc28390c70a0a143403f845b065e03b4127841d08e20c6c35486db010e1a24520401b80460d5c04a840d0d860ed40ad85ab1346006c0ed803f006201fc22d8025007607dc0f7916120a500961ab90a9000a103417686771faa0b641668f6d212601e4107401b875a0ed401189a30b560254361807d02ba00c400d8b912029006e1d680050002111c02783dd0035008e0118b17004a00a4196957713c61b74a49840a80531b0c4f18048804b15cc8239599004a0ed41308298804b5664125815b043e08bc2b9821b002a0014015808b004a48d4014402587a60092014c59300ce0f4c01440678bc22752015c3ad00b20f7401540018002019a045c0011805022600082ce810f00041b34085800208c2041c0010399020600081d680ff000405e407d8002201a03bc00112ed01ce0008c4a80d70004614405980023052027c00118ad012e0008d26808f000467b40458002340a017c001136500b60008c7c80570004589402980022d92013c00115e500960008afe803700045a840098d120012000c00100110066a6d801480171b2405b882116220d4c11d400180021f8c0178342800300bc0058001001e0092004c2a5000200a4011800180121f8c023802d00121f8c00083d5079e002c1da8cd2801300640048001076a434a00cc06b070a))) (q (ReplayFast.packedGroup 5 0xc016400180ee005400d8000802b001c068804307e1000603b8027000e001401480d10a7201dc003800501a20f54000884b205e113404e806c800303440008005005200bc45d80a52779004601780d10f8201dc01380110027160c04a80968023001c008802f008601aa008c00d00120902003c0050052028c05680770062001c021809f03aa001418c80d1000601d42f0801928e1001e03b800700860ce404f8319047a0754013807f02ba004480580130156011a009c5451096114a008c077004e001c0218339013e0c640ea8005005200bc415812f0262008c1eb873d159a090c36584252659001e056800500ee009c0218339013e0c642c480d100f600a4039804d00b202142278002800b010c0ac800f00ee001406b801e800b0044019809f02fe02f418c8025070a00440028007047a020c836400780ee005c18c80730e7a008446f400580ee005c18c817f004a00440508005047a01f4039801d00261cf405d80b909f6143c00a837e800b00142de807c800b01dc00f8025000e005c18c8011025a0012003c07702fe031c00e801304be50dc03789d2800b004c30b886721ce001c00e806518ee0014821400780220c6430b886721ce00ac06a80068057024c39e876f0a1e1b2c9bd80b2804b007c008809f005e01dc18c812d02fe3004034812f17ee08f42c483d716ce00943b8861504b21c2c43480b7109602fc037853d26f629e45fd402586321784015401f813e0044012801f001e00ce0178044806301dc013401f805e00445c68025001e021c018801e8057013c01540058dfa0012018c03f0a1d007e03b831902fe057403f9001047a08dc042401980ee006200ac05b0d8a007c03c9017024e131400a4025804a05fc04f801106ee026c065850f0bba00ae03b80b10a1d009604f8377015a01dc0138329004a0ddc057827b00a5009603b801b80c6009a008c043001e02bc03b8011013200bc048802500565594019801b122601dc0178091006628b400783272885006e04c801b0bba246a00dc077002200940159565005e0244019801b006a00c42ee913300724a740548798806b0184007852d0a5e047c05a8036806302440088025013200ac93f800f03f601dcaa390650076513c7ed402b80ee018442d8057006a02fc0088099005e003c04880a70082156c01582dd1f56031495b40258022009401e81eb0062033cae5805c804b033c0178091004a029a01ec0990022003c01e8077019e0044899805c807b177404780308023026403080c90a1e2f8c28b8103002200f4025856f01b5012e03b809900c200bc048881d0a1e00f4053855b007e2f8c28b8103020e) (q (ReplayFast.packedGroup 2 0x405f8005000602b403b80430bba141c00540018002030a001c09f0a1e000400180d30119000e00480d300ee009c000800700920f74021808b00e201540018850801300a4030850e800301dc01380010012001c006801100c60902008c00100220034316873f000a010c0098051000e0d941ee87130a3a) (ReplayFast.packedGroup 0 0x3c00383d5015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35707 : (runProg 6 (evenMask 217) (s35707,get4 s35707 0) p35707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h84 h92 h93 h100 h104 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7073,(R u1 Z3 1)⟩,⟨(R Z704 u94 94),Z4587,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1600 u93 93),Z5326,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2439 107),Z5962,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R Z164 u20 20),Z3800,(R Z7510 u116 116),(R Z164 u20 20)⟩,⟨(R u65 Z853 65),(R Z4818 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R (R Z5419 u93 93) u100 100),Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z6394 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4060,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,Z4965,Z1121,Z1121⟩,⟨(R u104 Z2058 104),(R Z5548 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6757,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨(R u92 Z1328 92),(R Z5208 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u107 Z2241 107),(R Z5662 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6871,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7170 u116 116),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5345,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2491 104),Z6042,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z261,Z3854,Z7631,Z261⟩,⟨(R u84 Z903 84),(R Z4843 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),Z5441,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2749 117),Z6570,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5580 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6785,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z579,(R Z4384 u93 93),Z579,Z579⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5234 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u107 Z2275 107),(R Z5691 u100 100),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3352,Z6897,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7276 u116 116),(R u1 Z39 1)⟩,⟨Z780,Z4750,Z780,Z780⟩,⟨Z1715,Z5365,Z1715,Z1715⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3895,Z7800,(R u7 Z304 7)⟩,⟨(R u84 Z947 84),Z4887,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5498,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6698,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z472,Z4248,Z472,Z472⟩,⟨(R Z1207 u20 20),Z5006,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2160 u58 58),Z5602,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3045 121),Z6811,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,Z4441,Z620,Z620⟩,⟨(R u30 Z1453 30),(R Z5255 u100 100),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2342 u125 125),Z5738,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R Z6944 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R Z7421 u116 116),(R u65 Z71 65)⟩,⟨Z806,Z4789,Z806,Z806⟩,⟨(R Z1762 u100 100),Z5397,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2620,Z6266,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),(R Z4004 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R Z4938 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2855 117),Z6731,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z491,Z4283,Z491,Z491⟩,⟨Z1232,Z5054,Z1232,Z1232⟩,⟨(R u107 Z2221 107),Z5637,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3204 126),Z6850,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4496 u100 100),Z657,Z657⟩,⟨(R u30 Z1521 30),Z5286,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2404,Z5788,Z2404,Z2404⟩,⟨Z3470,(R Z7032 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7079,(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z4650,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,(R Z5330 u93 93),Z1604,Z1604⟩,⟨(R u107 Z2444 107),Z5982,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3824,Z7549,(R u84 Z184 84)⟩,⟨Z864,(R Z4825 u93 93),Z864,Z864⟩,⟨Z1828,(R Z5425 u93 93),Z1828,Z1828⟩,⟨Z2669,Z6434,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),(R Z4068 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1127 u94 94),(R Z4969 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2071 104),(R Z5564 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2939 57),(R Z6762 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z553,Z4348,Z553,Z553⟩,⟨(R Z1363 u28 28),Z5220,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,(R Z5667 u100 100),Z2255,Z2255⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7194,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z4734,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),Z6058,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z285,Z3861,Z7708,Z285⟩,⟨Z907,(R Z4848 u100 100),Z907,Z907⟩,⟨(R u117 Z1900 117),(R Z5446 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),Z6606,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4199 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z4990,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z5587 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6790,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z583,(R Z4400 u93 93),Z583,Z583⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5240,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2287,(R Z5696 u100 100),Z2287,Z2287⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7295,(R u1 Z43 1)⟩,⟨Z788,(R Z4772 u100 100),Z788,Z788⟩,⟨Z1729,Z5370,Z1729,Z1729⟩,⟨Z2570,Z6154,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z314 7),Z3974,(R Z7813 u116 116),(R u7 Z314 7)⟩,⟨Z969,Z4893,Z969,Z969⟩,⟨(R u104 Z1953 104),(R (R Z5509 u93 93) u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z478,(R Z4260 u93 93),Z478,Z478⟩,⟨(R u84 Z1213 84),Z5014,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2173,Z5607,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6816 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z626,Z4452,Z626,Z626⟩,⟨Z1464,Z5261,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z5768,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7453,(R u7 (R u1 Z99 1) 7)⟩,⟨Z810,Z4796,Z810,Z810⟩,⟨Z1768,Z5402,Z1768,Z1768⟩,⟨Z2633,Z6322,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1056 117),Z4942,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2859,Z6739,Z2859,Z2859⟩⟩,⟨⟨Z499,Z4294,Z499,Z499⟩,⟨(R u57 Z1253 57),(R Z5194 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2226 107),Z5645,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z6856,Z3211,Z3211⟩⟩,⟨⟨Z680,Z4530,Z680,Z680⟩,⟨Z1560,Z5305,Z1560,Z1560⟩,⟨(R Z2426 u43 43),Z5842,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,Z7044,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7143 u116 116),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z4674,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5335 u93 93),Z1614,Z1614⟩,⟨Z2461,Z6002,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨Z889,Z4831,Z889,Z889⟩,⟨Z1838,(R Z5431 u100 100),Z1838,Z1838⟩,⟨Z2677,Z6462,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z4084,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z4976 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5570 u93 93),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,Z4364,Z561,Z561⟩,⟨(R u92 Z1369 92),(R Z5224 u93 93),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2259,(R Z5680 u100 100),Z2259,Z2259⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7200 u116 116),(R u65 Z31 65)⟩,⟨Z765,Z4738,Z765,Z765⟩,⟨(R u65 Z1700 65),(R Z5355 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),Z6086,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3866,(R Z7728 u116 116),Z290⟩,⟨Z928,Z4863,Z928,Z928⟩,⟨(R u117 Z1911 117),(R Z5453 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6626,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z453,(R Z4208 u100 100),Z453,Z453⟩,⟨(R u71 Z1172 71),(R Z4995 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5592 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6799,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4415 u93 93),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5245,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2310,(R Z5701 u100 100),Z2310,Z2310⟩,⟨Z3376,Z6923,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7370,(R u65 Z63 65)⟩,⟨Z795,Z4781,Z795,Z795⟩,⟨Z1746,Z5376,Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6202,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3986,(R Z7821 u116 116),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4924,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u104 Z1962 104),(R Z5514 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2834,Z6720,Z2834,Z2834⟩⟩,⟨⟨Z483,(R Z4266 u100 100),Z483,Z483⟩,⟨(R u84 Z1220 84),Z5019,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2183,Z5615,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6822,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4472 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5266,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2384 126),Z5773,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7007 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,Z7464,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z825 1),Z4800,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1789 u43 43),Z5407,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,(R Z6342 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z4949,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5534 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u117 Z2864 117),Z6744,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z518 u43 43),Z4304,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1276 121),Z5198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),Z5652,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨Z1574,Z5314,Z1574,Z1574⟩,⟨Z2430,Z5855,Z2430,Z2430⟩,⟨Z3501,(R Z7051 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,Z7154,(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4686,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5340 u100 100),Z1640,Z1640⟩,⟨(R u104 Z2482 104),(R Z6022 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,Z4837,Z895,Z895⟩,⟨(R Z1844 u40 40),Z5436,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2688 u20 20),Z6506,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z4100,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z4980,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5575 u93 93),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u121 Z2952 121),Z6776,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4374 u93 93) u100 100),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1375 92),(R Z5229 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2269 107),(R Z5685 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7269,Z35⟩,⟨Z774,Z4745,Z774,Z774⟩,⟨Z1706,(R Z5360 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6110,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z3881,Z7778,Z294⟩,⟨(R Z941 u20 20),Z4878,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z5492,Z1931,Z1931⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6650,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z461,Z4236,Z461,Z461⟩,⟨Z1197,(R Z5000 u100 100),Z1197,Z1197⟩,⟨Z2145,(R Z5597 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4420 u93 93),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 Z1439 92),(R Z5250 u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2330,Z5712,Z2330,Z2330⟩,⟨Z3385,Z6937,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z7404,(R u65 Z67 65)⟩,⟨Z799,(R Z4785 u93 93),Z799,Z799⟩,⟨Z1758,Z5381,Z1758,Z1758⟩,⟨Z2611,(R Z6226 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),(R Z3996 u93 93),Z7831,(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4931,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1968,(R Z5519 u93 93),Z1968,Z1968⟩,⟨(R Z2851 u53 53),Z6725,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z487,Z4273,Z487,Z487⟩,⟨(R u84 Z1225 84),Z5040,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2188,Z5632,Z2188,Z2188⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6832,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4490 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5272,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2391 126),Z5778,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7016,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z156,Z3778,(R Z7472 u116 116),Z156⟩,⟨(R u65 Z845 65),(R Z4813 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),Z5415,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2660 u116 116),Z6370,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4056,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z4953,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5541 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,Z6749,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z535 107),Z4309,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u30 Z1305 30),Z5203,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2237 107),(R Z5657 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3257,Z6866,Z3257,Z3257⟩⟩,⟨⟨(R Z699 u94 94),Z4571,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1588,Z5320,Z1588,Z1588⟩,⟨(R u107 Z2434 107),Z5862,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7074,(R u1 Z4 1)⟩,⟨Z705,Z4628,Z705,Z705⟩,⟨(R Z1601 u93 93),(R Z5327 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2440 107),Z5970,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R Z165 u20 20),Z3818,Z7513,(R Z165 u20 20)⟩,⟨(R u65 Z854 65),(R Z4819 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5420 u93 93),Z1822,Z1822⟩,⟨Z2665,Z6406,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4062,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1123 u94 94),(R Z4966 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2059 104),(R Z5549 u93 93),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2914 104),Z6758,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z548,Z4330,Z548,Z548⟩,⟨(R Z1339 u94 94),Z5209,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z5664 u100 100),Z2242,Z2242⟩,⟨(R Z3263 u125 125),Z6878,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z7173,(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5346,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z6046,Z2493,Z2493⟩⟩,⟨⟨Z268,Z3858,(R Z7641 u116 116),Z268⟩,⟨(R u84 Z904 84),(R Z4844 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u53 53),Z5442,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2755 117),Z6586,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5584 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),Z6786,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4392 u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5235 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u107 Z2278 107),(R Z5692 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R Z7288 u116 116),(R u1 Z40 1)⟩,⟨Z783,Z4768,Z783,Z783⟩,⟨Z1723,Z5366,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3931,(R Z7801 u116 116),(R u7 Z305 7)⟩,⟨(R u84 Z950 84),Z4888,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5502,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z6702 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨(R u84 Z1209 84),Z5009,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5603,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4443,Z621,Z621⟩,⟨(R u30 Z1455 30),(R Z5256 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2344 u125 125),Z5741,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,Z6950,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z7432 u116 116),Z87⟩,⟨Z807,Z4792,Z807,Z807⟩,⟨Z1763,Z5398,Z1763,Z1763⟩,⟨Z2623,(R Z6286 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1046 u53 53),Z4939,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6732,Z2856,Z2856⟩⟩,⟨⟨Z492,Z4286,Z492,Z492⟩,⟨Z1235,Z5055,Z1235,Z1235⟩,⟨(R u107 Z2222 107),Z5640,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3205 126),Z6852,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,(R Z4504 u100 100),Z663,Z663⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2409,Z5826,Z2409,Z2409⟩,⟨Z3471,(R Z7034 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R Z7080 u116 116),(R u1 Z11 1)⟩,⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u93 93),(R Z5332 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2446 107),Z5986,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R Z189 u100 100),Z3825,(R Z7562 u116 116),(R Z189 u100 100)⟩,⟨Z882,(R Z4826 u100 100),Z882,Z882⟩,⟨Z1832,(R Z5426 u93 93),Z1832,Z1832⟩,⟨Z2671,(R Z6442 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4072,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1128 u94 94),(R Z4971 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2072 104),(R Z5566 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2940 57),Z6764,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨(R Z1364 u28 28),Z5221,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z5669 u100 100),Z2256,Z2256⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7195,(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z4735,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5351,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6070,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3862,(R Z7710 u116 116),Z287⟩,⟨Z908,Z4849,Z908,Z908⟩,⟨(R u117 Z1903 117),(R Z5447 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),Z6614,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,(R Z4200 u93 93),Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z4991 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5588 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4403 u93 93),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5241,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2294 u100 100),(R Z5697 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3372,Z6910,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7298,(R u1 Z44 1)⟩,⟨Z790,Z4773,Z790,Z790⟩,⟨Z1731,Z5371,Z1731,Z1731⟩,⟨Z2576,(R Z6162 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z3976,(R Z7815 u116 116),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),Z4901,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1954 104),(R Z5510 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4262,Z479,Z479⟩,⟨(R u84 Z1215 84),Z5015,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2175,Z5610,Z2175,Z2175⟩,⟨(R u121 Z3057 121),Z6817,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z629,Z4460,Z629,Z629⟩,⟨(R Z1473 u61 61),Z5262,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2377 126),Z5769,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z6980 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,Z7457,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4797,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5403,Z1771,Z1771⟩,⟨Z2651,Z6326,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z4018,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u93 93),Z4945,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2860,Z6740,Z2860,Z2860⟩⟩,⟨⟨Z514,Z4295,Z514,Z514⟩,⟨(R u121 Z1265 121),Z5195,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2228 107),Z5646,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3231,Z6857,Z3231,Z3231⟩⟩,⟨⟨Z682,Z4532,Z682,Z682⟩,⟨Z1566,Z5306,Z1566,Z1566⟩,⟨(R Z2427 u43 43),Z5850,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7145,(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4676,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5337 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6006,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z7608,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),Z4832,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1839 u40 40),Z5432,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2678,Z6478,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z392 1),Z4094,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z4977 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5571 u93 93),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6770,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z564,(R Z4369 u93 93),Z564,Z564⟩,⟨(R u92 Z1370 92),(R Z5225 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2260,(R Z5681 u100 100),Z2260,Z2260⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7220,(R u65 Z32 65)⟩,⟨Z769,(R Z4739 u100 100),Z769,Z769⟩,⟨(R u65 Z1701 65),(R Z5356 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6090,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z291,Z3868,Z7769,Z291⟩,⟨Z932,Z4865,Z932,Z932⟩,⟨(R u117 Z1914 117),Z5468,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6638,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z456,Z4231,Z456,Z456⟩,⟨(R u71 Z1174 71),(R Z4996 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5593 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨(R u92 Z589 92),(R Z4416 u93 93),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5246,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7373,(R u65 Z64 65)⟩,⟨Z796,Z4782,Z796,Z796⟩,⟨Z1755,Z5377,Z1755,Z1755⟩,⟨(R Z2607 u116 116),Z6206,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3987,Z7827,(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4925 u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u104 Z1963 104),(R Z5515 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2847 u53 53),Z6722,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z484,(R Z4267 u100 100),Z484,Z484⟩,⟨(R u84 Z1221 84),Z5020,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2185,Z5616,Z2185,Z2185⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨Z647,(R Z4476 u100 100),Z647,Z647⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5267,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2386 126),Z5774,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3439,Z7009,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,Z7465,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z827 1),(R Z4801 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1790 u43 43),Z5409,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z6346,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z4038,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z4950,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5535 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2865 117),Z6745,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z519 u43 43),Z4306,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1277 121),Z5200,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2234 107),(R Z5653 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6862,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z691,Z4562,Z691,Z691⟩,⟨Z1578,(R Z5315 u100 100),Z1578,Z1578⟩,⟨Z2431,Z5856,Z2431,Z2431⟩,⟨Z3503,Z7053,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,Z7155,(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1649 92),Z5341,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u104 Z2485 104),Z6026,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R Z7616 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,(R Z4838 u100 100),Z899,Z899⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨(R Z2689 u20 20),Z6518,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z418 65),Z4102,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z4981,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5576 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6780,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z576,(R (R Z4376 u93 93) u100 100),Z576,Z576⟩,⟨Z1379,(R Z5230 u93 93),Z1379,Z1379⟩,⟨(R u107 Z2271 107),(R Z5687 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7270 u116 116),(R u1 Z36 1)⟩,⟨Z776,Z4746,Z776,Z776⟩,⟨Z1712,(R Z5361 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z295,Z3882,(R Z7780 u116 116),Z295⟩,⟨(R Z942 u20 20),Z4883,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5493,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6666 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z462,Z4243,Z462,Z462⟩,⟨(R Z1203 u20 20),(R Z5001 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2151,Z5598,Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z594,(R Z4422 u100 100),Z594,Z594⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5251 u100 100),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2332,Z5714,Z2332,Z2332⟩,⟨Z3386,Z6939,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R Z7409 u116 116),(R u65 Z68 65)⟩,⟨Z800,Z4786,Z800,Z800⟩,⟨(R Z1759 u100 100),Z5391,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2612 u116 116),Z6230,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3998,(R Z7838 u116 116),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4934,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1969,(R Z5520 u93 93),Z1969,Z1969⟩,⟨(R u117 Z2852 117),Z6727,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨(R u84 Z1226 84),Z5041,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2216 107),Z5633,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6833,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4491 u100 100),Z652,Z652⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5274,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7018,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3780,(R Z7484 u116 116),Z159⟩,⟨(R u65 Z847 65),(R (R Z4814 u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),Z5416,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2661 u116 116),Z6374,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4057,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z4954 u100 100),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5544 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z6751,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z538 107),Z4311,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5205,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2238 107),(R Z5658 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6867 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4582,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1589,Z5321,Z1589,Z1589⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3519,Z7061,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7075,(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4631,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1602 u93 93),(R (R Z5328 u93 93) u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2441,Z5974,Z2441,Z2441⟩⟩,⟨⟨(R Z166 u20 20),Z3821,(R Z7520 u116 116),(R Z166 u20 20)⟩,⟨(R u65 Z856 65),(R Z4820 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z5421 u93 93),Z1826,Z1826⟩,⟨Z2667,Z6418,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z365 71),(R Z4065 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),(R (R Z4967 u93 93) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2064 104),(R Z5550 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2920 104),Z6760,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z550,Z4342,Z550,Z550⟩,⟨Z1341,(R Z5210 u100 100),Z1341,Z1341⟩,⟨Z2253,(R Z5665 u100 100),Z2253,Z2253⟩,⟨Z3317,(R Z6879 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7179,(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z4724,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5347,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2495 104),Z6050,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z269,Z3859,(R Z7665 u116 116),Z269⟩,⟨(R u84 Z905 84),(R Z4846 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u53 53),(R Z5443 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),(R Z6594 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4191,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z4988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z5585 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z6787,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z581,(R Z4396 u93 93),Z581,Z581⟩,⟨(R u92 Z1426 92),Z5236,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2280,(R Z5693 u100 100),Z2280,Z2280⟩,⟨Z3355,(R Z6899 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R Z7290 u116 116),(R u1 Z41 1)⟩,⟨Z785,(R Z4770 u93 93),Z785,Z785⟩,⟨Z1724,Z5367,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3935,(R Z7806 u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z952 84),Z4891,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1951 104),Z5507,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2815 126),(R Z6710 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z476,Z4255,Z476,Z476⟩,⟨Z1210,Z5010,Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z5605,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6814,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z623,Z4448,Z623,Z623⟩,⟨Z1459,(R Z5257 u100 100),Z1459,Z1459⟩,⟨(R Z2345 u125 125),Z5742,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z6957 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3757,Z7437,Z88⟩,⟨Z808,Z4793,Z808,Z808⟩,⟨(R Z1764 u100 100),Z5400,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2630,Z6298,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z329 71),Z4010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1049 u53 53),(R Z4940 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z6733,Z2857,Z2857⟩⟩,⟨⟨Z493,Z4291,Z493,Z493⟩,⟨(R u57 Z1239 57),Z5056,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2223 107),Z5641,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3207 126),Z6853,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4508 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1554,Z5300,Z1554,Z1554⟩,⟨Z2411,Z5829,Z2411,Z2411⟩,⟨Z3472,Z7037,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7137,(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5333 u93 93),Z1606,Z1606⟩,⟨Z2451,Z5994,Z2451,Z2451⟩⟩,⟨⟨Z194,Z3826,Z7598,Z194⟩,⟨(R Z885 u20 20),Z4828,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z5429 u93 93),Z1833,Z1833⟩,⟨Z2672,Z6446,Z2672,Z2672⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4076 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1129,(R Z4972 u93 93),Z1129,Z1129⟩,⟨(R u104 Z2076 104),(R Z5567 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2945 57),Z6766,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,Z4352,Z557,Z557⟩,⟨(R Z1365 u28 28),(R Z5222 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,(R Z5670 u100 100),Z2257,Z2257⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7198,(R u65 Z29 65)⟩,⟨Z754,Z4736,Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z5352 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6074,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3863,Z7714,Z288⟩,⟨Z910,Z4861,Z910,Z910⟩,⟨(R u117 Z1905 117),(R Z5448 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6618,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z440,Z4204,Z440,Z440⟩,⟨(R u71 Z1169 71),(R Z4992 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5590 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6797,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4404 u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5242,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2295,(R Z5699 u100 100),Z2295,Z2295⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7300,(R u1 Z45 1)⟩,⟨Z791,Z4774,Z791,Z791⟩,⟨Z1743,Z5372,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z6182,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3984,(R Z7817 u116 116),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4921,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1957,(R Z5511 u93 93),Z1957,Z1957⟩,⟨Z2830,Z6716,Z2830,Z2830⟩⟩,⟨⟨Z481,Z4263,Z481,Z481⟩,⟨Z1217,Z5016,Z1217,Z1217⟩,⟨Z2177,Z5612,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6820,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z632,Z4464,Z632,Z632⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5263,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2380 126),Z5771,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6983,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R Z7459 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z4798,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),Z5405,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6334,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z4022,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z4946,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5531 u93 93) u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u117 Z2862 117),Z6741,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z515 u43 43),Z4296,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),(R Z5196 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2230 107),Z5650,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6859,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z683,Z4535,Z683,Z683⟩,⟨Z1571,Z5310,Z1571,Z1571⟩,⟨(R u107 Z2428 107),Z5852,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7148,(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4683,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1637 92),(R Z5338 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6014,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R Z7610 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),Z4833,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1842,Z5433,Z1842,Z1842⟩,⟨Z2680,(R Z6486 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z4096,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z4978 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2080 104),(R Z5572 u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2949 121),Z6772,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4371 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1372 92),(R Z5227 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2261,(R Z5682 u100 100),Z2261,Z2261⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7262,(R u65 Z33 65)⟩,⟨Z770,Z4741,Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z5357 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z6094 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z3875,Z7772,Z292⟩,⟨(R Z938 u20 20),Z4866,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z5471,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),Z6642,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z4997 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5595 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6803,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z590,(R Z4417 u93 93),Z590,Z590⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5247 u100 100),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5706 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z6934,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7375 u116 116),(R u65 Z65 65)⟩,⟨Z797,Z4783,Z797,Z797⟩,⟨Z1756,Z5379,Z1756,Z1756⟩,⟨(R Z2608 u116 116),Z6218,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3988,(R Z7828 u116 116),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4926,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u104 Z1965 104),(R Z5516 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2848 u53 53),Z6723,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z485,(R Z4268 u100 100),Z485,Z485⟩,⟨Z1222,Z5031,Z1222,Z1222⟩,⟨Z2186,Z5625,Z2186,Z2186⟩,⟨(R (R Z3092 u58 58) u64 64),Z6826,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4484 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5270,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2388 126),Z5776,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7012,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R Z7466 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),Z4803,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5410,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z6354,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1087 30),Z4951,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2016 71),(R Z5539 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2866 117),(R Z6746 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u107 Z526 107),Z4307,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1282 u93 93),Z5201,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u107 Z2235 107),(R Z5655 u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3254,Z6863,Z3254,Z3254⟩⟩,⟨⟨Z693,Z4566,Z693,Z693⟩,⟨Z1579,Z5316,Z1579,Z1579⟩,⟨(R u107 Z2432 107),Z5860,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R Z7156 u116 116),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z4691,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5342,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z6030,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R Z7628 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z901 84),(R Z4839 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨(R u117 Z2746 117),Z6522,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4103,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z4983,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5578 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6782,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z577,(R Z4379 u93 93),Z577,Z577⟩,⟨Z1393,(R Z5232 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2272 107),(R Z5688 u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7274,(R u1 Z37 1)⟩,⟨Z777,Z4748,Z777,Z777⟩,⟨Z1713,(R Z5362 u100 100),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z296,Z3883,(R Z7792 u116 116),Z296⟩,⟨Z943,Z4884,Z943,Z943⟩,⟨(R (R Z1947 u40 40) u54 54),Z5494,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6690,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z467,Z4244,Z467,Z467⟩,⟨(R Z1204 u20 20),Z5002,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5600,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6809,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,(R Z4424 u100 100),Z599,Z599⟩,⟨(R u92 Z1443 92),(R Z5252 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2334,Z5715,Z2334,Z2334⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,Z7416,(R u65 Z69 65)⟩,⟨Z803,(R Z4787 u100 100),Z803,Z803⟩,⟨(R Z1760 u100 100),Z5394,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z6234,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4000,(R Z7849 u116 116),(R u71 Z325 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4935,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1975,(R (R Z5521 u93 93) u100 100),Z1975,Z1975⟩,⟨(R u117 Z2853 117),Z6728,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z489,Z4275,Z489,Z489⟩,⟨(R u84 Z1227 84),Z5045,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2217 107),Z5635,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u92 Z3107 92),Z6848,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z653,(R Z4492 u100 100),Z653,Z653⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5275,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2394 126),Z5786,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,(R Z7020 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,(R Z7486 u116 116),(R Z162 u20 20)⟩,⟨(R u65 Z849 65),(R Z4815 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),Z5417,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2662 u116 116),Z6386,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5545 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2885,Z6752,Z2885,Z2885⟩⟩,⟨⟨Z540,(R Z4315 u93 93),Z540,Z540⟩,⟨(R u92 Z1316 92),Z5206,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u107 Z2239 107),(R Z5660 u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6868,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4584,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1597,Z5322,Z1597,Z1597⟩,⟨Z2437,Z5954,Z2437,Z2437⟩,⟨Z3521,Z7069,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z7076,(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u93 93),(R Z5329 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2443,Z5978,Z2443,Z2443⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R Z7537 u116 116),(R u84 Z181 84)⟩,⟨Z859,(R Z4824 u93 93),Z859,Z859⟩,⟨Z1827,(R Z5424 u93 93),Z1827,Z1827⟩,⟨Z2668,Z6422,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4067 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1126 u94 94),(R Z4968 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2070 104),(R Z5560 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6761,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z551,Z4347,Z551,Z551⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨Z2254,(R Z5666 u100 100),Z2254,Z2254⟩,⟨Z3318,(R Z6881 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7185,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4732,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5349,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2498 104),Z6054,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z270,Z3860,(R Z7703 u116 116),Z270⟩,⟨(R u84 Z906 84),(R Z4847 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R Z5444 u100 100),Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z6602,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4192,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z5586 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6789,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4399 u93 93),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1427 92),Z5237,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2281,(R Z5695 u100 100),Z2281,Z2281⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7294,(R u1 Z42 1)⟩,⟨Z787,Z4771,Z787,Z787⟩,⟨Z1726,Z5368,Z1726,Z1726⟩,⟨Z2560,Z6142,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z3955,Z7812,(R u7 Z308 7)⟩,⟨Z958,Z4892,Z958,Z958⟩,⟨(R u104 Z1952 104),Z5508,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2816 126),Z6713,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z477,(R Z4259 u93 93),Z477,Z477⟩,⟨Z1212,Z5011,Z1212,Z1212⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨(R u121 Z3055 121),Z6815,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z625,Z4450,Z625,Z625⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z5744,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z6964,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R Z7442 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z809,Z4794,Z809,Z809⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2632,Z6318,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1053 117),Z4941,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z6735,Z2858,Z2858⟩⟩,⟨⟨Z496,Z4292,Z496,Z496⟩,⟨(R u57 Z1248 57),Z5193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2224 107),Z5642,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6854 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨Z1557,Z5301,Z1557,Z1557⟩,⟨(R Z2423 u43 43),Z5841,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,Z7141,(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1608 30),(R Z5334 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7603 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z887 u20 20),Z4830,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,(R Z5430 u93 93),Z1834,Z1834⟩,⟨Z2674,Z6450,Z2674,Z2674⟩⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z4973 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5569 u93 93),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u57 Z2946 57),Z6767,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z559,Z4362,Z559,Z559⟩,⟨(R u92 Z1368 92),(R (R Z5223 u93 93) u100 100),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2258,(R Z5671 u100 100),Z2258,Z2258⟩,⟨Z3323,Z6886,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7199,(R u65 Z30 65)⟩,⟨Z758,(R Z4737 u93 93),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5353 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z6078,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3864,(R Z7716 u116 116),Z289⟩,⟨Z915,Z4862,Z915,Z915⟩,⟨(R u117 Z1909 117),(R Z5452 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6622 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z452,(R Z4207 u100 100),Z452,Z452⟩,⟨(R u71 Z1171 71),(R Z4994 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5591 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6798,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z587,(R Z4412 u93 93),Z587,Z587⟩,⟨(R u92 Z1432 92),Z5244,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2308,(R Z5700 u100 100),Z2308,Z2308⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7367,(R u65 Z62 65)⟩,⟨Z794,Z4777,Z794,Z794⟩,⟨Z1744,Z5375,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6190,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3985,Z7819,(R u7 Z317 7)⟩,⟨(R u84 Z999 84),(R Z4923 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1961 104),(R Z5513 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2833,Z6718,Z2833,Z2833⟩⟩,⟨⟨Z482,Z4264,Z482,Z482⟩,⟨(R u84 Z1219 84),Z5018,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2180,Z5614,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6821,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,(R Z4470 u100 100),Z638,Z638⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5265,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2382 126),Z5772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z6990 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R Z4799 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5406,Z1788,Z1788⟩,⟨Z2655,Z6338,Z2655,Z2655⟩⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5532 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2863 117),Z6742,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z517 u43 43),Z4303,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1271 121),Z5197,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2232 107),Z5651,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6860,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z687,Z4542,Z687,Z687⟩,⟨Z1572,(R Z5313 u93 93),Z1572,Z1572⟩,⟨Z2429,Z5854,Z2429,Z2429⟩,⟨Z3500,Z7050,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R Z7150 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4684,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1638 92),(R Z5339 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6018,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3831,Z7614,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),Z4836,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1843 u40 40),Z5435,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2683,Z6502,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z402 1),Z4098,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R Z4979 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5574 u93 93),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u121 Z2951 121),Z6773,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,(R Z4372 u93 93),Z573,Z573⟩,⟨(R u92 Z1373 92),(R Z5228 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2262,(R Z5684 u100 100),Z2262,Z2262⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7265,(R u65 Z34 65)⟩,⟨Z771,Z4744,Z771,Z771⟩,⟨(R u65 Z1704 65),(R Z5358 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6102,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z293,Z3880,(R Z7774 u116 116),Z293⟩,⟨(R Z940 u20 20),Z4867,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6646 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z460,Z4235,Z460,Z460⟩,⟨Z1182,(R Z4999 u100 100),Z1182,Z1182⟩,⟨Z2140,(R Z5596 u100 100),Z2140,Z2140⟩,⟨(R u57 Z3020 57),(R Z6804 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4419 u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5248 u100 100),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5707 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z6935,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7393 u116 116),(R u65 Z66 65)⟩,⟨Z798,Z4784,Z798,Z798⟩,⟨Z1757,Z5380,Z1757,Z1757⟩,⟨(R Z2610 u116 116),Z6222,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3990,(R Z7830 u116 116),(R u71 Z321 71)⟩,⟨(R u84 Z1008 84),Z4927,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1966 104),(R Z5518 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2850,Z6724,Z2850,Z2850⟩⟩,⟨⟨Z486,Z4271,Z486,Z486⟩,⟨Z1223,Z5036,Z1223,Z1223⟩,⟨Z2187,Z5630,Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6831,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4486 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5271,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2390 126),Z5777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7014 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z7470,Z141⟩,⟨(R u65 Z843 65),Z4812,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1802 107),Z5411,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2659,Z6358,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z339 7),Z4046,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z4952 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5540 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,Z6748,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z529 107),Z4308,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1288,Z5202,Z1288,Z1288⟩,⟨(R u107 Z2236 107),(R Z5656 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,Z6865,Z3255,Z3255⟩⟩,⟨⟨Z696,Z4570,Z696,Z696⟩,⟨Z1586,Z5317,Z1586,Z1586⟩,⟨(R u107 Z2433 107),Z5861,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3506,Z7056,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7168 u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z4700,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5344,Z1659,Z1659⟩,⟨(R u104 Z2489 104),Z6038,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z247,Z3840,(R Z7630 u116 116),Z247⟩,⟨(R u84 Z902 84),(R Z4842 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z5440,Z1893,Z1893⟩,⟨(R u117 Z2748 117),(R Z6526 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4112,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z4984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z5579 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z6784,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4383 u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1421 92),(R Z5233 u93 93),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u107 Z2274 107),(R Z5690 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,Z7275,(R u1 Z38 1)⟩,⟨Z779,Z4749,Z779,Z779⟩,⟨Z1714,Z5363,Z1714,Z1714⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z3885,Z7799,Z297⟩,⟨(R u84 Z945 84),Z4886,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5497,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R Z6694 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z470,Z4246,Z470,Z470⟩,⟨(R Z1205 u20 20),Z5004,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5601,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6810,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4430,Z609,Z609⟩,⟨(R u30 Z1450 30),(R Z5253 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2336,Z5731,Z2336,Z2336⟩,⟨Z3390,Z6943,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,Z7419,(R u65 Z70 65)⟩,⟨Z805,Z4788,Z805,Z805⟩,⟨(R Z1761 u100 100),Z5395,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2619,Z6262,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),(R Z4002 u100 100),(R Z7852 u116 116),(R u71 Z326 71)⟩,⟨Z1023,Z4937,Z1023,Z1023⟩,⟨Z1977,(R (R Z5522 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u117 Z2854 117),(R Z6729 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z490,Z4276,Z490,Z490⟩,⟨Z1228,Z5050,Z1228,Z1228⟩,⟨(R u107 Z2220 107),Z5636,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6849,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R Z4494 u100 100),Z654,Z654⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5276,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2401,Z5787,Z2401,Z2401⟩,⟨Z3469,(R Z7025 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z163,Z3799,(R Z7488 u116 116),Z163⟩,⟨(R u65 Z851 65),(R Z4816 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z5418 u93 93),Z1820,Z1820⟩,⟨(R Z2663 u116 116),Z6390,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,Z4964,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5546 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6756,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4316 u93 93),Z546,Z546⟩,⟨(R u92 Z1317 92),Z5207,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u107 Z2240 107),(R Z5661 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6870,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4585,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1598,Z5325,Z1598,Z1598⟩,⟨(R u107 Z2438 107),Z5958,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,Z7070,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35707 ok35707)
