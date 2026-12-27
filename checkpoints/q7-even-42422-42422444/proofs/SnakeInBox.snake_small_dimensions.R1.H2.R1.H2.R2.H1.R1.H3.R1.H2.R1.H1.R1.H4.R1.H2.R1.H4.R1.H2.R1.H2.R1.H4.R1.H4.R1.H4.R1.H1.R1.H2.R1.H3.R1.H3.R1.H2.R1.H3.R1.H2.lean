import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s29409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144040757645852683) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 1103496267847827476) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129454063665) (lf 909815090625413152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112160656171140) (lf 8855355973274968883224) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288719399) (lf 8265105214304626065460) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 1103496271203270726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 792726999885283370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256777027746147745798) (lf 8412553052910864777244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120623157) (lf 918836586618650682) (lf 8120623157) (lf 8120623157)) (node (lf 8265136760400524181660) (lf 7674728314962298044424) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244321)) (node (node (lf 15944730714125) (lf 8486421100596199784488) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 8855473100950141190230) (lf 13758931139) (lf 13758931139)) (node (lf 7047258181) (lf 855765300040679444) (lf 7047258181) (lf 7047258181)) (lf 3539291))) (node (node (node (lf 1089541) (lf 7895963151853741735960) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 8855419034664868462636) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292496) (lf 1103496268250480666) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 7453367399271520305184) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 9371909843336049639448) (lf 5435957257) (lf 5435957257)) (node (lf 16107577512) (lf 9371954894725486215220) (lf 16107577512) (lf 16107577512)) (node (lf 1777753) (lf 5903588682303826657288) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 909823888732012592) (lf 3252619) (lf 3252619))) (node (node (lf 1677910037) (lf 9371972895929856196636) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814629418) (lf 1080966173204283450) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862871) (lf 7453160222693544607756) (lf 140202833862871) (lf 140202833862871)) (lf 3178801)) (node (node (lf 121506572181645) (lf 8412697174696010661928) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172895966150788) (lf 1026943868396666976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 8191075027137100775446) (lf 135805726941383) (lf 135805726941383)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 774702706844860440) (lf 13221666949) (lf 13221666949)) (node (lf 96768366002312) (lf 6863008549512073887796) (lf 96768366002312) (lf 96768366002312)) (node (lf 14295916739) (lf 134702925594660) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 91266444738596) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1143997876692516888) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 837769594302578742) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 7969669054559328321544) (lf 14564384921) (lf 14564384921)) (node (lf 3326221) (lf 936853183077679166) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 6715425583125804515368) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 9371972922318135263308) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 7969786150348663422988) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375425)) (node (node (lf 1827007) (lf 1080956277599633448) (lf 1827007) (lf 1827007)) (node (lf 14027366537) (lf 1103463281693196296) (lf 14027366537) (lf 14027366537)) (node (lf 62129454227497) (lf 7453376400973216923670) (lf 62129454227497) (lf 62129454227497)) (lf 3416479))) (node (node (node (lf 92369178402948) (lf 7822239225953552613400) (lf 92369178402948) (lf 92369178402948)) (node (lf 1417261) (lf 837768494790950964) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1103490772168654896) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264484952) (lf 7453277330577507614758) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99516071190661) (lf 8855211860285916020764) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 981884782378696758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 6494001586253917896712) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 50031738724379) (lf 8043600163634562908200) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8855464092651374805076) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7010438369321756573716) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1103463281961631756) (lf 1679437) (lf 1679437)) (node (lf 827469) (lf 7453277323980437848090) (lf 827469) (lf 827469)) (lf 819754091852234763)))) (node (node (node (node (lf 548869) (lf 6715317487938654404632) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 8265096202707324796972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 134700241027094) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 7010510433512864399392) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 139275) (lf 8265096191712208519192) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 963869284357554228) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 1103496271471706186) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061708850118846) (lf 7453367404769078444074) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10268893331) (lf 8412670146501176623132) (lf 10268893331) (lf 10268893331)) (node (lf 8120623129) (lf 9371900854828492554298) (lf 8120623129) (lf 8120623129)) (node (lf 69825498701915) (lf 7674755336560062316552) (lf 69825498701915) (lf 69825498701915)) (lf 3309861)) (node (node (lf 1279039888305635340) (lf 7896161319033439420456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 1144031961552978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370116) (lf 8191264177221939052564) (lf 134155788370116) (lf 134155788370116)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 8855193843688383250456) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 8855446056262632734764) (lf 2751782921) (lf 2751782921)) (node (lf 16174948557) (lf 1103475377931894816) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 7674755349754201849888) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 9371927857734559154200) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 7969624018563054534664) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 7969876249829001691198) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 6641602578033813061672) (lf 1677910025) (lf 1677910025)) (node (lf 105016045559979) (lf 8412679180088710447180) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070935) (lf 7969687071156861091852) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 9371927866530652176424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511622) (lf 1144037459111116896) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1108016365720846502) (lf 7453232285785140805654) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547))) (node (node (node (lf 319495) (lf 7527082313574408159256) (lf 319495) (lf 319495)) (node (lf 11812544648) (lf 8043600170231632674868) (lf 11812544648) (lf 11812544648)) (node (lf 14430134419) (lf 134704133701668) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 972874282441244708) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 7895963154052764991516) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 918834387595395126) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272217) (lf 7969687068957837836296) (lf 15101272217) (lf 15101272217)) (node (lf 3260687) (lf 7969903274725300846660) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507017) (lf 7896017203845363302440) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576148527) (lf 1144026463994839116) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 8191210129628363997196) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 53328528777241) (lf 7527082324569524437036) (lf 53328528777241) (lf 53328528777241)) (node (lf 114362498449544) (lf 134699301502984) (lf 114362498449544) (lf 114362498449544)) (node (lf 13282196226605860044840) (lf 909809595080851478) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3441023))) (node (node (node (lf 614411) (lf 8412535036313332006936) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8412634130898297126964) (lf 3020251173) (lf 3020251173)) (node (lf 9003002018649834406084) (lf 134701986414640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 7453340380972290916390) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 7822230220953321111580) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 747672311913824264) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 10404369013426299748362) (lf 8855256902879259574312) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 1080980466855444564) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7969687075554907602964) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 11476983971) (lf 8855256905078282829868) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1103486371706159116) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 7969849208440028119066) (lf 69826572574823) (lf 69826572574823)) (lf 100063611633675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412417942723020161048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 954857687056285740) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1103496267982045206) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731607728) (lf 7969759139746015428640) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385031) (lf 954846691940007960) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1103503968455868496) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067249) (lf 7969903260431649685546) (lf 17249067249) (lf 17249067249))) (node (node (lf 14429659287) (lf 963856090218020892) (lf 14429659287) (lf 14429659287)) (node (lf 8120606761) (lf 981886981401952314) (lf 8120606761) (lf 8120606761)) (node (lf 69825364451415) (lf 936823496263729160) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 86322065875085) (lf 8855392010868080934952) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 8855464095949909688410) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 7453178242589612261398) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 7527046284777389129752) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 8855464070661142249516) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 1103490771094913056) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7969930276531855818784) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1008889887468552216) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1080962874669400116) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 7453151213295266594824) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 891817186803892286) (lf 3260681) (lf 3260681))) (node (node (lf 2214797333) (lf 7822194198753371848744) (lf 2214797333) (lf 2214797333)) (node (lf 846779546229620890) (lf 8412697194487219961932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 909804095509135372) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 1319063) (lf 1008898683561574440) (lf 1319063) (lf 1319063)) (node (lf 126458200121538) (lf 1080989262948466788) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870067985174806694) (lf 7231979443291280621590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 8264952076524132401176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833034) (lf 8855256909476329340980) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1744981) (lf 134706147213348) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 936853181466918948) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516071190675) (lf 8855193845887406506012) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 954863184614424630) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224275530) (lf 7231844327605877866504) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 7969930299621600002122) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394313) (lf 8486313014205142695976) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866551) (lf 963886876543598676) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 7674755338759085572108) (lf 141302345441441) (lf 141302345441441)) (lf 3162439)) (node (node (lf 10625756950164750401552) (lf 8264952087519248678956) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 7010483408616565243930) (lf 15235375275) (lf 15235375275)) (lf 1035911484024225803))) (node (node (node (lf 81000833945388945089052676) (lf 9371765728147973521432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 8043735278220454035508) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834291348) (lf 1103503967247908926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 7674755353052736733222) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 8486313007608072929308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161190) (lf 8855473083357955145782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 7674611221371986198536) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 120409073885339) (lf 8264979106917989695528) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 8412724221582542372950) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 972858889278357524) (lf 1892579) (lf 1892579)) (lf 3539285)) (node (node (lf 15235113123) (lf 8855274919476792344620) (lf 15235113123) (lf 15235113123)) (node (lf 12248998395249496195084) (lf 1103503963892465676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735783) (lf 7453376403172240179226) (lf 140203907735783) (lf 140203907735783)) (lf 1035945568885194763)))) (node (node (node (node (lf 1335443) (lf 6346436649659320827928) (lf 1335443) (lf 1335443)) (node (lf 126456052375714) (lf 8486466138791496826924) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 134700509462554) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674701306558673305632) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 8412679151501408124952) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 8412724202890844700724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 134704670769240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 8781623050071129653290) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198226) (lf 9371954881531346681884) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 991257) (lf 8855464078357723643962) (lf 991257) (lf 991257)) (node (lf 12913288357932669026382) (lf 7453151215494289850380) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195179)) (node (node (lf 121506840682645) (lf 8486466136592473571368) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377247941) (lf 1080983765390327898) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 7231844335302459260950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 8264916047727113371672) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 1035922480349102124) (lf 3288670217) (lf 3288670217)) (node (lf 5839151123) (lf 1103503965234642976) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 792724797103849508) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1026904285978066968) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 6272568599774962565128) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 909831585313407038) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 8412490009113151242280) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 8855446073854818779212) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 7010528436916257636364) (lf 53332287299617) (lf 53332287299617)) (lf 3211583)) (node (node (lf 1564827) (lf 9371972902526925963304) (lf 1564827) (lf 1564827)) (node (lf 14564335815) (lf 9372026979807314968678) (lf 14564335815) (lf 14564335815)) (node (lf 66528037642343) (lf 855766399552307222) (lf 66528037642343) (lf 66528037642343)) (lf 3506553))) (node (node (node (lf 9740061028098951421958) (lf 810731503863889944) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11611234467) (lf 8043618184630142189620) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522515988) (lf 1103500667102363686) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577650871) (lf 999910174259494948) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 963870383869182006) (lf 4228309031) (lf 4228309031)) (node (lf 12765570287405265141786) (lf 882780298319003656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162391) (lf 972891875701358672) (lf 3162391) (lf 3162391))) (node (node (lf 972861642219094152) (lf 6863008542915004121128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516129) (lf 8486511196778003169364) (lf 516129) (lf 516129)) (node (lf 9445746397716005191840) (lf 8191327223218675843084) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342663)) (node (node (lf 123705863938201) (lf 810742498980167724) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758980291) (lf 1103500665089097736) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 909811792090529818) (lf 15168258218) (lf 15168258218)) (lf 1035920280117379083))) (node (node (node (lf 112710479093893) (lf 837753101628162072) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123788) (lf 8855392017465150701620) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641372183) (lf 1103500669115629636) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 8781559997477323096102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230220957885309060) (lf 8412535038512355262492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 1144014369366933558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 7453340364479616499720) (lf 15101304989) (lf 15101304989)) (lf 3490077)) (node (node (lf 981886983818403986) (lf 837761897721184296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 7969786154746709934100) (lf 1859747) (lf 1859747)) (lf 3359067)) (node (node (lf 55528894308389) (lf 8043699245025388494892) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724033677) (lf 1103473178103300116) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211049) (lf 909811794104107034) (lf 7584211049) (lf 7584211049)) (lf 125352379449351))))) (node (node (node (node (node (lf 90117) (lf 6198808653873847435288) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 918828890037256236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 1103503964429336596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363537) (lf 936836688792289312) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 112161729912964) (lf 918817894920978456) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449485359) (lf 8412679166894570913844) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 1103503967784779846) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310388927) (lf 7453340383171314171946) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546404981246148614) (lf 837755300651417628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450601) (lf 8412670162993851039802) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 8191237149027105013768) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 18143888187405) (lf 8855355982071061905448) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 1035945570093285462) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 7453376399873705295892) (lf 57731139018789) (lf 57731139018789)) (lf 3162463))) (node (node (node (lf 872488965) (lf 8264898033328603856920) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 981879284820557868) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716465226540220432) (lf 1103503964831989786) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007219) (lf 7674728328156437577760) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 8265123213309972791320) (lf 5436088337) (lf 5436088337)) (node (lf 131953275011240) (lf 8486529193584326639668) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348821) (lf 7231754255613330292744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 972874283515314224) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 1035913684256079900) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629402) (lf 1144016568390189114) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321431) (lf 7674521151578461880332) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 6936696433977169445004) (lf 8486484150990983086120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 9371972933313251541088) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 720658410730946582) (lf 135805726941351) (lf 135805726941351)) (lf 3359091))) (node (node (node (lf 882786900221427845) (lf 9371720692151699734552) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11812544678) (lf 7527091336166825705524) (lf 11812544678) (lf 11812544678)) (node (lf 14295916691) (lf 134703328296996) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 909820588183601188) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 6346436651858344083484) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 9371783759039157452854) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 675614717875765256) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 6862999535715749363752) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341815) (lf 1035940072535146572) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212113) (lf 792710507210866700) (lf 123710025212113) (lf 123710025212113)) (lf 3408193)) (node (node (lf 999903581619568790) (lf 9372026945722454507560) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14564237449) (lf 1103464381204840456) (lf 14564237449) (lf 14564237449)) (node (lf 66527500738601) (lf 7674755344256643710998) (lf 66527500738601) (lf 66527500738601)) (lf 3359103))) (node (node (node (lf 106507) (lf 7896026202248525037592) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 9371783757939645825076) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 1103496269726875696) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105589) (lf 7969786164642314584102) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235077) (lf 774704905868115996) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 9371927874227233570870) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 7305658325498614562824) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 10404224881745549475850) (lf 8264961092519480180776) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033730115) (lf 1026937271326900308) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 3422855203) (lf 8043600165833586163756) (lf 3422855203) (lf 3422855203)) (node (lf 44535388921925) (lf 1103464381473275916) (lf 44535388921925) (lf 44535388921925)) (node (lf 827437) (lf 7969786158045244817434) (lf 827437) (lf 827437)) (lf 1035926877187244043)))) (node (node (node (node (lf 548875) (lf 6862891440528599253016) (lf 548875) (lf 548875)) (node (lf 100616656707747) (lf 8412670155297269645356) (lf 100616656707747) (lf 100616656707747)) (node (lf 6376005711) (lf 1103475377260806166) (lf 6376005711) (lf 6376005711)) (node (lf 140753663541456) (lf 7453232291282698944544) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 385041) (lf 8412670144302153367576) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 9371909858729212428340) (lf 4228243495) (lf 4228243495)) (node (lf 119311441649815) (lf 1103503968053215306) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061708849987774) (lf 7969876238833885413418) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 100615582834835) (lf 8855392004271011168284) (lf 100615582834835) (lf 100615582834835)) (node (lf 434217) (lf 8412679170193105797178) (lf 434217) (lf 434217)) (node (lf 53332690001999) (lf 8191264170624869285896) (lf 53332690001999) (lf 53332690001999)) (lf 3162407)) (node (node (lf 1279038238836817932) (lf 8265096200508301541416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 16376439010) (lf 8191327227616722354196) (lf 16376439010) (lf 16376439010)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 756688308335345688) (lf 1409392645) (lf 1409392645)) (node (lf 7046766631) (lf 1008900882584829996) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353741) (lf 1103478676466827296) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 7969903254934091546656) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 5534689829625983565832) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 882809987549134910) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 6715389554328785485864) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295844221098) (lf 8486466156383682871372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114587355) (lf 7453205258689818394636) (lf 17114587355) (lf 17114587355)) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 8412724196293774934056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036163) (lf 8855473108646722584676) (lf 14430036163) (lf 14430036163)) (node (lf 1071983720075411622) (lf 7453250300183650320406) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539315))) (node (node (node (lf 581639) (lf 7822230218754297856024) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8264961099116549947444) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 134704670638116) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 96764002959396) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 8264898035527627112476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 7896161326730020814902) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008925627905638552) (lf 720650709586149384) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293455) (lf 7674755370644922777670) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 8043591156435308150824) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 8265105231896812109908) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 855760901994168332) (lf 123709890961569) (lf 123709890961569)) (lf 3178821)) (node (node (lf 2214830097) (lf 7822230229749414133804) (lf 2214830097) (lf 2214830097)) (node (lf 118760544960648) (lf 1103473177297993736) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040878283) (lf 8781559988681230073878) (lf 16040878283) (lf 16040878283)) (lf 3506559))) (node (node (node (lf 1155085) (lf 8486322012608304431128) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 8855355988668131672116) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834406036) (lf 1103489673596534846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 855775195645329446) (lf 2007229) (lf 2007229))) (node (node (lf 117110136348821) (lf 8043591149838238384156) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 8781397851398063046664) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)) (node (node (lf 14698127515) (lf 819747499211669544) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 1144030862041350228) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 7010483405318030360596) (lf 1876195) (lf 1876195)) (lf 3391829)) (node (node (lf 12013854883) (lf 819749698234925100) (lf 12013854883) (lf 12013854883)) (node (lf 5436448837) (lf 1103489670241091596) (lf 5436448837) (lf 5436448837)) (node (lf 13503584177088541343790) (lf 855768598575562778) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1035930175722176523)))) (node (node (node (node (lf 1204357) (lf 8855139800492854706200) (lf 1204357) (lf 1204357)) (node (lf 100066833784994) (lf 9371900847131911159852) (lf 100066833784994) (lf 100066833784994)) (node (lf 6375989319) (lf 1103503964563554326) (lf 6375989319) (lf 6375989319)) (node (lf 140753663295664) (lf 7453277327278972731424) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 647215) (lf 9371900836136794882072) (lf 647215) (lf 647215)) (node (lf 3288703017) (lf 8855419039062914973748) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 134704133898320) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 8191264189316566958122) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782161559) (lf 8412697168098940895260) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120606745) (lf 8412724206189379584058) (lf 8120606745) (lf 8120606745)) (node (lf 69825364451407) (lf 8191327221019652587528) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 103914386186389) (lf 954855488033030184) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369674949) (lf 1026940569861783642) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 7674539171474529533974) (lf 61029942616103) (lf 61029942616103)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 7822194189957278826520) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 1026915281094344748) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 1103492970118201376) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8191291205416773091360) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 9371954879332323426328) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1144013269855305780) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 7969660047360073564168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7674755366246876266558) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 7895981175048344272936) (lf 1677893641) (lf 1677893641)) (node (lf 12685107381) (lf 981896877006602316) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 972854491231846412) (lf 53332690018385) (lf 53332690018385)) (lf 3440955)) (node (node (lf 1564833) (lf 8486529186987256873000) (lf 1564833) (lf 1564833)) (node (lf 14027382981) (lf 9372026978707803340900) (lf 14027382981) (lf 14027382981)) (node (lf 62129454243941) (lf 7453340372176197894166) (lf 62129454243941) (lf 62129454243941)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 8412526029114077249560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520700901422022666) (lf 819754096281436212) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734814781461) (lf 1103489671985922086) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 972881979022753828) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235091) (lf 756690507358601244) (lf 117108257235091) (lf 117108257235091)) (node (lf 134153036538004) (lf 9371900852629469298742) (lf 134153036538004) (lf 134153036538004)) (node (lf 1558297154224275482) (lf 7453205256490795139080) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277077) (lf 936859780147445834) (lf 3277077) (lf 3277077))) (node (node (lf 720660063086346376) (lf 8855247895680004816936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114325175) (lf 8412697198885266473044) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 7969903243938975268876) (lf 141302345375905) (lf 141302345375905)) (lf 3211591)) (node (node (lf 10805813401) (lf 8412526040109193527340) (lf 10805813401) (lf 10805813401)) (node (lf 99739700883462732043010058) (lf 1103489669972656136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761226) (lf 7453205266386399789082) (lf 15973761226) (lf 15973761226)) (lf 1080947480969019399))) (node (node (node (lf 81000834017446539126980612) (lf 7527109335172172431384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 8265096207105371308084) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 134702925938750) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 7969903258232626429990) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7822230220957885309074) (lf 8855247889082935050268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161174) (lf 1035927977907241014) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853149) (lf 7969759126551875895304) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 14698111123) (lf 8412553059507934543912) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 8855446079352376918102) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 7453232284685629177876) (lf 15504007363) (lf 15504007363)) (lf 3359063)) (node (node (lf 1017911383730471075) (lf 837764096744439852) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 114912724082829) (lf 134699570495500) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 7674755346455666966554) (lf 17114718439) (lf 17114718439)) (lf 1035947767908483083)))) (node (node (node (node (lf 1597587) (lf 6641584554839210524696) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 8855401020266358947884) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 1103475377529241626) (lf 53331750412365) (lf 53331750412365)) (node (lf 1666396739890462770) (lf 7969849211738563002400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 8486466127796380549144) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 8486511179185817124916) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 134705073422430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 7453340386469849055280) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 8486529180390187106332) (lf 1253401) (lf 1253401)) (node (lf 8120508441) (lf 1026922977675739194) (lf 8120508441) (lf 8120508441)) (node (lf 123710025195735) (lf 7969660049559096819724) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 103914654638221) (lf 8855401018067335692328) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289221) (lf 1144034160576233562) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563297027211302) (lf 7453205264187376533526) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 8412490000317058220056) (lf 13221568645) (lf 13221568645)) (node (lf 7046832169) (lf 9371981911925203976236) (lf 7046832169) (lf 7046832169)) (node (lf 6107586579) (lf 134700912672800) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 855775192826560548) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 9371972893730832941080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764505) (lf 7010438362724686807048) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244301) (lf 8781560010671462629438) (lf 3244301) (lf 3244301))) (node (node (lf 5972959257) (lf 8855211866882985787432) (lf 5972959257) (lf 5972959257)) (node (lf 12685058205) (lf 1008918474770874444) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 7453250294686092181516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277119)) (node (node (lf 1826971) (lf 8855473075661373751336) (lf 1826971) (lf 1826971)) (node (lf 14027382921) (lf 1144040757646000230) (lf 14027382921) (lf 14027382921)) (node (lf 62129454243881) (lf 7453367393773962166294) (lf 62129454243881) (lf 62129454243881)) (lf 3539321))) (node (node (node (lf 10268778629) (lf 9371756720948718764056) (lf 10268778629) (lf 10268778629)) (node (lf 12550774955) (lf 8264979113515059462196) (lf 12550774955) (lf 12550774955)) (node (lf 1531270608053633044) (lf 134701315325990) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1144050110474928310) (lf 111057654333476) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 86321931657349) (lf 7822194192156302082076) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 9371909859828724056118) (lf 4228309015) (lf 4228309015)) (node (lf 121510733439179) (lf 909801896485879816) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 999917871512141912) (lf 3211543) (lf 3211543))) (node (node (lf 972865490711134344) (lf 7527091329569755938856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 401441) (lf 8855446078252865290324) (lf 401441) (lf 401441)) (node (lf 9445746397716005126304) (lf 972854492306014220) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244363)) (node (node (lf 123156108116120) (lf 9371756731943835041836) (lf 123156108116120) (lf 123156108116120)) (node (lf 14698520779) (lf 1103503963624030216) (lf 14698520779) (lf 14698520779)) (node (lf 925797) (lf 7453232287984164061210) (lf 925797) (lf 925797)) (lf 92367030124555))) (node (node (node (lf 112711552835717) (lf 9371783742546483036184) (lf 112711552835717) (lf 112711552835717)) (node (lf 103365704237196) (lf 954862085102796852) (lf 103365704237196) (lf 103365704237196)) (node (lf 65426780905495) (lf 1103503967650562116) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563509310) (lf 7453277332776530870314) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 819740902141902876) (lf 1237015) (lf 1237015)) (node (lf 450613) (lf 8043699252721969889338) (lf 450613) (lf 450613)) (node (lf 14832804045) (lf 7969849198544423469064) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 1286173) (lf 7822338313941447966760) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7231979442191768993812) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 88253503491431971867082756) (lf 8265060173910305767468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 1103475377126588436) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 8781559990880253329434) (lf 62129856716849) (lf 62129856716849)) (lf 125352379449355))))) (node (node (node (node (node (lf 155653) (lf 6346382606463792283672) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989720716) (lf 134700107366420) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303419363505) (lf 972865486348124192) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112161730035853) (lf 7896161310237346398232) (lf 112161730035853) (lf 112161730035853)) (node (lf 3154468903) (lf 8486466143189543338036) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 134703462809670) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310257855) (lf 7969849217236121141290) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256777044238889312262) (lf 918820093944234012) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 450585) (lf 8486457139288823463994) (lf 450585) (lf 450585)) (node (lf 53332690034775) (lf 891787499989942280) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)) (node (node (lf 10477894764999764770828) (lf 918826691014000680) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543875) (lf 9371981935014948159574) (lf 15369543875) (lf 15369543875)) (node (lf 6778560549) (lf 7674755343157132083220) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 8412471985918548705304) (lf 1409359877) (lf 1409359877)) (node (lf 3288670247) (lf 8412724198492798189612) (lf 3288670247) (lf 3288670247)) (node (lf 12396716473473078771728) (lf 134700510019610) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 7969876233336327274528) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 8412697165899917639704) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 7453115184498247565320) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 7305793463174249873470) (lf 3293443) (lf 3293443))) (node (node (lf 2214797335) (lf 1080949680529866780) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371814563866) (lf 8412670172889455689804) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114603743) (lf 8191029985643268849676) (lf 17114603743) (lf 17114603743)) (lf 3375413)) (node (node (lf 8117288054694580748428) (lf 8855419032465845207080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 1035951067651424352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 909809593067274262) (lf 131407143297191) (lf 131407143297191)) (lf 3391859))) (node (node (node (lf 73735) (lf 6715425574329711493144) (lf 73735) (lf 73735)) (node (lf 11342758024) (lf 7822239241346715402292) (lf 11342758024) (lf 11342758024)) (node (lf 14698602707) (lf 134703462531108) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 972870983906312228) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801155093) (lf 6641584557038233780252) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 8412634131997808754742) (lf 3557187605) (lf 3557187605)) (node (lf 123709622493337) (lf 7231817306008113594376) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211535) (lf 972881980096708670) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 7527082322370501181480) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 1080976068808933452) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490649) (lf 7453340366678639755276) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 1318945) (lf 1144006672785539112) (lf 1318945) (lf 1318945)) (node (lf 14564335753) (lf 1103466580228128776) (lf 14564335753) (lf 14564335753)) (node (lf 66528037642281) (lf 7969903249436533407766) (lf 66528037642281) (lf 66528037642281)) (lf 3383707))) (node (node (node (lf 221195) (lf 8043600154838469885976) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 7822338320538517733428) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1103500667773452336) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105565) (lf 792724800862027814) (lf 2105565) (lf 2105565))) (node (node (lf 117110136316053) (lf 6715425576528734748700) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 1008906380142968886) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 7453232278088559411208) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395)) (node (node (lf 10404368996933625331722) (lf 8412535045109425029160) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5033746499) (lf 9371972926716181774420) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7969669061156398088212) (lf 6913024067) (lf 6913024067)) (lf 3244369)) (node (node (lf 6644080675) (lf 8264961094718503436332) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921869) (lf 1103469879031496716) (lf 44535388921869) (lf 44535388921869)) (node (lf 630829) (lf 792718203792261146) (lf 630829) (lf 630829)) (lf 98964099989515)))) (node (node (node (node (lf 286739) (lf 7526974227183351070744) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 8486457131592242069548) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449747535) (lf 1103489670912180246) (lf 7449747535) (lf 7449747535)) (node (lf 140753663541424) (lf 6494019613846566944800) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 647185) (lf 8486457120597125791768) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 8265123228703135580212) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 134703731245130) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 7453376411968333201450) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 118207768879251) (lf 954848890963263516) (lf 118207768879251) (lf 118207768879251)) (node (lf 434201) (lf 963872582892437562) (lf 434201) (lf 434201)) (node (lf 69825498701911) (lf 909801898499457032) (lf 69825498701911) (lf 69825498701911)) (lf 3211559)) (node (node (lf 1279039888305586188) (lf 8412670153098246389800) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14295867589) (lf 1008926171352268890) (lf 14295867589) (lf 14295867589)) (node (lf 16376438980) (lf 8781623037976501747732) (lf 16376438980) (lf 16376438980)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 6641602569237720039448) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 9371954890327439704108) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079633) (lf 1103486373048336416) (lf 16175079633) (lf 16175079633)) (node (lf 1859763) (lf 8191264183819008819232) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 8486511163792654336024) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1035926878395613236) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882073) (lf 5903624711100845686792) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 7453376422963449479230) (lf 3211529) (lf 3211529))) (node (node (lf 5972893719) (lf 6862963506918730334248) (lf 5972893719) (lf 5972893719)) (node (lf 855787295844221082) (lf 963882478497087564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587351) (lf 7674566187574735667212) (lf 17114587351) (lf 17114587351)) (lf 3424567)) (node (node (lf 8117414157133615890572) (lf 8486511172588747358248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503777987) (lf 1035953266674679908) (lf 15503777987) (lf 15503777987)) (node (lf 1108012517094375590) (lf 7674611229068567592982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3252619))) (node (node (node (lf 1122313) (lf 7896017195049270280216) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 8412535051706494795828) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 134705073340452) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 891817184522125348) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 8412471988117571960860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134153036538034) (lf 8265096208204882935862) (lf 134153036538034) (lf 134153036538034)) (node (lf 1794139) (lf 6272613635771236352008) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7969903275824812474438) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394325) (lf 8264952085320225423400) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732696719070832541742) (lf 8412679184486756958292) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123709890896033) (lf 7674728317161321299980) (lf 123709890896033) (lf 123709890896033)) (lf 3195205)) (node (node (lf 6509830173) (lf 7896017206044386557996) (lf 6509830173) (lf 6509830173)) (node (lf 118761216065672) (lf 1103475376321282056) (lf 118761216065672) (lf 118761216065672)) (node (lf 16040878251) (lf 972859989864153110) (lf 16040878251) (lf 16040878251)) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 8855256894083166552088) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 918833288083767348) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 1103492972131467326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 7453367402570055188518) (lf 1810621) (lf 1810621))) (node (node (lf 117110136283269) (lf 8264952078723155656732) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1026920778652483638) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 7231889363602151653384) (lf 15101305051) (lf 15101305051)) (lf 3293467)) (node (node (lf 102814874558611) (lf 9371765736944066543656) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8412697199984778100822) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 7453205263087864905748) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 15235080355) (lf 9371765739143089799212) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1103492968776024076) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 7453367395972985421850) (lf 16175194343) (lf 16175194343)) (lf 1035940071326973963)))) (node (node (node (node (lf 1335429) (lf 702645112806801432) (lf 1335429) (lf 1335429)) (node (lf 126455112851618) (lf 8043744281021662281772) (lf 126455112851618) (lf 126455112851618)) (node (lf 7449731143) (lf 134700241584150) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931))) (node (node (lf 9961593105863934033926) (lf 8043744270026546003992) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7583703085) (lf 981883682867068980) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 1103512764549021776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952545) (lf 909820590197129258) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782145171) (lf 8412724189696705167388) (lf 118209782145171) (lf 118209782145171)) (node (lf 335897) (lf 1008908579166224442) (lf 335897) (lf 335897)) (node (lf 12913153249393756520526) (lf 972852293282758664) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3326247)) (node (node (lf 121506572230805) (lf 8265105207707556298792) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 9371972930014716657754) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 7969687076654419230742) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 9371972904725949218860) (lf 7046766629) (lf 7046766629)) (node (lf 6107603027) (lf 1103496268653133856) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 8191327234213792120864) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 8486529178191163850776) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 7527109351664846848054) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 5903633718300100444168) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7969903271426765963326) (lf 3326217) (lf 3326217))) (node (node (lf 5972893717) (lf 8043555127638289121320) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 9371927886321861476428) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 76972793561100) (lf 53332690018337) (lf 53332690018337)) (lf 3506491)) (node (node (lf 1826977) (lf 8855464068462118993960) (lf 1826977) (lf 1826977)) (node (lf 14564253893) (lf 1144039658134372452) (lf 14564253893) (lf 14564253893)) (node (lf 66527500755045) (lf 7969849206241004863510) (lf 66527500755045) (lf 66527500755045)) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 8486313005409049673752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994520702000933650442) (lf 9371765743541136310324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933972254741) (lf 1103490771497566246) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 104460584468516) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 6641602571436743295004) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 7969714090555602108424) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293461) (lf 972888577166475338) (lf 3293461) (lf 3293461))) (node (node (lf 7969714099905612644488) (lf 810740299956912168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139650796044470) (lf 981901275053113428) (lf 139650796044470) (lf 139650796044470)) (node (lf 9445746397716005191888) (lf 909804097522712588) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260743)) (node (node (lf 15100813469) (lf 8486313016404165951532) (lf 15100813469) (lf 15100813469)) (node (lf 12175202411205714526218) (lf 1103490769484300296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761194) (lf 7674566195271317061658) (lf 15973761194) (lf 15973761194)) (lf 1035913683047514123))) (node (node (node (lf 81000834017453136398098442) (lf 7822257240352062128152) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103365905588394) (lf 8412670159695316156468) (lf 103365905588394) (lf 103365905588394)) (node (lf 52232775720983) (lf 1103490773510832196) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 8191264187117543702566) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230218758660702340) (lf 810733702887145500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 9371981917422762115126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 7969786148149640167432) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 14698373275) (lf 8486340035802906968104) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1008923972329013334) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7453250299084138692628) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 29140078370853) (lf 9371783753541599313964) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 1103469879568367636) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084813030) (lf 7969903251635556663322) (lf 139654084813030) (lf 139654084813030)) (lf 1035951066443415563)))) (node (node (node (node (lf 1597603) (lf 6715371531134182948888) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 963864886311043116) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 1103489671180615706) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 8191210140623480274976) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 8855401009271242670104) (lf 2214731785) (lf 2214731785)) (node (lf 11879678120) (lf 8855446060660679245876) (lf 11879678120) (lf 11879678120)) (node (lf 9076798002144061472918) (lf 134706147213416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 7969849220534656024624) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 8855464061865049227292) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 5682272791614206427148) (lf 140202833862875) (lf 140202833862875)) (lf 3260715)) (node (node (lf 121506840682637) (lf 963862687287787560) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 8486529217773582450784) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7674566193072293806102) (lf 131407143526599) (lf 131407143526599)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 8486276976612030644248) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 1080958476622889004) (lf 7046766601) (lf 7046766601)) (node (lf 14430150867) (lf 134701314785316) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 909818389160312868) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1035911485232824344) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 7231799291609604079624) (lf 15101272279) (lf 15101272279)) (node (lf 3260685) (lf 7969930293024530235454) (lf 3260685) (lf 3260685))) (node (node (lf 5972893705) (lf 774711502937882664) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 8855464088253328293964) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315872) (lf 7969759128750899150860) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309887)) (node (node (lf 1564823) (lf 1035920281325846568) (lf 1564823) (lf 1564823)) (node (lf 14564253833) (lf 1144046255204139120) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 7674728322658879438870) (lf 66527500754985) (lf 66527500754985)) (lf 3187075))) (node (node (node (lf 11342520453) (lf 6863008534118911098904) (lf 11342520453) (lf 11342520453)) (node (lf 12550758563) (lf 8412553066105004310580) (lf 12550758563) (lf 12550758563)) (node (lf 1531272257522401300) (lf 1103512761730449446) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147497) (lf 999913472794427428) (lf 8121147497) (lf 8121147497))) (node (node (lf 99516339658901) (lf 8412490002516081475612) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 8412697182392592056374) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066955) (lf 936823494652755976) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 972865490711117960) (lf 7822239234749645635624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 175926021586976) (lf 1008922872817385556) (lf 175926021586976) (lf 175926021586976)) (node (lf 9445746397715736690848) (lf 8781623033578455236620) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342667)) (node (node (lf 1335331) (lf 6863008545114027376684) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 134699302060040) (lf 14698504387) (lf 14698504387)) (node (lf 925773) (lf 7453250302382673575962) (lf 925773) (lf 925773)) (lf 1035922479140667403))) (node (node (node (lf 112711552966797) (lf 8265060162915189489688) (lf 112711552966797) (lf 112711552966797)) (node (lf 103365905588364) (lf 9371900851529957670964) (lf 103365905588364) (lf 103365905588364)) (node (lf 103367511432038939215151174) (lf 134703328591940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884026638398) (lf 7674638261661448142890) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447000599) (lf 9371765730346996776988) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421737) (lf 8412634134196832010298) (lf 3691421737) (lf 3691421737)) (node (lf 14832803997) (lf 8191210127429340741640) (lf 14832803997) (lf 14832803997)) (lf 3178785)) (node (node (lf 18143888236565) (lf 7896125290236420390952) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1026938370838528086) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 7453340371076686266388) (lf 57731139264581) (lf 57731139264581)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 8412634126500250615852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 990906280989769924) (lf 1103486372243030036) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584161873) (lf 8191327230915257237530) (lf 7584161873) (lf 7584161873)) (lf 1080990361923141643))))) (node (node (node (node (node (lf 286725) (lf 6641530511643681980440) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 7896161321232462676012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 1103469879702585366) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 999887084515000352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828892453707908) (lf 8043735262827291246616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 8855401024664405458996) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 1103512763877933126) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153061708850118878) (lf 855777394668585002) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10256777044238822162438) (lf 8043735265026314502172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991287) (lf 954865383637680186) (lf 991287) (lf 991287)) (node (lf 53332690034767) (lf 8781541966586139164680) (lf 53332690034767) (lf 53332690034767)) (lf 3227941)) (node (node (lf 1279039888305635348) (lf 9371864816135868874792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 1080981566367072342) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 7969903248337021779988) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 8486258962213521129496) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 8486511174787770613804) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206733) (lf 134700912115744) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 7453376406470775062560) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 981868289704280088) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1026919679140855860) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 7674476113383164837896) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 7453367415764194721854) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 1144000075715772444) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414162721943142426) (lf 954875279242330188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612375) (lf 7453178237092054122508) (lf 140202699612375) (lf 140202699612375)) (lf 3391797)) (node (node (lf 8117414157133615939732) (lf 981877085797302312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1080987063925211232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846534) (lf 936831191234150422) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424627))) (node (node (node (lf 188423) (lf 6862999526919656341528) (lf 188423) (lf 188423)) (node (lf 96768366002312) (lf 7896026217641687826484) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430134467) (lf 134703730999332) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 93465468026916) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 6715371533333206204444) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 8855355989767643299894) (lf 3557072917) (lf 3557072917)) (node (lf 14564368537) (lf 7453178234893030866952) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 1071961172301643838) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394327) (lf 7822230227550390878248) (lf 119307817394327) (lf 119307817394327)) (node (lf 8523341879) (lf 9372026965513663807564) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 7969849200743446724620) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 2214830105) (lf 6715425585324827770924) (lf 2214830105) (lf 2214830105)) (node (lf 118761216065732) (lf 1103469878763061256) (lf 118761216065732) (lf 118761216065732)) (node (lf 13282196226605860044900) (lf 8191264178321450680342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408255))) (node (node (node (lf 352267) (lf 8264961083723387158552) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 1103503966308384816) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105533) (lf 7231979452087373643814) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626117) (lf 6862999529118679597084) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 7969741112153366380552) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 10404369013426366930954) (lf 8486322021404397453352) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13356277955) (lf 1035944470581657684) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 7453178241490100633620) (lf 6913024035) (lf 6913024035)) (lf 3342673)) (node (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 5167996997) (lf 134699569938444) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999)) (lf 1035927976698888203)))) (node (node (node (node (lf 548899) (lf 8264843990133075312664) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 8855392013067104190508) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214727) (lf 1103492969447112726) (lf 5302214727) (lf 5302214727)) (node (lf 132507124760752) (lf 7453250305681208459296) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 647179) (lf 8855392002071987912728) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 8412697181293080428596) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068487) (lf 1103500669920936016) (lf 135804653068487) (lf 135804653068487)) (node (lf 1148553160883421374) (lf 7674755355251759988778) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12282175639) (lf 8412679153700431380508) (lf 12282175639) (lf 12282175639)) (node (lf 991285) (lf 8412697184591615311930) (lf 991285) (lf 991285)) (node (lf 52232909938767) (lf 7969930263337716285448) (lf 52232909938767) (lf 52232909938767)) (lf 3227943)) (node (node (lf 88521223397517) (lf 8486457129393218813992) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609413) (lf 8486529214475047567450) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 5903651740395191353366) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 6862963498122637312024) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 8486529189186280128556) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430988) (lf 1103489671583268896) (lf 131956429430988) (lf 131956429430988)) (node (lf 1728691) (lf 909815092638990368) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 8855446045267516456984) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 9371981916323250487348) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 7010429355525432049672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 7969885257028256448574) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 7527046293573482151976) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844155546) (lf 9371909871923351961676) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1144037465621479638) (lf 7969714092754625363980) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3359035)) (node (node (lf 1319067) (lf 8855446054063609479208) (lf 1319067) (lf 1319067)) (node (lf 15503909063) (lf 9371981942711529554020) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720617126) (lf 7453277321781414592534) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 8043591147639215128600) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 8486322028001467220020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043744303020015894674) (lf 16442523684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783975) (lf 909831583300042788) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657363) (lf 8486258964412544385052) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 8412670160794827784246) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232909840411) (lf 7010483398720960593928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 972886378143219782) (lf 3195157) (lf 3195157))) (node (node (lf 119307280490633) (lf 8412526037910170271784) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325111) (lf 8855401042256591503444) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441489) (lf 7969876222341210996748) (lf 141302345441489) (lf 141302345441489)) (lf 3227973)) (node (node (lf 6509830169) (lf 8043591158634331406380) (lf 6509830169) (lf 6509830169)) (node (lf 118761216049288) (lf 1103478674856214536) (lf 118761216049288) (lf 118761216049288)) (node (lf 16040681643) (lf 8781623039076013375510) (lf 16040681643) (lf 16040681643)) (lf 1035911484024225799))) (node (node (node (lf 80999653353768227677749252) (lf 819738703118647320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 1103496270666399806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864720572) (lf 7453376409769309945894) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6641530511650192507012) (lf 8412526031313100505116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 9371972910223507357750) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853205) (lf 7453250292487068925960) (lf 14832853205) (lf 14832853205)) (lf 3326235)) (node (node (lf 120407060603027) (lf 8043618178033072422952) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 981902374564741206) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 909808493555646484) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 12013887651) (lf 8412553061706957799468) (lf 12013887651) (lf 12013887651)) (node (lf 5436448781) (lf 1103500665357533196) (lf 5436448781) (lf 5436448781)) (node (lf 17114734831) (lf 7969876230037792391194) (lf 17114734831) (lf 17114734831)) (lf 1035944469373550603)))) (node (node (node (node (lf 1597573) (lf 9371648634557661675544) (lf 1597573) (lf 1597573)) (node (lf 126456052383911) (lf 8412679162496524402732) (lf 126456052383911) (lf 126456052383911)) (node (lf 7449862223) (lf 1103469879971020826) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 8265105198911463276568) (lf 1140957193) (lf 1140957193)) (node (lf 7583703081) (lf 9371927873127721943092) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 1103503968992739416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304291786976) (lf 8781559999676346351658) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14429905047) (lf 1008892086491807772) (lf 14429905047) (lf 14429905047)) (node (lf 991273) (lf 8486529196882861523002) (lf 991273) (lf 991273)) (node (lf 12913288357932669026390) (lf 1071931485487693832) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3162411)) (node (node (lf 88521223348365) (lf 8412679160297501147176) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 1035947769116541018) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 7010483406417541988374) (lf 61029808136231) (lf 61029808136231)) (lf 3424615))) (node (node (node (lf 9463472261) (lf 8043555118842196099096) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 8855473077860397006892) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107619411) (lf 1103500666699710496) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 972865487422292000) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 8855464059666025971736) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7822257256844736544822) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 675614713312362504) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 8191264200311683235902) (lf 3178765) (lf 3178765))) (node (node (lf 2214797321) (lf 8264916056523206393896) (lf 2214797321) (lf 2214797321)) (node (lf 12685107357) (lf 8412724216084984234060) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 7453232280287582666764) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 1269911) (lf 1026913082071089192) (lf 1269911) (lf 1269911)) (node (lf 13356277897) (lf 1080990362460094566) (lf 13356277897) (lf 13356277897)) (node (lf 57731273498665) (lf 8191210135125922136086) (lf 57731273498665) (lf 57731273498665)) (lf 3473785))) (node (node (node (lf 9740061028098481635332) (lf 8855247886883911794712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102815948431523) (lf 7822257255745224917044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 1103492970520854566) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781943) (lf 936859778536783908) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 6715389547731715719196) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405335) (lf 8486466144289054965814) (lf 3691405335) (lf 3691405335)) (node (lf 1558295504352788506) (lf 720650714149552136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326229) (lf 8781623067663315697738) (lf 3326229) (lf 3326229))) (node (node (lf 972865490711134356) (lf 9371756729744811786280) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516145) (lf 8412724220483030745172) (lf 516145) (lf 516145)) (node (lf 8302034753247350751392) (lf 7969930265536739541004) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293511)) (node (node (lf 15100813465) (lf 8855247897879028072492) (lf 15100813465) (lf 15100813465)) (node (lf 120410282221763) (lf 1103496267042521096) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 7969714100451206758426) (lf 15973564586) (lf 15973564586)) (lf 819747494782369803))) (node (node (node (lf 95118293049477) (lf 8412553050711841521688) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470540) (lf 8486457135990288580660) (lf 96768634470540) (lf 96768634470540)) (node (lf 48934106488855) (lf 1103496271069052996) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640414) (lf 909818391173873702) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230220957683957892) (lf 6863008536317934354460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 1080963974181027894) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 792708308187611144) (lf 15101305037) (lf 15101305037)) (lf 3473693)) (node (node (lf 120409073868947) (lf 8855274917277769089064) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 9371954913417183887446) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 7969759133148945661972) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 55528357437477) (lf 7822338316140471222316) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 134700106809364) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 8191264180520473935898) (lf 1974385) (lf 1974385)) (lf 1035953265466703883)))) (node (node (node (node (lf 106663500726404) (lf 7527028270378879615000) (lf 106663500726404) (lf 106663500726404)) (node (lf 2751782949) (lf 8412697176895033917484) (lf 2751782949) (lf 2751782949)) (node (lf 12396716473473078771788) (lf 1103492969715548186) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007267) (lf 855771897110446112) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 963853891194765336) (lf 3288473609) (lf 3288473609)) (node (lf 16107577516) (lf 1008905280631341108) (lf 16107577516) (lf 16107577516)) (node (lf 9076798001593970114710) (lf 5534653800828964536328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 8191264192615101841456) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 1026906485001322524) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 9371981919621785370682) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 7010438364923710062604) (lf 15101321435) (lf 15101321435)) (lf 3309867)) (node (node (lf 103914386137229) (lf 9371909852132142661672) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 8855464099248444571744) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7969714098252183502870) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 8855211858086892765208) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 1144008871808794668) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698586323) (lf 134701583253540) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 972868784883023908) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 1080947481506611224) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 7453160220494521352200) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293453) (lf 8191291221909447508030) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 9371720700947792756776) (lf 88520954929301) (lf 88520954929301)) (node (lf 851282596235411612) (lf 1026932873280389196) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1585320401457250336) (lf 765688909446594572) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3350935)) (node (node (lf 1826967) (lf 9371981909726180720680) (lf 1826967) (lf 1826967)) (node (lf 14564335813) (lf 1103458883646619656) (lf 14564335813) (lf 14564335813)) (node (lf 66528037642341) (lf 8191237156723686408214) (lf 66528037642341) (lf 66528037642341)) (lf 3219847))) (node (node (node (lf 11342651529) (lf 7527091320773662916632) (lf 11342651529) (lf 11342651529)) (node (lf 102266125508770) (lf 8486340042399976734772) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530389) (lf 1103492970789290026) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121032793) (lf 7453250308979743342630) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108525703317) (lf 8486276978811053899804) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 8855419040162426601526) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 972852292208590856) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 1269787) (lf 7896026211044618059816) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8486529211176512684116) (lf 1597507) (lf 1597507)) (node (lf 9445746396616225063072) (lf 5903633724897170210836) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457357)) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 1103512759717183496) (lf 119860459299010) (lf 119860459299010)) (node (lf 925741) (lf 7969759136447480545306) (lf 925741) (lf 925741)) (lf 819754091852234759))) (node (node (node (lf 94568470126724) (lf 8412634115505134338072) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719403) (lf 8043744285419708792884) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1103512763743715396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358887615) (lf 7969786166841337839658) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256632912558071889926) (lf 7822257242551085383708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3691421721) (lf 8855355991966666555450) (lf 3691421721) (lf 3691421721)) (node (lf 14832738461) (lf 855758702970912776) (lf 14832738461) (lf 14832738461)) (lf 3211553)) (node (node (lf 18143888236557) (lf 8412634124301227360296) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940561512599404548) (lf 9371972927815693402198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806341) (lf 7969849205141493235732) (lf 6778806341) (lf 6778806341)) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 8486421102795223040044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936861435992506508) (lf 1103492969312894996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161841) (lf 8781623041275036631066) (lf 7584161841) (lf 7584161841)) (lf 126451891093515))))))
set_option maxRecDepth 524288 in
private def p29409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa74dc03700c11b761998f1e8b1718cc2c542d18c6e0b42235c63508d51636319858c88e318d4238446d8c6a11b2234c63508d111be31a846e859f18dc16742d38c6e0b4a166c63705990a0631b8efa834b0a040d281b10dba3a6a74fc4131d660eec756473d80ca02ac0be81628e7315dc00f471f8d2e19ba38cc0451eb21c6a0d2c28103623f6a0d1c1a50cda068a387c40b08263f72376c33904e91bae05380af0dbe1b9e373817f02fa3462373cd2b030235b236fc067063e1bac0b1434d80ce1c0c37f879d0f7e1c743738fb285030d347348e9b1bce3a0c6d982810dbb0d6c70b428183ce02b4032828100921b746a28265049e1c6c3d6870f05ba1cf236ec1e70502012416e82251e8a1c443ce870f0dbe1eb407f871b0242093c6be82611ec90d361ab8de11cc239ec6d78065063e02b4024828b03ce0b7c12a872f0e361c6438f87ad0f7e1e1436e87390dda1cec083834d02c6071c2888e13036a3a7a7eece8d07763a3a7cac4131ce20eec7374f8b9eca359a39ec2251e891cee02482df1f291cbe0328f8a8a27019c12a81e11c79143e287872f020e144c370873d0699143e288850f0e760d327c5c1690dd71bac12a468d8bde1a4434646eb9f161baa39ec7850e793d5616e8f549fb70d5c1ac8e129fb30b6416d8da8942b143450a475d8e7e1d727e0c0391f813e1e21483fc8dcb1ef4372471380223e1c3894fd78152047407f4fd580360e824e7c9cf061e288a7e9c0471f293f460d882f29f9f00741d04fcd821602ea7e5c11109352b7e1d7849a8d431a8412a46c995be0c1c5cc40958d9202527d0c0491f413f26264855e8d4f1a9c0394fc7876e0ff27e2c3c307f93f0e216855e9f83050403046d38f3a1b4a7dfc42d0c253ef64968345127d3eee3a886aa9f7313242aa4fb7850a3d127dac03f01013ece12a800d02c53ec601180729ee31abc38d4761880e01147b846c3812a1b0c3de876108453ebe01f807e9f5b011409181009f571b0c04a4059808a01627a4cf4904091cee39d80948f4b1f043d2861a92b30d144ac4fa9808a0884013805080a701140294fa784360a727d2c0450052014a7b7c53708493d560228f6f0f0a1c4c101800d000e3d527b7c0450d661b847b7473b8d921e7439d4fa384c20a727d0c0ad00ce0c7c16f81631f2a3e7e7b586e89f3b1e1438f4f9b837a0bc23a7c7ad0e9d1d6639f87588d4f1a9c04a46c58d8a025237ec31f012a1bf40b146cf804a011404e817d00a61b3c0654f99808a025c03780531f2f1abc35d4f95815a03fa7c9c4370a0a134a7c8c50517453e3e3e387318f821cc27c6cf6b0e013e2e3ce871c9f131d9c39f86c08d7f1c7c3c286be9f0f1e1435246a98d521dba7c2c7c70ef71f043bd4f839ed61c6a3d9c7b50f651b2e36580949f031ddc3c887ca8ed71f043b54f7f85520c8a7bec6450a1a19ea7bdc2ab06960c8a3e1c7c50f863cba367c6cf0f7e1ab27bcc14500c13dde511851114391a8604a86a10e311c5e3de87169ed31eb438746af8f5a1aba397c047012a3da408347238f8a1cba14cc7190e460a6235cc7bf0d711c8639082989ee7019c02481e71ee6093c386870b8f7e1c6235bc0491ee51a9e36187bd0d6d1a6e01b807e80131c2c389869b0d4e1aac3ab80088d8f1b1c04a4009801201527bac7130f0a1d5a7b9c1e704093dc61b283a69ec7011c011809702523d8a7b3c0ad1ecd3dbe028800501fd1c8e3df87229edb00e40304f679ece02527b5c7ad0db93da636e87ad0d8d3d9e3648efd01fd002600483a69ecb065c7a046d98f7a1b6234fc0470d3d3d8e0288f43812a3d0c3554f618f3a1baa7afc2d506a93d467a8870a9ebb1ef43854f5b8f7e1b9a3a8c7bd0ea11bf637386a18f7e1b1234fc0ad012a1b0c36286c70d361a7c35086fd0dce1b740e881650a0a04027acc6a10d5e01627abc6df0f3a1c427aac0ff00a23d4e36c8f518f7a1aaa7a7c7bf0d9d3d36163803103f53d2e35387129e931c4c04a86a70d953d1e18c893c9e8b079c1014721812a1c847a1c7bd0d853d0601e807e9e7f18ec33c8ee79dce198279ec6910be21a2279dc635071a13ec2344f3983d607b431846a98d521ee279bc1c90a793cd6191861909a53cce08982f49e6305840c34f2f8c7619ea393c7c10e4d3cb619d80dd1e5718dc15882ce9e530c3c4e94f278a7a10cc3c68f258eda1162791c6470cf53c8631a843d097613f406f846a9e3f18d415980e5059d3c7621a84588f4f1e9c30d4f1b8dea1db63da876c8ef31de43e286f09e331dfc3c887349e2f1da478ac7c50ef13c4e3bc87c50f5d3c462698f0f8c361df43da87a69e1b11f4785c7690ee71f143b947298f6a1ca207ec64d095603f423f4f0989e20f6c1fe4f078cc23c1629d8f038f661ed43c645898c661622780c36f07bd3bfe19a83308eab1d5477ec79d0dbd3bee19982b305993be605a844e9def189431584988f07142429f454d8f7a1e0a24ec4f70809125e24e8627092d151e2a9854d0cdd150e2a385430cdd3bd631b858c9de70ecc24b4ef189fe0cf43374eef89fe19ba776c1e904bd1e563e087949dd713dc3374ee98c5e189c10782f49dcf1ebc772c7c50f852dce7728b5b094a2dca772c4a9095e2d3a771c4410886007a770c2ab06860c8276fc1e904313b76282843709a125a6183831712d1) (ReplayFast.packedGroup 6 0x1c6c3578056849b06cc7344001800238f411a8e768003397c19780011c1634dc04c8ddb02fe38f40f0802d04ce39dc03786bb0d7a1c1c38181fd03a2160c73683c307823dba000c1a51bb6397c1978e0b06b239a462b8037000238f40f0824d011602340518e71038239d428a86d50282053c7fb8da91ce602b423a81010db61c2c12782610d360a7c0cf87c58c1219ba36ace3d03c200dc6ed8d73015600c416390071e3e1b541308709010607fc1fc8e131cd914560bd817d0d3635cc1308141029e36a428a8e72849b38f43e2900b201a07840558031058e401c36686d50dca1c2439e824d03f5402e3e2900b201b35cc0a0814f1b5239cc0568f8d1b5d402e01882691e3d3dbe73885391ce51f160bd817d0d3635cc1308e3d0282053c0f08da91ce602b43e280931b5e145605684750a6a040436d86e30e161cfc12981610a291f16127871b1ed6040423a8dae800300dc72f8e3d1cee000404580a31ce20f0473680350b06024436bc261010610a414f409183c2093c3e281fc800338f472f83591cd23dbc0f08e770dae35cc0328c57000202441448e791ee605ec0e081bd1cea36a40568f8d1ce60f141de83c31ce239bc7368537006a0d840e887030d453dce01b8e9b0d360204139829b1ea213ec337867f0f9d3d4607880f901660b323e7c5f50ae21762000ce3d1cbe0d647348f6f1d3639dc03280010d3605ec3e781bd1b511f4e25c843d1e751f3e032869f1b5d00060f082610536093c38d870b0e0e1b1400087d303fa16cc2ec85710f9d1b5e01b80ab02fa00c416390070daa1b5c384876703f607fc1308583010639b41f083c3078239cc73880a30a721082765c36107490cbe0d9832e805700ac8054e138b0639da197ce5f1bb639a41978d371c7a378618f828700ca0784016826704aa1c6c385870703fa39dc2c18e6d076e0f047378e710096026c20486c4865f376c7348e5f065e052c6b98de11c790cbe72f8ddb1cd20c7c0d28e3d1bc235cc7b2827303620cbc1778fd910b937860f08287015600c436f8f731e3d36be0e08e74834b06947658daf1bc11ea620987a89b5f36bc09281b31c253a8635580589cf73d7435b4e619ea2015a6f0cecb1cc23a847658e7b034a39846f08fab1b5f06f46d746ff8d721bfa750c22b1d41402e1338f1ea013060435f500780620b1c0654f49837a36aa104c3c1077608247444ecb9d963d241ad8e0ea00b15ac2ec4f75886a3dd2801c1b11b213b2e1ad8ecb034a40060d98dd28f7b1c6c16e87bc9fff3dac7fec2dd1fa51afe13386be9feb3fd40654ffb85520c827fcc53903a13fde0d083fb01011b4e1b086d29f1b14d423a81d11f1a04027fac6d90d993fce2ca87989eeb1cdc30d4ecd82763b32765c35b1ee9049e20584131b863b2c09383bd1da13f761f084229f3f142c28381011f3e0592369c6d30d453dd67ba82251fb93fb61b383b09fbb3fb40d28f491fba3f860948fe09fe30bec0654fed9fba3dd413f81a51e92334c7f6808d014a38a41e083bb1c4238bc7138fef86c216543d686b69fdb3fb41e28e2b025a3f827f6c27f1c523f847f4c04900ce0b740968efb1c563d2c1de86cb0812389a7e2c4ff1ada04d47e28e2a9dab1ef438d4ecd9daa16547664f9583ce01240338fe91b0602ac09081351b923e546e28033077a37042ca83610e261ada6c1c04900ce358c16e812d1df6361c7a583bd0d9610246c14feb8b2a10243d44fe99b0a04846e14fe79f56370a7f2c6510d0d3f8e7d58d209f6706cc7d94fe1837a366a7efc33106a93f767ba81a51e923eca7edc38f0b113ede2148612853309fc14c824e9f6706f47d8cd9b1f570b747cccefb1eae3f4a7cacdc5078636ea7b8c1e1004e093c7b880509eeb3d247ba46bf805a078403786bf049d3dd61ad8e0a9ee709840bd869a9edf070473a840b1f293db60d88da89ec70db41b586309eb301447a98fd29e9306cc0d24f4580623c7e0f082c7049e07ec3e2c7070e351f060a58f6c8f7f060417b47bd9ed23bea3dac1231fa50bde05586de85df0bbc31482f684133a341b0859504121eb67ba83a68f571abc02a46a780c61a9a3d4c0491e91002602580088f4f018c7b146df850e1b7a3d0c40b1edd1b3e05586ce8f3f018c7cc479d80c63ec23ccc2851ee50156022805480a301140284057808a015a0b1c06502c5080e024820280e7018c039425380ce094a127c067049d0596032816482d301940b443a780960e9a037c06300dd0f5603483d4874b012c1d243a980960ea20b3c06502cd081e0248206840b0124102420980920822083c047020d040602381008207011c0814105808e04121e9c06907a501c6031807080eb018c03a425580ce0952128c06704a11e5e3da87a68f231ed43cb47758f6a1dd2396c7b50e591bce3e086f28e0f1eb438346d18f5a1b423a4c7bd1f551a663de86988e8f1d243a347378e921cda395c7490e551bee3a486fa8f1f1e443c7477f8f221dfa3bbc7910eed1dbe3c8876e8df31e4437c47878f421e623afc7a10ebd1a963e286a48e7f1cfc3c347678e7e1d9a3c2c7850f3d1e6e3c2879a8e131e1438447038f3a1c0a34ec7bf0d391d363df874c8e0b1efc382461b8f56186a3d1c7a90c351a963d1861a80231a9400846a38d46004234ec69d00211a6634c80109df701247db40ff808e)) (q (ReplayFast.packedGroup 6 0x1240b3871904aa0c7c6a2802300a21aac35686b11eba1d2435c87030d6e06c470b817f00e207441f0853108363acc21786071f45059e0d28001012a142c1428d8918da059c0d88e171ebe35f401e807f0342067c02c86ab1eba1adc7b88fa39d76164c75c4f71853e3d86302866e9ebf02ac012817d00a21aac3568f5d1e9e3fc477d4d89850a079c18f871904a9142e14281e70a1636cc18f82550e361abc7d48da48a170a147aa416784c23dc47274095800206940b38095198e142c3dec1bd1b21142e38a828500ce01243de81b31ba60b7477d87111e963bf438186cb020a074428581c11bed1ef60bd87bd1a4e0b746c48dd88f7b0a140f3869b04c21ef41274095812a34366868e79837a32fa686cfab0a3308ac6864095812a06f40d982851cf21afc75b85eb04360a140f385191ff93ade7d58da49cf305fc6cd87851f5539667fe8d62812b06cc0de80949aab17bc2eb46c79f46093a04ac0951fc61a7e1158d54812b025436385eb0f0a0a1403381c11cb21a7c0568f9f03a23ffc3804e59843e39623c2c21f1c011b1e14281e704a60984127871b1ed63ff42f5c21f1b49025614281e700ce012475b8fab1b3607046e38e790d8e1b2c04a8f691f3a1e143818efb04aa093c0e882d5063a098429b8355053e3f9c33885f70c0e17ac6e54e79838239e275bc28503ce019c024825304c20704127870b0d8a3eac73ccdc70826102c6e083bb1fcd146636d829d0e16098412741678002059c6f38519198d362614281e704ce093c38d8f691df6088c6fc45198a3207d61ac8dd281970a140f380491fae00c405486db0dc23d3c3858f4b0196093c0fa8efa8a330a1428c817b0e3a349c35f8dd88e3b400c16c81970e3a359a28cc28503ce1bac6938dd904ce146238ec0a901fe1b847a58efb0e2b08ac6fc46eb850a079c34d8dd904c2146610f824f05b23b520b3c00102ce146436882850d7e393c14286bf06b23802368c06b050a079c0bd817f0dce334c70b8039063e095438d8f6b0e0e1cec6cd86eb02823f04077821b1c020b0c016826703f514662a68519050a1afc727828503ce0c7c3df86c39f4209541a6c71b1ed20d322a6c28503ce06042a685138a2635f43e0821b1f563d7a289c28503ce0c7c12a871b1ed63da439d834d8362358c3e0821b04d73f6477d416780020a140f38067009209ac28986c319f2334c18f8fa1069a095465f81d10e3a1c2c7b086c502ce141c0df8d0a8d871b0c6a283591a551b0e000828503ce069401b8d891c2e39e43618fc104363ae4368824f04c21a6c04181a11f4e1c543b3829f037e17dc2148eb70f423aca7d3ceb9050a1adc2ca8ead07763f1a368c28500ce012438d870b1ed21b1435b85951d5a06fc1dd8eb708163aca361cd891cf20a140f38067009235f405586c31d761b441278261053e181c7278eb3200e1b343a4840b1f4d1b46368871a8d8736246be80ab1cf200dc14281e700ce01247d6824f04c2020c1f08e7b0d860a8a73dc285043639ea7d6c70b0d8a105c7d3c1bf1d6d39e66c48e791b651b0e2fb84291d6610343614d89850a079c18f86df1f420954055871b1ed23a7c6c48f6f86b235b274fc3591b35144e13580010a26146667c8fa10a31144e13580010a2635147d085148a2709ac000828503ce069401b8513032e1af46be8daf0e36093c1308e9f1ebf06c46d94e9f9f4e3eaa73dce4f1d72401c2c98e7b0d9939e67d58e7584563ae26d7c0ab0da31b448038e4e8d7b0a140f3831f0dbe3e8412a80ab0e36358c7b48daf1ef109ae0d280010d7a09ac709ccf906b2334a135c28503ce09ac6a286e7063e095438d8f6b1ed21cec6908d899b5e3f02135c17b050a079c03380490d360984127871b0e163dac362826b051206fc75b840b1d3d09ae0f3828502f61a6c130824f0e363da47b58037010209ac3da842905411ed60f38285049e1c6c7b48dae84d71cec3da81bf1b5e09ac7e0840b1b1205f47164daf84361b523dacda51b92088c36ac2d91df51af60bd8001050a079c289854d99f20c7c12a871b1ed61cec28cc1b1197d144e000828503ce144c6a2831f04aa1c6c7b5873b0a2b06c46904513850a079c34d8261049e1c6c7b58f6903620a2439d8fd91b4a087c77d42899ffa36ca135ceb31c521cec0be8dc31f823612129c17b0d3601fc669803d02fa32c2128c037084e0202000ce5f0002094c69b82511bb6339414480970046144c35686b904d601ba289c09707f7008c029428982fe06cc7054251800233941298d37012e008c72f8ddb1cd2094414486ab00a509466ed8e5f000233941298d37012e008c0d2805302fe382c734831f050e025c02280650d561c5c3a4825104c20a7c2898e710c0e39e420b83fa8a27102c1fdc1b51ce9094e0008ce504a608cc71e4253834a00046728ddb1cbe144c705809d04a60fec7348515004e38f228ac09d00a21aac35886d90dca1c0c0e881bd1b5202b47d681650a0a36ba1fdc2890d56014400280070dbd0a2618f82870dca1c5c28a800d04a9094e04e817b02fa35cc71e803d03c2009c03f808100a2098413986ab1ee21b6438b854d01260a1c14482531cd239e418e8161038206f473a8da90f6a3d7c62b86710cfe1464337853707f639c228ac31f02c5144e0008e5f1bb609346728e3d004e0a1c18f8513065f) (ReplayFast.packedGroup 6 0xd647418e950516082416e8f4883eb000404a828b036602546ee8071011600040fa82d9836236aa0face8305be1cec3708f4b0406077c72140cb81023d441c684fb03b619bc2a983fc812b01c4045800103ce025404e80970196374c693822903ea359c7b28261049e1c6c0d981b11ed209ac6f341f5845206cc6f3802505b2398477d40cb80e2025404b809d011600040658d2b03ea06cc6a242898d56015a0fac2290a15032e0388095013a00041148fb3019601c404a809d0002079c04581f50f7a385a0fac1e71eca0984127871b1ed63da477d81b11fb20a22065c071012a00040658229013a3eca065c071012a027400081e70116032c70b8d6d063e009412a871b0d5e3804110805681970254000822900e2025404580010362032a0b3c1e70f7a35f2065c0cb004a059c7d58db282cf079c18f832f04a9032e6be831d1ac502560388001034a025466381671bce032c69380992001032e0b38de7183e00dc6ec80cb033e087c0d98dd3014637cc7fb866f0c120a7c1308df90f32163c2c985131bf5032e0b38de7036617ac6e981671bce37646b3803101163c7c130869b02f606f46c882dd0195072e2c1809082cf072c0b38d270132374c3e08dd904ce1ed20e5c08b1ace059c6938715005637620b3c1f50e3a1baa04ac071000206940b380950a9a14640e5821b0f820bda0e5c1b30395153604a8d0d0bd606f42a645eb843e08ac72d454d833e06cc01e8fb101463f9c7fb8fab181e19bc304829f04c215343cc419f84e6067c34d454d8b1e303c33786091b92164c6e585138cfe17d204ac0950a25146665280990366334a289c1b305ee072e0de81ca85ef1e1404c869e84a7094c04c80a31aa1094e695809b1c51072e7f180991f61025604a8d0c83371e5c3be84d0812b06cc04a821b0f0a3a6c051819b037a055a0cdc3c504563b4a04ac1b3037a02247d880a31fce3adc0cd81e700920f041dd8fab1ac637046dd8095015600c4369419b9f561c620b3c19b0396059c00080711c26023404582531c2e028c7598e7507823ae41dd8ea71fde3ab2129c1e701160c7c7d082550e363da436a821b1f823a7a0cdc1cb02ce0004038808b0336094c0d88c8a84a7022c3e0821b04a635147278eb9013600b413380911d66160c1e08ea684a702f40f3831f0d85066e05e85130335072e0b380bd000201c404582f70da2094c0e58d2a84a70004038808b02ce094c66d821f1865094e0f3808b017a0bdc1298261049e1c6c7b4817b007a020428c8e171c9e028c10f8eb31fee3e9a28cc1e7049e1c6c7b480bd05ee1b440bd85190f6a3f0228cc5eb04d50bde2a68513194a066e64585191865059e00081e700e20224045816705ee066c6908d891afa385c05580a31d66393c10f803703ce01240188f1f200e098436680830d320fe475383bb06c23ab26c4c1e70dbe02ac7b74d2198da02ac36f8d450132385a636cd6d013234620cdc00103ce0694038808b02ce0bdc0cd86bd1a6202ac36f8e748d7b142c6be8d450056393a285c1e70f79066e0f380370d7a31b46be80ab1b5e1c6c12782610d3606740cd8e751f5636cc7bc8e7b0a150bde67c82f71961059e0b38d211a6205f43c24d31843e35ba690c16702f6079c2a685eb0a32351438bc21f1a61146610d8519006e3de22f5c1e719161c5c0f3869b04c2093c38d8f6b05121cec2f547179a8a1c5c6904c8b83ce33e465f8717863e1cec7c1825482cf059c35bc1e70f7a1c5a0b3c17b0a9a059c0d886b69867079c67c87bd863e0b6476a82548d6f3adc35b8fe300621a6c1308f1e8e33366c0be8d628e2f35f40be8e168d6f33e465f831d85be3e620b3c513196101c60008071063a059c1148ddd00b21aac36c8ffd1e910c760388001034a059c1458cef1bba0c7435b8d3a8e23231418788d28d6f3d24721802d03be3a5416e8ffd0db61b8437187051e961d9c10182070126165474683bb1d1e0edc744858307da07f421182610bee0a7a18ecddd063a06f467780371d36317c72181df1b560b747fe86e10dc63d2c3b38203040e024c1468e97053a0a8413985f70c0e18143378e8f1d2a108c2ca83e11d1a02041de81a1033a055a18ecddd037a0c7220dc2b105990c766778e951c86077c6d580ad05ba3ff43708f4b0406081c14685951d2e3a340e081b31d26383c18e8f8d077a3a4218eccef0366383c62f817b02fa35d402f8f7282cf01c40008167051708ac74a416780e23a0c6ee80011c860b6414581df04061c4477e873b1b560d640d88e0e812b02ac80340718002069404a8167045201c47508f5d1df60b743de407184520c740d981e7050a1c6412781bd050a098402c86ab1eba1adc35887030d5a1ae402480670e923f8c645802302fe0744038829f08363f9c3038fab1b92164c6e5431d836608a4142804900ce36243558749037a079c38b824f04c2095418e86b10e063d7436c8efb05aa322c6198f5f1cb130ce0de829f06aa07043488c3299173d546cd4c339e8206840cf817b0cde30cc6078c8b03a202b47cf4d89845201620b3c09502ce00046c48de70452349c01180510d563d7436a4d899bce07d46f3828503ce08a416c8efb0e1a3d2c38586b3049e014413080251f15059e04a80010452059a698cd310f7e35ba285cf711d75059e0d28001012a142c14281e700ce))) (q (q (ReplayFast.packedGroup 6 0x244000802b0196331c6e980a3051637ca065c02b0122012c00081a50196059c28980910096000408d803900c2086c1dd83c504a2067428780990276354a0cec001023600e41e283bb034a018410d804b037a09ac76686d70f31059e10483bb039631b417b81310a1d032e0158091009600040b380cb03ce067466941e79f82086c0de819f0146142c70b419f8a163aca0cec0a31a11032e129811b04123a6c10d81bd050a1adc6c48eb30146385a015c0910002046c0d2802b0196307c6638095033e349c04d8df281970934015c04b050a00040f38cc71ace04d46ec8df50062087c1e18f1f00560984693869b033a00dc1e280ca83cf012c00081e704aa06c416f425583660f141a641e78362059e048800102ce028c0928dc282cf024402581e70092019c000811b065e059c66982531b363a6c0568e0104360b741de83c31df6389c710870d06c200d434e416782ce0936025800104aa06920b3c00102ce366c0908d6c82cf02440258001049a026c0d9834d02ce36cc6d2821f0a15059e0b381211a31059e142811b1d36086c0908166865f012c00081a505be0954135cd9b025a38aa12ac1b302360d3413587c102f6065c10d8255065d0b7e16f8d870242371216fc135025a358a048c00101220b7c20981371ba5104e16f80910002104c000804b01220b7c09b854d1c2d154e2bc8738882704dc7f0431d803602cc05a83b10b3a168431842df8122012c00081a50aa60c746f981b3036206d46f38d911bee04ac16f8df508260ee46f8431d863a06cc6f3431d836a37dc205900305bf0a140f3804900ce0b7c3658f4b1f3a0c7477d4553836600040258091036215340948db28a9b08a42854519825204cc6b141279b86102c6e34091809600040488127198e144e669834d024a39e2104ccd3026232c2093c04b0002069409382091ba60a2e1e2813b1be9082608d82090072018410d83c505160942287cd2b1c0238bc71382671fe50a2e08d8039078a0eec030821b050a079c03381c1051604ec09281bd1b890a2e7178e271c5a16543d442518a163ad409d8e1684130a1412881cb823600dc74d821b07760f1436b828503ce093c3cc871b1d9a1c1c104412780960a140f380670002046c093803900c2086c0e58dd31be637e409d8df5077a3fac6f841cb8002012c093850f023600e4030821b050a079c03381bd03960a2c09283bd1b92370c7f58dc08a1f049c08d803900c2086c14281e700ce142c70b8eb31d7204ec75a83bd1fd63ab2285c2850a150a2e0e58125027637120e5c2851c523fa46cd412782360a1414581270396068c01b8e9b0436143c0988fc501061464700450f850a36140de8d828517374c0988d66824f0a1409382518dce094435f8d6f02623802128cd19026234aa093c1cb050a079c024806702363a6c34d821b04c2093c38d870b0e0e082409286c5037a07040938dc6841338047a68d6c83970a1408d85131d36086c0b386b71b1204c470b4091809600040488209033e331c14281e70092019c0d981b1036a33e465f8d0b063e02b416f850f0e5d067e0258001023606943e083c10436067c0bd819703660cbc12a87b51bb2099c693419f8f82086c142819f04d6349c6ec8ded1bf200b413381ca8413082466381b3069908261048d67078a04d46fa4209823608240bd81b3050a079c08d85131d360f1410d816701561b7c09a8eb48413076c0d982510a25024602581e7009208240488cc7051634221a6c285062a30ca048c04b050a000408d81a50f82086c1a68c1f1bb237e404a8d27005a099c04887990b0616546f683b71be10d360d287c10436000408d804b04d605ec0cb854d04ab02f414281e7063e1b7c12a80ad069909ae3e0821b033e09ac2a6c1b3065d09ae14281e7063e095438d81b11ed209aa197c2851a8a393c75c802d04ce02443cc85830b2a3a9c1db8eac833f00e40cf8f510c6a0252104c04b03ce0124000824d04120a2c66342098002012c142832f1ace376409a8031043e37d478f802b078609841048d26865f0004197804a8a3309847a2432f865e06cc289c2850d7a34c42898d452012393a289c1e70e2d0cbe142811b1d36086c0d88f94863b086c363428b836606d467c808d1a1509361428d091b0a395c018821f026a3c7c0158ed104c235441e182098d3600dc0ce80cb87fa020a025c0010096339406581371c15080e1b983710c61032e000804b19ca04a47b6408d8816032a038c067050e1bf2025c001009601c470580a31ce20f1409d8e7280e3012c04581a50002046c71e8c5700e235cc3e08095043634dc73b809b005a099c73880910782160c7364071800238f40f08ddb00ce02ac0388d370f7e0932025c0011c7a07846ed808d1c1604ec0928e731b520ef41e28e6f1ce2012c20480cb037a39a20fac33b0599032e0338287063e1a82046c1a50002046c046803900c2086c71e8ddb18ae025469b8de10499025601c819f032e032a046c0011c7a35cc0188ddb0156078403380711a6e099c0c0806f0d761c1c163831503f501c608d8e3d00623a6c10d82c7026a39dc73983c3077a39b47378583009600461b081ff0e120042000c00100e2022c04a8ddd011a33bc04e8e0f0452390c0d981b103be3a0c6d582df0e763d5c101408d812a01c400081f51c1e028c747808d0116) (ReplayFast.packedGroup 6 0x1fb41bd83f08007000c3f7800b094212a43f8843d1e761fb42f087f7030b15ac1c985888113061430487d48017000c3f7816f1002018c00586bd0fe60224281850d0a6e1fc412b84ef087e139427184650d4206bc69746a1808206441fa808084af0194034806300ce1a8425c82568113000c3f786090faa1afc37886fb1dca1e4c04446bf817a0194031818a8d7b05bc400806500d2142426a877f0ef61f2c35bc78b0113022429e44e18cce182a12bce8b1d92353c6f78469007a02c40c884e11dc605e412b8f408d43018c23184fb09fa353c34fc03d0101002e00187ef083201a4031837b00160f3c1e380390d3e11a479d84ef09fa3c040408d528d3f0dc421e83b0801705bc40080030fde12e43f8850d098e1f4400583130fc63cdc07587d480170dec00187ef02de200403280690f161dec005834d08d213bc2f5c7f309b3142426a434d80ca01a4218843f09b1002e00187ef098e19fa001c419017a12bc12987f300061e2c3b5845d06f60fac78487ec800702f425782530fe6000c00581cd0fa9094e032806903ce081e21a808f9e4a1df2005c0bd00161fac29b84af011e1f1c044408f80ca019c398876b08b21864193400b89e614dc25780bd02e202243e3876b08b21174218800b09d102260b788010c760d6433d400b87d6104a001c4af017a05bc400806500c6019c29e85030a1214343f987f1088a000c3d886f30e621dac0c584590faa1864279832704a61392001c4af017a05bc400863b0112002c001808f00ca018c330820703161f5416fc4f305bd0a2e1c78404840f1bd43b6845d0bfa0fac2c0842306fe1d343b1416f840e1a443fe834d0bd61fdc10386930fea0a2c39a86f904121f5434887fd0cca019403480630bbe1f7403e869f0fe60f6c80284031a4e09641c4839d02de007a34fc2070d261fd414587350df208243ea877f0ffe019403481e71f261fbc3f88f210cff0c643e8460981d615722f5c2070d2216862ed87fc8b3b15bc2b6801e8517081c3ff8667060e1f9c187828b059a1f8a2aec30f0fc50a2e0328067054a0ae41454557883214ea28ac4af08b2115c05e837b035a10140e284190a81094e0b887ea840f081c3f685150bba1ff2103c5150ffa081c3c0873704a61fd427b854d8bbe176c3ee87f704a218cc337425180ca019c19a833904a1145612987f50a4a17bc28a4513866a19ba26cc4d70fe5081e28982530fea136410386270bde1a1a16fc16b09c9081e12987f509b2081c345826b0372139416f87f289b3019403485030a3a14843f987f1086e1362289c7fd04a61fd413582df0fe6144c1a64519818e062a28ac2070d0d144e12987f50a3a0f6c27384e30c4e143e0dc868a8a171774209c3db0fd90d362ee87ec85bf094c3fa826b00ca01a40f384d509ae1fbc2818431086e1fc432884b7092a155416cc3b308d109ae032806909da13d4209425385b2094c39a877f04d6019403484fd09e6104a129c2df0fee0b64103806500ce0d343ea84ff0fda17742f287fd0fba15ac2f786890baa0d0412d8252869b0b64032806904121bc478a834d0ffa17743f684f109f6104e3f981e70fdd0d360328067069a0d0419287eb06a21f9c18387fe869b081c194c5ef0d110b7e16c806500d217843f684f109fe13ec3f987d50fde079c3c086fb04110b66103806500ce0b643ea83290fd60b7c3fb85db0ffa17bc3448341064a1cd437c820885bf0ca43f582d90faa019403386330cde0b7c3ee83390fc60aa41048327065f1c8c37842df840e019403480670bca177c3f687fd0ad617bc2e9868705be1a22194c207065e1fdc319866f066a1f742ef87fd0ad617bc2ea83290d110cbe2ed85e30ffa1f742f7833504b619bc17fc61f0ba90b6616c87eb066e19bc30f86330fee176c2f187fd0fba17bc17bc25b0ba90b66103806500d2018c03382d90fee17842ed85e30fda1ff43ee85ef067a01f434386890cde2fb416fc50306820f6c19287f30e6a1dfc26a42d985b21fbc032806900ce18cc337833b067a1f8c3ee82a90bca177c19387ed0ffa1cd42b585ef0efe174c0f383db0fe50b6631a866f067a1f742f285e30fda1fdc1cc858c85170c9c3f542738ad6162a135c6f904121f5212ac25b0655094e19287ea84a31fac3f182a9064d093607582d28413019403181fe840f1ffc32983070fcd07fe0e6818883cf10d426b41cb8cda0ff20d2c4f109d1067e35c8752833b0d940b3c3a701973eec02a40958ae2174a048c029074e3eec029404f806e0202025c4c9009315743328556806301bc37f81d0805f1114276851b09c500ae04d802f07da01ca008c26303c20a62000c1a5000200ac72f801119de00c409b8e0e80630044677812905b1004672181df0022383c09d8125043e3a446d581bf1d263a541e183bd0e1e3a2474680350b0616541b083a70ea61d5c3828f4b03fe0bfc10340118236390c0ef80491bba317c10f80111aea025469d802d1d2a0b640328049015a0b740968e9107860ef47448e8d0b2a0d8438982068023390c03280ab026a00c41638e9107863a247218e95077a160c0088e8c805700040d2804b012200ac027809d0142025c0658dd3025215346cd81bd1c2d032e065811b02ce06740948514833b3d940cb803d04e6076c7a886350a8d059e0d88518819737cc0d9819e8057)) (q (ReplayFast.packedGroup 6 0xe141cb801e98af004c7ea4c3380be092260fc77308fd303e3278f3c97ff0f941f48dbc90031e8c3b784568fff1dbc3d147fd80be05623fbc4ff08011fd6263846a8fe7179c33c47f180be13041d783ca8fdf17b430647ed80be056a3f5c4f5096e19fa3f3cd4b04ce39523f1c4b11e391cae3958770833b103c0ce47dd9afe06046a347d98a4215623eac50909a51f466f48e1b02fe351a3e1c44509d11e7601180531f2e1e72354c6a908b11f063cb87c88f7b194434547b583d208523d4cfa51ea603fa0f7c1ef03e218c23ccc77b0f0b1e2c29e448d81c20b4a1b8c48d06e20ec2095c12b02091e0e13780828ec7190c33c423980361d3477180f0845308e467b82291cc908e611d8225047233a23afc7c30f5d1d5e1d5801e87533e1426940cb8812032c1d447538b4a0862037cf9700dd1d362b9873b8cae18c239cc4150b220e9a397c2b106760b3a38ec4ff00fa06b238dc71b0e3a25542e08aa68e3b17142df894e8e372ac44a985c315491c661f1853a8e2f10cc25184588dff10cc37f47158a1a3df4389c53d0e131e3c3e546ff89463df422c876d0f911bde1a38f228d8b037416746b789ea11a207cc44509c903ce07c801301e5000e00187fe8bd716241bd8456882710fc79d4209887e11a20b7c6250b1500be31685888007000c01787ef04e61fdc27d82088007000c01787ef02de128413987f708e20e34104c5e10fd905be01787ef04121ec413987f702de200431d86610b7e1ff420987f509ea1686261850b8d2a136621686d30d95104e13987f704121ec40b788010c7619842e187d9005e1fbc3c5800306321f4426386c5038a01a43f9834d8a1214f2034c4ef087e11aa017c2090f6209cc3fb816f100218ec2f087ed005e19841a684d90b021fd420987f0805f09cc3fb85db0ffa17843f6806500d2018c25084af096612943fa87d10fe213dc365850b005e07143ea87f303121de40f344d984e61fdc10487b102de200431d86610b861f641a687f506321f4402f85bf0ffa10a43e3800309821bdc0ac83cd0a06142424686bd0fe5104e0b788010a1a10cc35b434d84e61fdc10487b102de200431d86610b7e1ff421487c709ee1a5430585e70cee0c642818fb90fa100be1ed802e84d714347be825186b214f2104c77b04e61fdc0b7880100ca01a42f087ed041209ac27885eb0fe9082639882730fee178c3ee82510bc21fb42d0877b000601a403184d90fe6104c1a687ef041219bc31b8bff17da1f8c03e80c70fa9082639882510de605bc400806500ce1a543fa82090faa1bfc384434d84e61fdc3bd85e10fda000c1a644d982de2004032806903ce13643f787f50c6a1b421a6c34d071a11ba2d0c2730b421fda387c5f50ba51c3621f846e8e13002c3f5470785660b3a37fc4f100fa05c40d546fd8cb2127a37bc16f100218ec33d8341060e0c3c3f387e30dd70ac412946e78cb20bca35bc4570ed21dac77286b68dbf10f423646d782ba1b560d881588a17076428546d3836a1552368c6950cdd142e001815d00be142a365c6951f851b1600186c380be057233fc43d08d5157615882d08a9b0e3c2c6450b862e1f6212bc4c308d1064e1cc8588800702f403280630006062c3ea81930ab9000e001855c84a7196408982f280071bc403280030fe601a478a81e70fde039433f419380061fcc05e80eb01ba1fbc3e884b304a5022612d8efe8007000c3fa84ed017a05bc400863b00ca018c0c984310c4210fc22287ef0fe2129422c87690ee21dbc77287230df61ee40c586610faa02243f58257066e19e433785f90d2a1ff20c9c0030fea13b428f84e509c6104c3fb86330a161ff434a866f035e064a209c5e10825064e27680bd00ca018c33381930ab61f540c586f10e46153412887fd0fba10ac2f287ec8d431db43994257868205bc400833702e20cb415c83470fcd02260b7880100ca019c005c3450649000e05e816f100218ec032806300ce000c00587ef095e094c3f980890d421e2c3c687890de61cc43b587b31dca116422e86610c320dec2c0818b064e095c3fb87d50fd6140c2c4833702e219ec316834106591a8605e800300161fbc257808904a61fcc29d85030d421ec437987310ed6116430c82568d7b13c41ed84e284af0194031806703160c9c3ea87eb09e6095a350c16f1002002c3f784af000614ec28687f10a06150405e808904a61fcc31d86610d861f4435e845d06f61b1436887f70d96038435087e28da30dec2df85c306fa1ff43ec87ed08521304366c05f079d1b2e36580d10ab91b2e00f86c78ade1622362c37b07ba138c27887ed06fa1fdc2b685888d87072418483130faa1f9c3f186bf856207d235ec7710df6002c3f784af02de2004001853b0a1a1fc428180bd0112019403186a10fc603740c587d48d430c043f386098cb2044c26ac4c10931022612987f302de2004218844508b21fc43b5850d0111002e001816f1002002c21f843d069a1fcc3f8877b0a1212a4044c78b0a75002e00180bd00ca01a403180890c121f540e487d101ca1f8c0c586f70de21bec3af8f150f261a84250853509aa002a350c16f100214ec18085030a1a1f9c3f883f18cb2044c25d849884af05c42724089800602f40328063011205bc400806900c61bdc37d875f0f2615043c184a100171fcc2778f3b08d2) (ReplayFast.packedGroup 6 0x10bc1e4502b866e0cb40d981a6a05306dc0a95027887a3d5a75fd0271d7e14e470e50278a6a14cc70c4ebd9c363af429b8ec2857f0afc160801ea04b0c3c17d830d10dd408e17d830b12d537ce21e8df29ecf011c7b3475d8a1a12a43ae8d6ea04313f406f84c708e1407e1878fa4a03b14342548dbaa037057c26b501985720d441964f2789463c9a80bc4050d360f2279ec5091e7940562868b78a0270c34453501195c20d1c5cd500f8cae40362ba8630a01714442848b74a0130c6442a5003862e2522800c05f07913ffe2888b709ffb18b41954ff78ade162a7f9c2fb13d53fc632a86309fdf00f42024f059e0a331a7f5c29b04f93fa62198b6e9fcf0c6442d4fe385361e827f0c78b04a23cba7ecc30b134d3f5e02f83cc9fab0c5c4ab4fad89ee3eb27e3c6290c5a169a7e2c50d0ced3f0e18788fa9f7f195c17a4fb98d360f3a759ceb305913ece32c811309313ec6215855a9f5b10ac2aa4fab8852182a1bbc37506ed3ea633680f89f4f12942578b708fe71fcc3054f83885a182a76aced51f0629ea76ac30f1da93e9617d8ae49f4716d467b4f79841e16b24a6c94d061e3de27d0c6fb0e8e073419a8eff0656057c1a081ff06ba01ac14882789f3f0bec5644f9d85363e66124804f04f93e5e1858984928b0c5c4a24f95870a16227c7c29b0c253c9e2868f269f1b12a45ab4f8b878e00ec1e64f8385f62b427bcc30b13613dce17d88fa9ee30bec5704f6f92aa0c0c5294f6d8c76190c5d64f698616234a7afc1b906553d5e32886309eab07340e388aa9ea73b8c234846b06d2035c00f4f49861a22e27a2c6150cf53c0e29e8f030cc13cf62868b6c9e6f06bc2ac4f258616270278fc317128d3c5e18589c49e270c1c5754f1182be06a2785c30d11813bbe223801e9be3044c6f84ee78c8e0d1c33c4ed5860e2912769c30714913a262158e888a2b13fc3d887b90ed61e3c28a4ed18632214a766c29b04853b26224801e9d7716e467b4eb98caa169a75bc1b705e53ace30c84589d5b3b7478b87169d4f0bec57b4ea1860e292a74fce91086a12bc0474e9b839a0632103c2071d2117a632185e90ced3a5e10c82449d2b0d3c17946a781361a9a749c6650c153a4621a8c5e9d1f10d462f84af1e26331a746c4490c613a2634a860a929b253418b8a9e9d070bec56c4e7b862e253a73cc317118939de78a87889ceb1a542ad4e73868a2c6a738ccc70cc218fc5454e6f861e2c6a736c76f0f72331a2a7c4a3018e07342a787169cd303ec23f4e61861e0bec5764e5f873a162272dc30f176139661878bb49caf0bec5754e4f924a031c5b44e438bd21d8a71ec30711c938be1dc85aa9c5b02c407b4e2b94a20c1c558488589522212713cb870bb62df2710c1cd030d385e61d8c9b0a6e324a709c34b1ef6383e7c78678992f325c29985391871382e42c83071089380625784a3151137ee1838a54992f30dc29b8c9683ef12bc25888588133009c0fb4031813200c2212c0a1084937e62228608819702840654d1986323462658c4f1196133be31a8cee8fb31a4c3ec47a18d2a3efa367c0a30f4104be09786ce8f3f008c3cf425789ea095a0b3c4ff02cd0b6632882d88d8b0cec3624def856637ba2f8c6910be1001e2cb80069bef1eac3d04df5883a14ea6f9c4b908d137c626084969bdf0ccc1954ded8c5a16b26f3c62f05e9002615983330659001e00380089bc3149c07c4ddd8d261a2a6edc319061e211a3eec7dd1bd137666a98cc1024232ca6e9c4f508d5372e324863f0c8a2eea655cd53025a04d46554dc9862e25fa6e3c0c70dfd2d0e5b3837d168501be011806e884b14e42124dc5807202bc0a080f091b3236446e837d11b5370621f84e49b7b15d400f4dbb8c763b9c33b406f812e01bc0284db3826e0274028402f867200ba6d7c57707b2174a6d5c4f9067a1b426d4c25b04e912ae25384ab095a2d721e9c59707a5369627f81ac9b3713ec2374d91886a115a2a7c76b0f1615022a4c5490a9e19ba6c4c6910d0d361627884009b0718ac237473f8e7e1b8a6bec17105720cb26bac76b08b935ce2b4858a8e9f18ac312849a8b5f18dc3a745ab8b5e18942d54d6f8c7619da6b6c3db0ba5059e03e8404801f0d147974007801e001c0b34d67817a358e0e2815299eb0d0437f42218866115a048c3610121087610e822119e932d60968cb49abf04946554cad996a04846564d53826e04cc0948d5e8ebb1f2c3c7853a8eb71d1c3e6471d867a1c723a7c33b1ddd1b06279866e805f00bc16640fd88661b0478580fc8d83031438b45d1847e018400a8212840b173c2e885a680130024102441183be0f4e146820483ef025c20884cf06c60fa41e9875b0eba1abc3a786c100aa0dfc0fb80728f571eac3b24d51802e0074771846c9a9f1d3c3ad4d45902a0c3c4034d3b87ea34de1b483de9a63194c3444d2b9e72084a693c4cf02d13486056810686ef0ddc3184d19862a0c344aa4d0d863221b216cc5210d2612dc2aa843d05b21252685cd0b1a1a204406289089a1b0304063888a9a17214c47780c314e921ae43585b510d11de615581611e2106262698779031117c62f88cf98c9e1a1a67bc63d0cc133be21e8ce58cb218c266dc3b10795331e31d866099630f6c2014ca58ad21622645c659092931b615b80d9059d317e28484d0870b)))) (q (q (q (ReplayFast.packedGroup 6 0x59488e805286cb103c1b283a483e3097c0f885d287e70fcc0409153802e0f7a8a8c56b0ba9453e2f7860ca29b17bc2ea4dc189de37028a5c57105ed45260ad80ee887302a421c847ea28f0cdc19643d3882a077c1e9514582c23e4a3fac4fd0fe9450e219847c8d4b0aa435246a98d5219828a0c76b0441095619a8254a27f169410a511586723caa08ec11d220d42ee03e90baa1a70cec8694f8789f63e1a6d4c3351b511eb627691148e0f0ccc383420989de082216cc4f505b108e600e823887a7165c3d683d28e1314ec384867aa27b0a6c124513b838e3c6a89cc339059944de4f48c0ea26b16247fb8384a2670ce433751318d2619ba78dc4350186116478d8f30a25f073429e512d80be044c26081588ebf1d7c6634f238a123c8a2d8c5d51dda16c2851c695214544ae08a874e9d1b43ac74651298cb240927d9c1131f6618bc37351278c4e18a405d51258dd23dac69050cb8ada0e2c2c44e9da1963a741ad8e1a9d43407c75050259c164092891c74306b940a681481a2a24318b431282f2a23f082c0f9511d9eb61ab2854c63b2151446e281855890bb0d1442e45ad8cae16b206bc2bf01ad4466088815a8d4f00b43535057836606e40d440d789fa035c00f503b808203d25b7d00b16de2e326e5c65920ad2e166e58b84903740ec187881a9f2f3e5c536504ba0963a4288bc2b10e99445628d80f8a22717b42ea46178c2e19ea888c30313d5443e0dd81c1065939fe333860c9c8b391473f8d4104ce3922722ce4504c609b469e4e459a66099472249dd868e0d144ee510d868a0c8a885d0eb19c929561a18a5499cb1114672510986d2007a883c0a9020144161ba83dea20718bc16750a99b9642a2880c21520e54246591834315f140ae1588ce492db0c5c183896c9fd342447f48b5481af035c0b6902aa1ff195c8758630a1fb2c542868b0c92b30d1c4ac50fb8616267278fc30f1e3d43e61a28b069d1b196474650f7861e24a287ac58b0c5a0b32879c25f0bb1035606a801ea1e30ad415b801ea1d70aec87550ef837e056a876ca2b0a12288a875c2bd003d43a618790029f373e6c17a4b6f8a1a2dba4a1c30f062e250a873c16b0a5d3f5663682cf056a007a0b5c16b03a6069a78bcfd5061e3c5a872c38521c7196422482bd0c612e5e33c8b970ced43864b0850912c5437e27e8ee3003e035c23550dd89f21b4286dc1d303592e960878154972f3b9c1a28abb0a122ae233ec67d0ec62e5c2848ba4a1b301f43fb50d785f62b0286ac11305dd434e06e82d29e173c2c7f3c30f1fcd383e1a28e0f064943462578ab6a19f076402450cda06a1982865c35706b23852864c3450641228e1a1887a912b22544518511112d431e45485051141429e32d8630a077429c68c903a9037346418b881aa18b4314181830510554316437831512d5207618c8307062e2072861c993061629ea860c347068a2b0285fc4f302d613a2670c1170df91cb639687c8845308a411e823b0456338285ec0b3016a18c284bc63b212d3f567ea8ab2a17713fc20150239a2a1e7c6ad4b858c7a2e127b7c94120463dba85cc25b216f0cf403e827a92830c3c4a050b5895a223a859cb69117e129c5c34a07940e12942598834940f281c2568832a1630eac1e650af942228742538840a15b126c0df8494955716d42df8aaa9c170c6470550ab8c4e11a2854c6431705429e68c88589e173c2c55950a583b2157a851c1d50abd428618789c88fe718ec3e387f2a13f0c6441849df860e277a84ec6570b511b2e26486caa1370c3453d509980be13241e750978c8a191c56c5095860a224a7e4c4271f91424e2f189d8a12310d421b8b50a11f13f4235508d915612b45b8508989524222845c30f1551422625a8898a10f0c6445d50859f4e420e2548b4c8feb037c3fa5081861a22c26dec5731b793e1e1c68f86a0ff12b44594f819f0211fa83ec319105940ce02f8244983f307c3d75025a04a40ca809d01315291c663c68718a0f712e433f5079860e258283bc30712b937ee1878dfaa0eb2acc17d8af8a0e719647995071888e1d32837c30f153141b618c88aa93cf0c1c4f3506b860e0c3c5265069861e29d27cfcfa5153d3b4e1878ed29d4f3a9c55849e9838217c2390cf9f14d917ee7b88a9485070c1c4f440a5814a17ec1418720935b16d42e189aca0cf0c3c53950658966129444b50638c9a0a9c3d147ff8ffe116a1d4c645086e14441d4867aa0c301e46d2505f854e19343cb47138e2619ea3adc75b06b928562848a14912b14242868894a0bb0e34810505b834e06a401e80f49eaf111c7ab5059888e0eac1bc5057888e18c282ac509086a0acc257904d0efa1f243ea8f2f02be0d04004504d8eda413422c5053856637bc828c1b90661413e78a84d2a09b02f4167504b8efa1db46c845e98a1a17a2824c03f0355411e17d8ae28e971a643a5837ea08b0ebc75c50438cae0ebc2d65041886a134a39dc6330ad21cea3eac4350fa940fe1c4858892830c1c18b8940a07b2e3421a8b5c995705747058cab1bb140ee185882a9c1740947054ed99db238dc29b8edaa0730afc1955037834e06dc0ab50358c76190431e8af4a06721641828a5295170c644264a7f94fe2a5c2828a8a94ff14342848a7ea0630c64428502fa05e21442568a80a05f12d4254884ca05b) (ReplayFast.packedGroup 6 0x18d431b8989169a07e45374fbb8c6618d431b8b57131607e45394d3786ca170631b881a86cb46bc05e84910b8246c422a91b3018a0324187889f06ca46ea646c5db117d0d9610d84a10cd219ac63e91a9035a30ec29c85351926326c82483c11a6e32145ee8c8d00ae3eec1b251bb894222c426c88bf0c66176c45c51b3894218cc31b81f723662a9c54f84d92373176c55851b38c6e07dc2508633096646cc42951b58bb6215a8d7c5c10c6a18dc8da91aea36f0a6c7db51b58b8218d409a830f112146c609a85c10c6a18dc3198d0b094246c442581f7236721442ed84d910ad46c62e091b1018e0c3c86351b18c6e35128d7c135109546b62508c97186a14d429c8c9087eb0fd41d051a787960f341fcc3f91f6941261d98c7c9a6f0fd433486330cd618d41b48d370742137c82451a3861e2a02410c637104146762ed85dd165145c60eb91a6905719a433181d703821562410ca890c6a2d4406389108b83124408d821b00be2f7401280570d561b642e081b1220e30522e0c05f094245c2248c8210b8220ac8ce84a10c3a18848568623235a12440e082f9234546b6250861d0c42126408b91a2a353187431081b5036212628d3c5230ab146768d3919c96b306ec05d488d96b212d444651a78416468e31b9024a33b12848d4861d0c46188410c81170932439e0e086e6a18f18d431b8a7b1122030448648ad895e12cc45650a5921a031447a50a3895e12cc4574fcb8c66469c06288bf0b6622e25b3c5e1159123262f08a6c905720842e084a10c3a18844158111093120ae415805f017a12440ac482b8c3a18847e548218b82128405e86350c6e197c5448b51018a031c44f891100be074c0ae44d98cd2198c26c45c1894219a43198637105622cc41085c1129226744cb80c7095e16fc46489952146266a2e0c4a1017a19a4319866b0c6e2d9c5448b7d018e16dc2e0891117062e1c89b8b89214a2dd486381d321ce325c0b58b6f1921431e2148b2d0c6617845be50a58cd2428e21690a296cf128433486330cc612bc2e285c316e213645bd482191662d9c41048b38c6a22cc5a84b678c6618dc5b38a89018a227a5b3c5c309662262410c63510422624259899c905712843198b67218e20ac25784b3233a429441285b52352209a8cecb670c6618dc8ce80c7129e46a42da8950a33b18cc46685b52352233a852c6690cc6467485286331356468c4d6519d8c66468c2dd842d135a26aa415d0c709422d9c05e863712aa0314063882b233a234a8d2c5e11309431e2508b67218e16dc2e191a52352469a8d5c0c5117d46a630e83af0c4242b28d3c637117a031455651a18c66187431091a0a34b2d9c2db85c3234946868d085baa34b02f431b91a3155a031c491919d8c3a188408881d3233a12628d1c61d0c4246861d78fcaa18f431c3198637233f0c2c553519d837608ea863c5bd233a431c2de86330c6a0ebc291917ca18f128433486330cc618d41d7917d218e15528cec6210c3a128485650c78c6618d48be842d0b752d9e319861d0c6a18848cf8b6716c616f486390ac96cf187431a86210b6e170c8ce8b66a33f18cc30e86350c4226344c985b5131e46761d790aca18f18cc31a83af16bd22ce3198635169a170c4c44895912a431c459519b897212628ccc5710ba921f641c806d10f9465e2b885f30ba9465685e801e834b06948c9c1bb09c546462f985a6810f00f4043486791620c1c433518f89f60e642344e8d9d1a007a8c6c6510a5a1a2a8c5c64f0be616a28c4c4452209461e21e91858cb2044c24d4f818c6a13bc3374f078c7e14147834d4f8c8a3e0433d43d5886619147be850d09463e021bfc4c508e10d8e1b183d51a9e0dfa01bc03701050fc621e83f0a2271fac27a84b7008211a2786c22108663c32732c5712225390605880b509c938e627e846e901317b404a423b8cd619a40d3422b902a0c1c4044007882a001a112c26707d227fa10fc21f047608d41158e38843f089410f822f1cc9089672582251c81460e27d84708b7726ec2dd89b7138216cc4de49bba30626ec4da85b9136526ee2da85bf1375460e2de85c30b8a2eaa2ddd183176216ec5d651838b6e17045db4ff9804e014a752c125026e04ec6604101815a0402733c1ef04bd374e2618dd29c9b0aac1914d5f826207146a98d5e9c7738ec2ca8e4d0b063a9271dce3b0b06399a75fc0a31ff13af675f8ebca30307a4109517f807203d28becb9d16be12bc5d6491986de0ec240bc8171232071c4594817839e073440b517b882e103429d517987b606928bbc4ed0a3a13928bac0af023145ce183830f148545c605e815ca2df044c0ad516b81ca0b4a850c5050a7927fe50189ff2141459e203842293ff280c4ff89dea13f43c400f80d1059d27fe50189ff22ce427a4ffc92f140616f48b589fea2db10cc2528e6d08b145ae2e18d7313f945a607284c708d9459e50182b122c627f42da89ff22cb083c81951639fee3bd42c582d106da0104068801e8e5f03ac39747c18f8219ea8b0c62f0c5212628afc0eb00d128265048839095e20ca8aeca11145612c44204a09896a12cc50450af940e42ba88bc637222d456e27d8404a2b315c42d451579dbe090a8aac2ab03fe0d0c378872306453c6678c84d2a23b2bcc17d8aac881f0d8c01a86a2874b0094055817d013a)) (q (ReplayFast.packedGroup 6 0x187c30e85a7006a107c8d98c9d182a321462d82d5008e03fc1b081df0b2e3bf400186a2883f160c20f85c78b8e164c2ca8c868b8f31742c88c54883f18cc31a89b322fa088c62c44118536004c2e0811b0c66029c00d80190c6a17dc5e491b305aa042c5e1841f17ae181c5ee8bdf01fe1b847a5879b085a10a41d08bd30b06171c10a8bcb0b26088c20845c797ba18cc30f861d0c6a163c2d385c707720ebc5ec8fa71f1a41222adc1b305e5107e31a86330d3a315c1f0855b053617048d9810b17860b5408d80a70bee06d45ed840b01fe1b8c3b3841f0a662f640a68d828d3b106414d85c12366042c5e1804705aa2f2408d80a70032198c1308bd3006a2f74305858301fe1b6c35c870500562efc1378bcd00ce078434e81fd06c2088c5ea913f1795156e5e380a3053646cc16a85c10236029c2fb855b015e033c5e180ff0dc61d9c6f68bdb015e1874311863703822d661798f6e8ab70a6c5ac8bc7083219a4331855b17b614dc713c637129937de2528a9e9bdb102c00d80130c6618d4367842307c202041d08be507da30ba602c0a1180a2fdc5fa8c03046e37da5acc6230c4206fc5ac4d838c4618840d881af0175357e3578d538266014a683c7b504f532b616a8f6e99330bd47b74c9382ea0022646c5ed22b131a67af8efe9047075c024480383ae1562268c8231005023e21a808f09a1232e1a283471575208e0e781c71195200e41181cd1005027e04f801096132b4c1a18b0898cf354c6af8cac98cb07347984c6389f207643654c61841e4352615c433094a11625e7c43501861162545c3931be5254e3488faa92931a547c148558b2a341a426c6291bd920ae21e84b709352086327857123211b5622284ea8d87199c7c7460181a6043425d8158873313ec1cc8d8303251156327900c86b7112c0d242c1866a09bc82841778036096c16090051dfe05dc1ef423d810209ea11dc5271fc904762548454819708f418780cb017a047411e830b0c020d6c36a80c70d8608ec1638c2706b206e462046d58c6a18dc5a886d521851b0e05e88210daa234a1adc11d01960d94319835b09822df47e885db170d180611e82fb023a032c05e863715b21b0c7b7423d823a032c31b8601047a2a2236ac61d0c463ccc089823f02a50d6e632835b186d08f605e8637047a1b0e26086c28c03047406580bd0c020574260811d019602f43008153060e18dc0878a468c030c5c02f80bd0c6e252411ecf6f022608f22ffc11109a908f62608156823b08f418c823d061e18dc065881b047a215408e85030c010476065811d0c6e1b5411e881b10aa20ac1b285ff0ebe213c42d852718720d6c63346d586b20d5c61545ff847a032c33586371036215431a884b06ca02f433484350bfe1df4269815f034e201c0be8c3a8bff18dc8dd881b0f663e8c2ff46018cc618dc33486d4823b18dc40d8601047a086c5458855004a18dc42680cb06ca19a43318c3b193236cc35586d9023a254c60a48558c6618dc42a8852951718cc31b860110a6213411e80cb06ca409454588558b6a17fe2ff8854951719a430e86230cc618dc5ee8c99047e0bd44a9c4870dab156c70b88508c030c3c11e45ff8c6e40947bc882a847b18dc36a8859058e312406586d50c6e216416386011036227c1b280bd0c6e216411e86331172178c420829b0e3a323462584bd0bfd180606586370daa216431a8891113e18dc812881b1fa23234300835b1ef23f2c6344601986a30ac3008c3a8dab032c0908131180e0c3405e86350c6e29ec06188f5036e08ea2ffc8b1083a220a11ed0c7018a031c40a40cb92a61b5431986630c26389c33186d50c26254c1b280bd0c6e2a2c64980cb0982323c63281590c02044c75340cb9926254c36a86330c6a18dc64685ff18c62f3c012823d0266216445c88910b663f2c06583af18c1324e64984c100be4682646c6350c6e2ac48d58b6895170d945458c9894a3323445c4953861e46d436a80bd0cc618dc18b8307237e184c5438953225a29428dfc30f236a1b541b291bf0982323c6328601193146fe31986370bb62a0a8dac30f0daa18dc7e891bb063246d2415c319105546ee319863723630c6418788529ef3187c30e83af1ef13f463318612992718743118637204a06cc7e846d58daa324c8d450038c6618dc5558aa30b722a92649c6d51517188c31b84c1036240940d986e68dab18dc8d88a89200618dc8d88a891516086c31b91b11512046c36a814702a246ec6498c1517ba02a401280a100a21aac36c8307020546ee31b8a890c662a0c2df8a870536178c4e646d5817a017c36a51b1852207141b286330c6a0b1c87d830f16a22df441080c5113e07645ba82fb15b246c41a0835d0e8a1e3c2a08c4f0bc617f450e829b170d46c630e862305e6051c62550fb861e43ea415c637109a0c3c44f4365894211548d4882b06ca124631b84912362253425790faa36318d431b91b114dd34de0548102905734dc1b284a10c4618dc8dd8f6f1056094a8decb6303f2264a8ddc4551a6e07641b2863721d220828d9c6371edd115669b84a1017a11540ae51b19c022a0222acd3706ca128405e863702ae115424881131edd124631a863713122d441888a6e88ab115424891b1078231f28d8c49118760d9425086690cc618dc2af8c93235f14e44a650498c66) (ReplayFast.packedGroup 6 0x3480340ab85aa08cc0f08efb1e9a2fe45fa82e706b22ff2031c29b0c6e206c7b7804d00a7043c0ad402583f21242003c0050cd2198c31b829b000e106403181390b8202ac119805317de03340128be50abe46ba012c5c103b20092066c6370e21009631b894d0a660092029c0a1004e014c35a87670d5a3d3c0668be5029a051c5f08be30152401a066c5f70d9e0d645f881c117d102ae14d8139000e0284002802700c6014c35a87670d5a1c147a784190cd609ec001866304c217dc11980cd020a02ac5f640cd82f618d431b8beb00e22f847a682c7019600340f281e3019a2554219863f094a200209cc0070142018c13083ef0f3902ae2e7860a80c718dc14d8d18800f18dc14d8d190c6e0a6c40d866b000a09ec00186350c6e0a6c13080ab027204fc07b8041045a025c3ce879f07f61aac00381b900c605fc61d818f185d018e60e818f1849001e04b8063008a08dc6378c35000e05fc61085cf03763254648828f082e1d2211bc09700c601143038237031e30ec64e8c7302fe0a3c61287490376105c64d418f8c6618dc0c7423780c631ac63f8c2f051e05fc3a48c1d082e06ec63d422d8c6618dc5f58bf3031f08dc2c189b702c70c3c4a7413f8cd219ac0bd81a90f3e2f940dc835917d104e609f811f83661874311863716b102ae14d804d0c3a188c31b8f6f021e156c0a9406787920f3c2608e650761014604b879c804b06d45f8400798ee0fa46444005804a0014022829b17ce018c04b80230b82046c02986ab00a2312430381b518a2313420b8749051e001a028c02517ce025c14d85c1023609843cf879d07c20014319863507ca0fb46238c4306d20e840208bf7030206bc60c4025827208b41378c3f00ce0014028817b031e065c60c8bf7004a02ac02281b51aa606c40d98c4d0d563024620840b0db21b943a48163023e0d2407f405180a204e4116826f187e019c0028045000618d431b829b02ca2fdc012828d002a0bfc0da913f189a30f46a9840b050a3d0a146c081027208b400280030bee0a3420581b51899014609c8419045a001402680030bee311402883c882cb00f407b4051881200fc0288c47051a3ed40bd818f032e06d460c8bf7189a02ac01284cf1abe1ba40b2428d8c6a18dc1f0807d084603dc3b28bf70d5e00946a94051807e18cc31a8050827309bc30f8138845b09bc30f80a102733124048c6070ba9001e0d98c40800b001404e8c26800b001c62480910006098400286350c6e309c6218be7026e1e7c0bd818317ee01c602080f6800b02443198635188600fc002805186d20fd2002c091188600fc1378c3f0536309c09b8045000618d431b85f7188e101c0288053000a00945fb80f7032205ec60c8071188204e43778165099e03d209cc7670d9e03d60e08c4c80a3101c35586b50ea21d9c212842318960f841da8051188a1d84627858f0b2a085461e4091800e17dc1bd8029184e0244624813700a61abc35a876501ea041462340f5853604dc02986ab0dca31241378c3f000618d431b85f70eb21d9c3678c4d01ea04e40b3807b01ee06ec5fb8c190e7a070418f8c40827304e462740f5899a137c07a8c1882730f7c780801d06be3114732821508120e9c2ca8c3c81eb18d431b8053074a1aac3588bf70dca1c0c01e80f701ea05ec75f8165189602b40a18c088123001c613809117cd04161f19166812309840148c4900561aec357813700a5001e61380070c0e000c30f861d053602442d485a7075a0ee4621861f020a09bc2ea41058052013433586350c6e0984625827b17ce04e40f4918100a61e7c00f82d50d5605ec0bf80430db203cc60c810f03763024626847502090246303861f05360244111c7b50ba90246303829b000e024205dc30f12a102463198635189e314461e8c430b2608b44d9898f08520df44c040078c0e187c30e829b08520ecc2d38051042a313c6288c45187a0a34116800680a318cc31a80151f9d000e05d80af0c6e0a6c30e86231ede0bcc0d9847700320a6c30e8623017602bc31b8f6f05ea08542c782f305aa206c08d80b1017a000c02686630bee056c34e82230122009c11980510d661e6c11984a10b1e0d0431b881b009a198c31a85f709920f244a689e906f6070478b8e170b923c7c6ba87f2812318cc31a8c09183231246228fd3081202443718c430ece3f7462b469d80320a6c30e8623017602bc31b8f6f05ea085430f86070772169a23bc29b0c3a188c05d80af0c6e3dbc17982d51036046c0588003013a06cc6038c17184e3f4c013823302133bf43588056817718dc14d881b000601343118621021202ec208c1af02a5088e89f860a83f318d431b81f90446128c2548a7a844707e431b8df71f7507e631982231f7612945d081f91361088e3198635094612a48de42138c3a188c31b8c9880070a6c20885c10c6e000c084821304463dba109c10900321874311821308ee13641798637038206cc2e3c5c7235a25322e3c637191e325c4a64477821218743118621029e0bcc20fc1b90175088e30e862305e9077e5c185c31331000e08d80190c3e1874310860707760f042168429078a169c10a81090936000c63e8c0d18ea310c63c8c530b8e11dc111899880071874310849b0c3e169c31980a70c6a000c6278c09189631142e3847722fa22cc1be8b2a8007))) (q (q (ReplayFast.packedGroup 6 0x246402286e703d6092489f40458492085a008c5a5001a246409f85cb002218d43e984b9087a022c780902b1bde457c104806909de3e0429484e5042e0edc1d98fb501ca0ce40d781b70436155402280931d4a205c1a3813c812701344338093027a0b6c6ce85331b4104f642e8870812738d46978cd51c6238446cf840b050e1e9a026c04d19aa04a46cf404d827a32d2022cebd008a219c752813d199d011670d8e531d0a351c67d813704ce20e2008c5a5001a24642e5858b0022011400a8219022e0ac437340458b4a00341b78919027e172c2c580111bde11cc1e885e70bee43c40498753042e00640ee81f522720b34168807f0cda02f4078811b0982044402f815b049207140da81af03ae0a4430380f91e020f84022804d03ca394c74282671a8d07960f281fba18242420f2c1e50bc607e61838aee83cb0c1c1a288cb156e3a7c55c404d809a0794860834511960d1c86841e596124244257830715cd0136026912302571bcc2f18b95163a3cc4490404d86ba1d042f18ee51eda2e5a022c045025627741ae81e50e8201447728d391dce01320f2ccff19fa197c876412b947e28b42578a12808b01146878cdf19f633cc6898cc119520a1c20580470d4d024e1b790f1000d022e2d289190fa612e421e8f01041201a42778529076e0e5472084e505be06bc0db914880230044045408d980230145e04045808a01446ac8d571a8e34f469480a10119022e006836f0b4a246410b8117227e00540a64079866a31a2026c04d025601e405080971a4501e6022879d1a4a3474691808d1a3d013636d86e31dfa1c2c3b386b1049e022c04982871ff2108c72840118b4a003448c836f002206fc0da84850a523c042148fb7047e056c1e78391029a4092008c01100f201320f1ca0922b9063e435886e80f312842d2800d123201e408b8147a2c21b9a03cc23f001a12842d289190ea6005400c90250222056c03381d301ed0046006836f0b4a24640088f01085246dc7db823f028e0ed4260848b204a1b9c31182b921d605441fb8079067e19ba0a8c405008613fc0794147879e0e440a38219022e053687586e6828f0064105809f207603dc08881d302b5027e812806782220562008c00d0b4a246422286bd05be004414d86130772052c3a98015010209da008c5a5001a246422282df0d7a086c2fb808500ce184c1dc83bb0766052c3a980150032077472280f7028e046c0888155035e00440a68d3d1952350404f8d32829b05347458ddf030223620a6c14d19921efc67d414d812e01bc14c81811bc5052e08b81498cb212620a3ce45028a00466bb8cb31ae235e468d8097002105160a2814711b6031446a41478182030c4e5414590662014063882c80cf16940068919088a1af41b78607047e05143a98015000a019c8124145888a0b7c08b86e70cb2126426a90eb076a03cc021413f8d224632006c5a5001a0ec409cc3730bb10476303829b010601fc082c4ff07f903d66698ccb194233341128cd6819732e465f8cc3196e089464f40ab826e04a46cc406391060c3c424404d8c260eec124402581421eac082400d8b4a176431681ed0432001e08b86e6800b00740f6858b0741000e0018005001a001c5e340038c6e0a6c7b78003001a18dc14d881b009a00940a2806317ea02ac61b4025809a0a6c31b881b000618743118024809b013414d86371036000c006861d0c4605440a48bf51862301c1798c27078a0f0c0658c3b08f2051a026c29b0c6e206c001861d0c460ef408780258ab6055a001c00d000619a430e86230c6a18dc310829b22fe052c0a0814f0d9630dc7b782f3184e00940e08498801b18dc14d8cad0019009e1b08738801b071414d804d004e17040a9861d0c46013414d8005004e46cc2e082f302362f0c08e8bd7000603d4006829b0cd6341c08e8663021317b430540f5814618d431b8165032205ec5e28fd31ed61c040e881c10a6e2f6a013c109000618d431b8027053618dc7b7829b0212013408e861d0c460bcc0e286690b821b2c1de83c301ea07040a68e27027e04e20a6c6371c2e25320a3c1c1027104fe29b8c011822320423c80ca827308d43198637180631ec1638583129d03d631b8c49129a14dc07a404d82120034002829b009a04e48d9411d82120034002861f0c3a0a6c303811d0772169c10b83c502730b9c1ac8bd0823b04241dc860702120034002861f0c3a188c14d85a7042e170417986330c3a18840e084d5078a0efc5ee8bc317aa2f245ed8bd3046a160c23c89968213003430f861d053604742e081090c0e0eec2d38222821304e414d810882731874311863705362d640e286630cd2157c31b81c10b8d04760e2829b0b8204740ad411fa27e169400e83b0815702ac4a6400d801a047614d85c1021318dc0878f6e819b2d0c5d640ab8c6a18dc1b2811d0946430a031c6690cc606fc2ac404d8c6e052440d4027829e45fa006c29b042500160028007853606c408f4005800e013400186350c6e0a6c40d8f6f000a05940878152800b0a6c31b8f6f05aa206c08d80050466001c1378027009a09840bd807d00c600340a98191015607840668c17180e04247e940cd8466009c6d986ad0e0a07f40fd830f234902ae60d8c0b185202747ac400d823608cc013814300ae1aac3568f5d1e9e1c140558bfb1e9a) (ReplayFast.packedGroup 6 0xa661a082988ac3111435e455b89461c5209cc1390c5645e229bc3451ef914d62a985d88a6718b415e82bb1f29137e2b186490c35135621f83db034912ae0a48c8b022a1d5a249cf2f09231f1c245c7310ef63cd2244d19302f1121600a801901e1120e11f821488ef02d477744758c5e0b4221dc3ab0cb210f431a8395076e43ac30090731e72007a212d1930f85107e19c8fd4882f18dc87886308817130456f43fb9d423e7a1fbd0c115f10fd6284879909a50fbe2ec8d3b04f50fae5b78ba887c7147c16f43bd803a097a1d3c3db1aa90e962c8847c86e338142c18e2486cb16742c4436184b60cd413d43498d2a3baa102c8091cca3c0410243319fee0e142c642ff821e0ae474a42e98bda452a172c33921e20b3a171c39b1b350b1e2f684291f56199420242af85620384168429984960c82146c6670cda45c2143c2b120e50a16158913884db006c00b80ee84d3030c06288ec84cf099c48380c114e1099e06180c511d508962558225096612d45a54265915a223207ac0f51a8634d41318d3e844b12ac1128b74845f109c24e4225895612c45a84217842e22c444884a3113d085e10b90651111085e257888483fb189c31782f2809b3a9402641eb887a463a0e8c4bb0cfd072e278818b8c6e44ca0a8c38d2305052e2e18994828b069c0db805f02a504f612d85d882730f6c2ec412b81da0b3a093c07f08050476316862505e1041e09e834703b903d607a8e8104ce392a07ac26d04ca391a065c607053d02ae79c8214813307ac1728218811b112420f40498d0e18942e940218ece1b8a008c10f05e500362d2800d0762246409c400d801a07040d98011097a10b40244011801a07040de81b30756004417482e306a60d3c04f8021086218ac2418445089217641e88f010852023400f820b0132032c0fa82850836056c3368339076e02aa065cf0107a20d042d285e71e2e253440d802502b6055c3e383b701ee1dec0b38c5f053a273c06580f51c0614d472e40f58a7214cc70340cb8e62032c1348e0d0a7239f2065c22f04c6252c7fd896e8133007c10582e3013202f416881571035026600f820b0b4a0b8c2f3809903ea032c0ad881a81970d041db858d02ce3c5c4a680250f8e1dec62f89cf0ed611642f18b528133007c105809902b6055c1db80f7083619b419c80ab80fe101204cc285103502362148015072244fc031c05d079d015606588ba805b0c6445a402980c60c3418c8a6c804b19e431d867c804300340e081b900220b8c014814b07720ef41748021004900a627580f90b9619a467240258492184c89f86631e710086006801106a60d3c0e0814b0b4a0ed42c683b9077a0ba40de84d50756027c1718473037206cc1a085e7074608041488605004a00540098021227e086c14d805503fa15842e5802903ea041401680bd18ce01d4045c83b0bca21fa016c02d00ea214c18788b8805b319c01e81511e1600b404c8f6d0cf21f243c8859b061a2a8a021c5e3011500c672c8aa8805312842fb8031083615740e580bd007a00a4021808d0156205c065c92116ca2c7478d8b94815700b47b687310cf21f243c8859b162e2e3c48d8161055e0c8a046c08d005a02663b585e30bc227dc4fd87e313f1023640b835d0e8604ac045c5e11409010e02180758bc617844184043915621dc45d88a511163db445c887f055e10ec40083e71d3d00c6079804318ce01ac018808b1a8a00b403a86f31d3622aa045c85b061e230203acd45005a1bcc2f1818b105e058441b40558bee18dc335866920b603cc0468031828a178c6854025801a163417182e905aa06e40e081bd036600942ec86311e0218dc33586690006101414e807f043605ec82d80a70062015403a8bd717a62f245ed8bdd0b0614dc4554075813a016435586b10db21c0c08381d1182214dc6094055978e301c61a8c2f01421ea2018c031178e04a46034031826e04945e14025801a163416a81b9038206f40d985f70b9607b489f801f04360a6c08e80a7004900b63e387f30cf900a616a802580ea0ffc012802919a233146768cd9197a328c6818269024a05fc0168537006100a61f580f50196049443f85e310610096050808b07d600a401280550d561ad436c8767020e049c211408b814202ac02c86ab0d6a1b643b381071b321b3c6df40758132022c7118d4d004601d204cc3ff1a12340466e8d1119e20894653408b805201d47148dd51c0638cc04c8d2c80eb36cc04e86ab0d5a1b6435c81071b8636b46918d931b4e2ffc0bf826700e9004600681c1037a0044328808b013f10f48cd408b801a004434885a5042e1d4c0f681eb003200540de81b3013e18dc0fe808b047e056c0fa828581e20b42045c6130b4a022a13bc4b3096a2d5a11bc29b0dd9027e00685a5042e06f40d99025012713043f640118b4a0044303808b87760112008c00d03721d4c0f5801103da16942ec821700320054309823f06aa0cc4140866b066e022c07b81fd013d00463338fde801b169400689190022198c33386050126045c1b884931e721d4a11ac345160508ce58f834315e908b657783431639088e1a383451579084e1a38345157d07f624484830c6107964ee89ed068627d20eec8a30279024e2d2891906de024c0ee8753042e07ac02f82cd20490776373814d03d6017489f40938b4a)) (q (ReplayFast.packedGroup 6 0x11c250866d0a2f199c267c6a70aa903ce08080f285b30ebc3cd41eb817a44b20a3c16116aa031c54a4117952a3cc447a40f3808e128419c866d0cce03cc08b85211e1503ce19c833d0292011c1fc81eb068a051c4a282d90a06138c0798493092f058407942d9808e12843368667022d051e1fc8339067a052402381eb094219b433382d90a06045e2ac81170366051a16cc34505b2133c28b84b3092e23a2267ca9511ea21640e3840e85b30c3c1868891102a229c0b084351e3220ba0f5c659094210f43c887eb017a03bc05784990a060b64267830f061a22fc2ee8a5103d6220a267c345099e216428bc80703c2213a267c4e3092f071c4b7840f868a058479886f11dca1c8c30b42d985b23c2a07bc01b002e03da1fcc339066a040418f43f38226055c8b7803901ed0c7e6ed88fe851b438c67780ef21d60d9c3cd426782c210d478c8e4c83c3058424940478202011a0eec0c7160d060652088f7018e2ada0bfcfc311c905a6520830f1581040625f828c80df05fc0374047867a0ce425e80470fd60404333866d0f2203bc05781690a4615520b4c1b51331040635b866d0cce157c1d987eb0f2203bc05791291055011e291804681e7099c44380c7109d031628b80c5108d011e19c833d01e607744e584bd029211cc19a866d0cce25442aa8559036206cc0b485a500ca06046da87dd008e02b408083f304e20fe477e8eb51d0a394c75481e1081d060619a84bd03ba2544333866d0aaa0cf42ac81b103660ce40a489cb02d2169477b9161092e03cc338810705aa196417c84cf063e362c0c08d5907e6174a18fc14908e60cf433a8d8d1b9e06040548d371aba1b6c1f982711eb63b5c74c831f1a4d16968b084970ce237f46f48675020e37fc32c82f9099f169421685f482d319b43338559036203cc0b48d95024235a20b4c66d0cce15640d8849703661554079847302d2058413383451afd05a628b8d7f1aca133c0568169068e449228bc0c10186295a267cd8b099e361c2138f0083bb272c25e8531029211cc19e8339066a19b4333885b0a4625442aa8559036206cc8c6916103ba03044cc80f31ad235fc6b28d8b0a2e0c3c591451786860584690873f0a2d0776454887b02c237a437381dc8d6f10f435b485b8a46272c25e814906720cd4336866712a215640e281b1036646348b08ef7152e216c5318f1b02c229f46f48cef120d272e19e833909c5266621e8ef30d6d263e0e2911a92df0c6454a49558632212a3dec2a902c20c8c2698f0b0682140c3de49518cda199c79b4945928a429406180c114f525164488815018e2162483ca5514c523fe530830d10f1236e8408a9e91b30d1430bc617221923561a18e4c9167176c53541498a520522451c30f1cf5202e7928ab089c73514271831911e9138e1868d44884b467c4db43b5861e25120a4c1491016228c222866d01f206dc32c91210769052640584450cda138c45180f9036e1bf41b78149084a0ce40a682ef002a0ee41d782150d861af445948cb9532073447748b39166176c535830f168922ce59f8875861e29a2405c66d037203e2287c66d0cce143a062c87511fe03144054875818e030443a48a3914622be22285290d7922b622285271bc219440db849891470ce42128720910321fc2ed88808e4345cc390488d8f4e0742409c8af039a204a444c30b12f1215e1df83b30e9d1cae39582c8884b09cc21243b5893e12641da85888a1f149c6f086510a1d20de18c8856884b109419c84c1106d121e72d8aa4845b121c0db80f88447088c11644258a521092442ce2110bb0cbc4174425884a17742f084450cda0ce407c81b7029221744428e57154922160db81af092e0ce444283bb1955221619c86c31edd217619e866d01f206dc19c8e2d01e600e4424c1af02b5109619c8849084908ee2f7823a909312ec41bc5e1100b46c4402482f868a3dfa212c5e1088a19b419c866b08d201a4020842506d201a44178e61221615e43d3830f100920be5538319060e214c52687a70af2442a402c8b9061a2a9a3f9ce6f14b9122624484e88fdb20241d840b9817205e23f1c4370a2211f23e1c6410c762b6a3dfd0970c9a2be23d5cb6f17351e9e06980e3003d102e32a840a87af19147e2435b87ae0d6a367c4c70d9d10262048eca86531a44194412b867204aa3cec57123151e6e25d91868f3319c48544791887a444a206c445217d029620680a48ecb13f47a947618c6e40aa3acc63b17091d4640e90c489e713dc7e4416b89e605aa3a5c2bb201d17ee76985fa8e930bb410147418c4e379a39ec6951f591ce607281d08e2b0d4c34545eb886218ac2f54711817a3882382c3450ab51c0e2b185670e951c067fb82148ddf140c78146e986b20fd2372c3cf1fda0f32371c4311cd207f2370c43f0fe91b3e071839508d91aee0e784b10a791ae61c184688d67307c33046b189ee44c2357c65320320ae41a88eb68d5b1a5427b8fb08d4f06d42af4187818e061a0aac55f07820552351ce2b0d3b0bec1878af68cff37ec83a467da13e0384795461f8a56187c27384e30372189c347461f8cca012216fc52905bd02562f980948c37194c1a982f08c0310b426545c986720b4a2e3c3db034a11340788041007a32c22e0c4fb08d1167615482c8815702ac17a459b82c239322cac30b1279) (ReplayFast.packedGroup 6 0x194434385ef0672019c55885db018709cc55340c18bb62a9a023c0670016052419c86670caa011c54f8a950182140c2848ab30be61a1a060c33900ce0cd40238a610206052454a816100162a7c0e6833d0182030c079848b0f1614fc40d84191ae61b0c8dc8aa681e72a540b08a9f039a03cc53d826714a60ebc0e08df0818703045308a9502c22a7c0e680c303b603cc53d826714a6044c0fe840a81e719b40e88165017a294c08b832f11a9030e6e881bb1c39030653086550cce0d041a28ab30be61a22023c067066a011c86b8335008e030419c8165063d011e06080670292011c1868f7102ca229a023c1030016019c02380c101860aa419c816118ca221417d86f10e460c8c1a080f30cfe35cc6078aed028f176c35140f3887a19b4335874b014e0ce40c08f0a81870bec572816521010306023800b00ce05240818339066a0304079901f01862532079c0f3066a0ce40a4800b00ce040c02380c10616051c7b880c3134d051e154816118ca1bd437887290eda3c54391859d06460d040a38ed518c2430a0a3c4352082079c22d850707ce161401a836281e70cd419c81490016019c081804701820c2c17d8ac1018625e2060c31f0cce0c3445388b1112205846328435110a1bc478a87230f79011e0058067067a05240818339066a19b405e80c7018207740e6829901e625140a382a900ce0ce43368667008e430c0898d73041e0bbc5b1834106461cc43a185db06ba2da414887ee83bb2d740e888b082070ce419e8067020623d418584e311a6030e08980c282cb19b4335843d0e96029a081c339067a019c47a833d1ee6019e1878066818b20342f0881081671304089815722de0fcc02f8019089202cc205910081873ba420540a7887a074425d879b0f4e0d9c234406786320314005814906720cf40338473066a19b413080c303b6211c812884f10a219640b081cd1c421bd437886f90eda1c8c3a280f71096040c05380411be5040e336907a814f0b5413680ef21d6029c05780b105e6363c1a0810306ba0c8c19286db04fe0ab4385824e81870314005814906720cf403383350cda19ac33380c314b6296418381cd148219641468a57095e3c743b5878b069a44bc3538a628187031400581490672019c33683070186292c52481cd1e621bd43b680f71daa1f4c5458a430bc2293207bc4af1e39030e18b84c1018a002c0a48339067a019c336866b0cce0a34134843b01ee1bcc3b58f3114e2252c061805f08b245bc21881b50c1103de19c833d0cd619b414680f7022613043a1816503ba16341cb807121d6053400c90e322560d0488083b706ba0a4412441658cd619b419c833d051a031400581490cce0fe424b8165128e29d41fa85e1236e299224bc7b10f16044c546894b01862a3c8978fa30a062a447748608887713040e281cd22de017c4a64165886a03140b0800b06720cf4033866d1e621bd4378876d1e2a3c7422d81e709a612bc1f383d10a06299c201860908920592134c113062e1304896815704d2251c4a581c5095e058430b43f9851a044c26080f7008201c40a680190892070425543f594ea176c53c428d887a07446f986cf07060a343d390eb03da41ca062c00b06720cf433688ed018a12d4257880711d237cc183817f08761e6a062c339067a39e419e83391c7a0ce419e84e3018a052419e833911d6002c47680670226130402f916f07ea23a478e876f0ed61ee43c5853d0a82140c20c86090d863ba44798ebb11e10fd60da83f0818b0ce419e800b11da07140e788070127044c049406780160cf419c80bd061e0a6403383f5018a138c18b912d11890fd605e813504d212bc1fc884a818b019c0058339061e02f40628131039a09a61fa8850818b019c14c814906720cf418780c5017a0c5c134849702c21552134c3170632019c0a48339061e02f4134884f0aab44b44a543f5a25a2532134c31900ce196414c833900160c3c19e86670aaa09a4425843507ea3f9c30c86a78a061c5230cd0411cee44ba2aac0670532002c0a48339067a0c3c05e83350cce02e430c85548ceb0d140f04619a25a185e18b894d1e3e10d41fa8957036646322aac4c11bad02e605c81b904a509a6539826910a1030e54684af14e1019e14c8339067a0c3c18380bd148a2394061884509820ce47b7805f00cd1486875801f0af233ba1fcd12d1e3d0a6633680bd20f507763358ff7194a15a487241818cce17cc69882992331031633680bd018a074419a83391bb5031619c8335061e0cf447380c5060e060405e912d128505a628481e0808f40940e88ed480170cf419c800b008e0c1c05e87eb02022512023c00b07f2199c3368047094214840a4833d067205a417d8ab3152a23d40b08f7b0e6a1cdc37c87cd022e263c37b4169860e002a079ca6103ba240a005c33901e60cd419e8149008e05a4333866d0942148433f83450016140c30b830f11f62b840b08555105d185e52488e503c2294a005c6670cda12842ac81c5001602f43f5861702fe031c76a4617817a1fac5298a4509660404422400b868a185c52488e514a60584798863b0de23b9478a87230cf20c8c00585e70c32092c26b83d10bad185e2fd817f02c2217479845218ca2148434581b30fb116963c0877f0e6e1f2c30b45558e6a1cdc3bf87cd1e8a134a079c0f3085a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d845bd8b9110bb058442e4943841e0912491cb9f0b8a16e44d58b9d041e195c837890785623e6a47fc79d11ef3bb48cb48ed923a171446648eb861e2a8a3d6c4771fe11ade05880f089230d2c791850902c2124225bc4b70d6d157e34a842b09ee157a28dc7ad0a3606dc19146a189fe1a82474c4f903b240da126c33b0499201e2f788068ef3141421b8778909f14944014807909e201a473c25b1f412396072855c8e870ce43a1468f867245aa0d6c64f0be61a3a0d5c4fd035a06aa467c33d00fa436a462c33b01d6440a454c485059d22262f7869105ee096c31686251dfe06ec34347298c6e1ca2443c5771ead221621984a52099187e2b18800874f17bc1ed861e83e317bc1ed81f1074d21ee2f786910d1a1a1c31381b909c919be31b833b0cdd218605e855c90bb141430c485b8c5a0ad442cc25f2299215e1e88808909717bc42583288d430cf403e90bb03560f4480d45b18ae216c2283c161179e1a8472643638a0e0d8a428c20f0f39213e0f891051ccd201e6aa8807229901262f786910092174c0e086250651212e0e08686904320847808094873b15ac1ed85d904ba212c225839d0b19212e0ba9178908f070435e484584b63ff409e46c1866e1b02417c5530c6112c628e84b0905717cc8a5480d89e219ba403c57707bd1fce2548f028933149c24c41ad835e06b23f7c3870b81035607380d48fd701f427f871d0fb306bc0d547c3842242723dec9b70626253a3c8ccc3026e368a3b6c129024a335a3a1c743059d13d627a91308e1b13bc3864745866e35f23a1c62f08dd1cfe19e807d04f91cd6075833b220638e2399cd6d0c561af2381c5650e051cb62528220846308c4673472986660d22391ce670bb104fe1a9813e8e2b13fc20243f594fe0fd4546406580ca3d9a26ec4dd22091be62ed86f88e1705841d446f98bc22d12210c30712550a5e149829714790f9631f87c280e7101c1f284211f1201ca112cdcb1d19085e11282168de31bc4183830313391bc64af831715b11b6e32b86c28da71e9c23646c385620bca226c6310897113422546a78816111c764444b8896007a344c68915da0c5c4b24689860e185e18189b68b6f2bdc1a18b208b670dd488b459d894a12bc4ca45558366055a29fcaf70a7b0c0c4e042e18e5a0b8214ac9c1052a24f228cc4611df112c63498ddd03661562256c30f106d125e45f830d1561122e5b98ba7170e128c5b444519dbe090221dcb9f16f614345d9441d8af209642ea44138252048465741339ac204cc65d4409866a096c13c43f9894a42d20cfc667053a1832015c409033e00aa1facaa10a222a021f9cfff17450fa62bb85790f4d0f9e1f388d30b6a233a1f3c5b70b86248a1cbc03923290d9e0b9852901f100ee01d83a08647111424c42ad9466176c51e429985320ab443784a510c50ab625384b315b10a664308acb095a2b42148cbbb177a16cc5da428d836a1a2a054c0a91fea3f4a145c1b7034509fe4b1896b095e2572136c4f7085607aa134c691229d093e314862d0b5107ae2008faf07f907760a88b3f0bca28ca0a8c5e30bc2280a0a4c5e30bc227fa077c33d0672199c47a8149120a03bc19e8925067a054419e81490a9a24120a4c33d0bc205220c4c66d0cce132421686d30d95061e12c8579223d059612c81f282a3176c48f4067857a3f32023c4c702a10096263841280170cf4033800b004a24942ed85dd123e24141c78046804b019c19e800b004a0526139891e804b0cf4033800b004a199c2f0890501df46dc7b440478bb6163448f400b8016019c19e8149004a0ce419a866d0cd6199c0238b15171a0584186901f116219641468b5d207a031c07787330e6a1db437c877f08b614640f3837b07d201ac1e88403167503be0b08f7f105e0d041ac8ba90d163cc4281904f0de1011e0338149004a011c7ec814900ce011c0778273172503be0338149008e199c2f08b33236e176c5cc4047808e0584077806706720cd40b28b010bc209cc3f9416580ce0cd433391b70a9a2c842ed8b1a81df011c0b0802500ce0cd44444047804a0c3419a8339067a05240338025039a03bc06381870dea1db43788f150e460bec0b28341008e0fdc0c48f1d20821f5425085031f6623020c4cb11110a2e6a023c667066a0ce419e814900ce00940e680ef018e061c37a876d0de23c5439182fb008e05962288f7f063e2c445608f1d208212842818fb3020706cc05940ef80ce05240128339066a040c0778b55160e058418688911daa05947bf87350df207ac63241818c86142433d4165866a019c333834121f246345b540ef8206019c012866d01de2a2c3e982fb022f2d9c57640ef8cd619b419c833d051a19640128067151641ec6f9839501de42f408a88570d860c345284103867a0ce4336866b0206206c1468f6e8207019c19c90c281e707242588f1a808f0d048c6402580ce0ce43368335067a052400580f302062ac4023866714c223d454f81cd152a058454a8a9f022e122c3a1878b0f8e0d7429f8291083218442f385ef004a2aca08bc341068a04fc559410394c223d454a8161153e0734081878b0a7e106420e8a6d0fa629ec21a81890bb601ac1458aa68207298447a8a9502c22a7c0e686f30ef6045c82080bd20f629ea079c3390016140c333806702922a5454f85091566) (ReplayFast.packedGroup 6 0x195c0df86c280e3047c0e0802d0bda148c016819f00e2303c4a586571292052c411411f805a067c038852305ee19f408f85ed0be119f63de82f68be3084432b85a70ae619f208fc211075a047c33e42f7805a148c0cf80710d4e17c44a5865705ee208e4a68f1721d2228c78f850d0ae217b42d383a30b023c323aad1410f8d009e1eb8c2b0866088421c847d08fe03fc3aa80268d4f0bdc0a5c14b09b6170c8418b5689b72624254898a8893043c177414b9f4e1294257814a85ef10b4264882280e30ebc08984c11be2102c3a784490b5a070410886eb036a1a9c02d8ba50796036c038419f8a460bdc0cf8657038206fc17942f78562206a0cfc95112ee132c291819f1052260c10882f709b6047c47644db856218dc32b802d0b4e13841d682cf217a0e5c00f8041079d0bde2cf88ec833f148c32b802d085220a431b82b10ae239942f68809191a081431887c309b6067c2268eed06720b3c3e282f6931f0a7430649838f7a20a217bc03d04f9067e15c82f702ea0d3c0cf832c92ef00b42f683af1d7218ac6704951805a17b44a84239802e08e24a5c63b129525464a4802c929718fc5bf85c3133d23b61e68f8b00c12346315857308d61b6e07686da91430e6c2358469070e1e9a1cdc4fb08823b8c3d3839b08e120de2ba862b0ae61e9c235467d850a067c33e48298a46206a2afc73d036a157a306c6650c191c6e0de815a8a4700b428bc657041e323221dc43b16ee12d4450443b895241fa1f8c0db21d500b6016852283fb12e402f83f1036a45ba029c3af0226102c6f881c103f900b601685c30b7e014c21d851700a60ebc6f8830f03821bac38d4523805a16fc2da88288a2f00b42da85bf1052014c01685bf0a2e170c21d451780a600b42df85c31336148c187871b0b7e170c32b851705fe25da28bc5bf0b863cb446882b10bc2260c27b8555138627741088517134a1d2628886748a2f109c27b84c906b6145c33e4179816205e204cc20b0132007c1c187490795148e01685b50b7e148c414c30f15560a143fec5e3146d1f8e48c83c88a4700b42e185bf0a4610ec01685bf0a460c3c49188368a47148c01685c30b7e45944d7899b0fc62644187871b01ca011c2f089828fc700b42e185bf039a0c3c38d87e313863c9c2ad80bd068a1c1c4bb47e3861e1c6c32b89510c330d4400481b70d8517162f189d68a4700b42e185bf00a6234401685c30b7e263c21dc3191051014e8b28923005a16fc256402d887600b429180530b76273c18dc4bd00be075c8b740538a4600b421d8053116e1d7418d45238b72252c21d802d00a617143ae89ba80a70ebc2918df0805b014c01689ce8407144431f8ee50ee635bc2c887e2805b18642dd80530876132402f802d0ca60c3c2439003056217f47b182028bfb017c4a382af0bfa1ff400f420384060f2a016c02d00a624745bd8bb311da2e44288867513322c62476c43b0c3216ec02f84c911da27a417689ed83ae056a4f4d0330b7523b6029843b0c3216ec02f84c9061e121c80182b1055e251c22685770aa617f43fec0d10ff918660298619139d1b6e06c801e8c33014c8b2861880a7014c2dc894a80a7171436d89bb10a2014a427c31910211b6e029843b0b8a45942aa84f70bba25fa2aac4c90d26213a258c4ed09610b9e276851f0ab1014e2e28053132e45940f0c3191131014e2e2802d00a626ec21d84c913d2197c2e289b903c226344d08657061e1c6c15886db01ca0bc4173855483c317144d0851111da1294187871b05621b6c1a083a903c2177c0af8973011224e236dc9a10a2210dc36d80fb036e353c004834512e50bc6288843705e20bd41a080fb1a9d27a621d84c909da0c3c38d89e9042227b417381b9036607040ad84e500b6112a4f6c10f0db527a615889dd8cae043c17a49cb87061e9a240c3a301f61202029d165124646c2016c053005a273c79685f8805b16e401685b91e5a23aa029c9cb00a618624e5c5c500a626ec4c7cf2d131d257634984f90992213a029c923236210ec0ec84c900be014a21dc95d139610ec79689cf863222da18dc31b13691976158865c939725742fc49bb863220924aec43b0d7e25723aec5710eb925764ae898e92df0c3c541443b92de10ec4ccc30f05022a924cac30f11dd25be21d896f0502263e187871a92df0a044aec5b911d6083c81991b08bfb017c15785fc9247083c3dec657120d186618b89b48bfb251c085801e8bf30c3c552443b8cbe248c21d85c50bfa26ec47689730ae225744dc85f9132e1ef431b82b119ca33bc4d0898d02c2142430c47bd875e1ef441282d91be206d4059495d93762546187871b050a23fa2fec923087625442dc85fd23620ac401689578cae19761078f9a8bfb16e402f865d0ae217f447584c10dd6250e0d9916e8cbb017c32e863705620abc4a18947044a17f232ec5b90cba197c475875d061e232c52e8aa915060d1428687128ebb083c82145fd8b722ebc5bc85f98bfa17e43ae49518b7221444a5c30f15460a144a2c5df145d135627d84d48e5710cc063872b08b110ee491891d1632197432f830f06320c5c0e68aa5116e26d402f82af128e25145d9834502d21c4c5c885030876112c304494580be251c15782b10c6e247458c8653128a154c08583530d85251e1058244928b18c47718225089a)) (q (ReplayFast.packedGroup 6 0x24843800907ea1b541fa867d01f24214004802703c246c415c83a4804f07842868433004e213c8d882b1067641343c687c90d7614dc43b4027839a0c642ad800f868a21da004c3f501f24214007800916ca009c796908a804f0fd45bf82b9124207341878aa90e0e0ccc1428885017a1bd43c6818d214215041028b9508321b0a004c00f07ea03e4842867d0c7a009c5a680091e5a41a2004c50d1212073489787130f160c3c1a086f314ea0024383815f0e21009e15c80bb0cfa18f41fa80271e5a0c3c541805f086602a41a091470e8a057c3748a8e804f0ae408d867d0c7a0fd416a830f069e14341d288ef225e1e2c3c687890ed61dd47728026869f0fd4541833320aa2db41a78c92874b10cc286863d0e0e0ccc05e88850e2e1f243b483d70ee60e92007c3f501f24214016800f061e2c745b28b7f15520a14796892107aa21745ca43d5946a17943828b40801f0fd433e80f9061e18f4007823514ea2d34796850d0ae62422007c0bb0cfa18f41fa800f1e5a2974541834500be02a628684331a9e1bfc3de8712801f046c33e863d07ea0b5437e83d51e7a1c2421a8739068a003c33a84930f8e243c3b58d4f0dfe088401980a88e732c2c48082030f1244ba384cb0f12260d142b943d581760a14157867d0c7a0fd4384834500be251c22587390dfe0f542ad87bd817a03ec6b14739868a243c50b81cd0e26140c35e85e516511c2614283f5005a27bc2f28afd0e0b10a436146fd94ba2a0c46587048d8713c41ed81ea81f31b0c07c83f5050246c236ac31911151b0e17880f987ea02ec07c827703be1a9e45584af111503e61fa80bb01f2077c83640f98cfa0fd435390870c7a00b418780f906321afc42940f986320c3c43b885310220d140e681690e26229428184450c6e0ac467286590d861b9c19186fd077206e436a85cb1d2603e2361c2b1036e3ea416646a783be02ea33ec3f500e219f458b830f05022a8a33ec3f500e22ebc31d8b9d06320d1445a867d0cbe23ac1588f2d01ca246c16781cd0cda1c4c39c90148cfb0fd40388baf173a0c6445a83450c762d7c8be830f15463cb448d81cd02d21c4c2ad8b8f0a0637e45bc459f861e40221fac3f50b6a01c41879009050a11b618c85e310790fd623683f50b6a01c41878281155d0fd632f80710b6a0fd42cf45bd88520e34366459f861e167a1fac46d01760bc402f83f51e5a16f426380df0bfb043c0ac45bd8b6a01c42f8830f0b7a29da1fac46d00e20bc415c85b507ea1b742f8850d061e23c489785e30f26239c4ea45f1861e2a121fac5b500e20fd42de830f050229da2dec50d0b7a1da43b58ee51fc10fd62da8071061e0fd2178c65905fd026604c82f088db11b42da8071061e2abc14285e3147511b632f830f0c7602ec02f81df0b6a01c42368f2d1536297c54285370a1a1f1c3e4876b0eea16f453b84c701be1fd40ae81b30dc516f62c0822088db16d4038846d0b3f2a6c14285e3144d11b631d85b5017601c4236852314be2a1447883450a1a15ce0e687128a47131c07285fd07063542236c5b500e20fd423688f1050a178c46f446d8a1a18ec2da81cd225e1c4c3c58581068a1dac3968b0487eb2a1414285e314310f9e6e081b71091077e02f84c122de058e0d981b51f6502ee0388163050202ea0b1c07102c617c4038867d02c700b40b1818907e9012e0d9804a82c701c43538163005a01c40ef85ef0a45077e18b807103be058c2f3897313660d143b187cb0f1e0d14038846d0cbe02ec79688cd225e05a4281859f1bf226820efc63b02c6179c03885b50b8625d41a286790f961e3c2da80710b860d144d6865f01763cb41f3912f02d2140c0ef8df91345058e0168949005a058c27083f580e2106c05d416380e21a9c1fa83530ae502ee05d88eb0b7a058a05dc5b50b8602ea2b9c3f500e2148c31d802d08520d0420c865f0ae611b438485030b3e37c426083bb12850fd603883f50d4f17c433ec5b50b860c6441345f1863217c22cfc1df08da14342cf41df935a14340ef43f5821e01c41fa82ee8ae716d42e185e11301148e291857288db11b44d545f1904a16f445a459f932e16f45bc457587e62e2a2b9c9b90b7a2eba291c5b50b8626fa0efc5b503bd11b62de8b9c85bf111416f43f5842a1ed42bc85d4862710fc27780b1891202c427442f99dc618c217bc66d1ce908164908a3500da2d02095d1210b4d047e44a831307e901c6095811f056201c42918657005a15c40cf8e650bda0814307838d058e09bc14e412b805a17b4095419f8c6a10fc318414b8db608447cd412b823e0ac40388657033e084409583b9077e169c31585730db6052c237412b805a195c038811f033e084415885230256169c2b988d10db6052e33682ce8257195c0cf821105620eb41d9859f0db6052c238812b131d067e2d485ab0c5615d42b986db033d047e016807110520bdc2f684c70cae043c0d982f90c16199441b811f0f8611b217cc4c70cae056c0ab83bb00b6034c6de85a685ef00b42f680711052131c32b802d05ee084417c860b0cca20dc08f846d8b4e0eb40a542f98cae0be42b885a685f320a4038810f05ee084426383ad07761e9c0ac42f78cae16a4127862b05f21b3c0858dbc833f38bc1d9846c829718d477190fe823f0e541e7803908e101c608f80710382) (ReplayFast.packedGroup 6 0x3ddc51f4511913e229c28888c0924314bc76d46b9a1e21ae248dc4fb0805219611f884c8b270f6442745918b26338c2c88cea90c7218c438851110c921560508058846317d42ea42278aa6175210ec231043a337c1138e488463398c1188e3e8f2301041fa46838d06196a2c9c59310a91db63b68790922b006c00b80f092273d44169490f80820b4a484cb87173214445de49018c5a0de20e4c8c11752072449348f1923e2c6c5768267172500be017888b91160b4a477c91d02c22e423a6c74d1b7a43fa476c4272131239e18b896285cb0ce417248df8dea0b42468cabd0bc22ad2462c0e5008d22d627691308933111432884988f8710cc28a43899e3a364405e87c286cb10a436642e585ca038406883650712213a172c2cf05ca18b481f42e5859e0b943168e5e915312ec21e85c0914b058446a47398e7229bc2548a72913b017c89e42a185421cfa1c5c38b21e122660b3910921b10e6640b8e3685ef12e4102c6290d7a0eac87841e18c6e078205bc119037e45d405b81b105ee0b3a0c9c193040a0e6208ed0cb1fee16341cf811c90a718bc42947eb867a1faa3dfc63f0f7d21162548f068a3b18a428e449d8856127228cc33510890dae1b5851884771a4411d435b89e20d6a2e3c4f10b8d001600a80048b87170c88e488f85624402106c20d048920467aa8811039e2452445c0411ea122162ed855e90ff03ac462908e8a3b18bc28e917690d701041d042f98c9e0be2414c8171c3d095e414825690bf0c6442f441787020e4420b42f99b7a0be242ec6db05a5214e15a86db05c643c2427d0f1059921261838298907b0c1c3834829872a0e0c36d8ee31ba5209e1068823853e090a3e1c37b0d411ef6844908c8f272ecc2da8bb88f130e0407344b3856e0e121fcc3f9169e12cc44e47078f121c1c5664789895e12a45654745898e1b3239cc4af094a2a02397c9091856243a36fc4b90dbd1ae636d82ce8b530d540ed81c2849f18bc3148d2b049d0ece2d58e2f0b520ecc855446b898e11ac26386b90f4d084e2da82128aeb3cf42ba4711837a1a2a384c52d1fc91c1e2528ad48e0b0f341e783ad074105d60ba86bb09ce18bc88746bb82ea13a2119c4290d75084e1098232808b011412347018e0e1bf606883308adf18f42b7456d801215b237ac62d056a0adc7ca426584ca16d413b46e9898242c2370c009060e0c6443540c588521f4c27d838d018a3e1a2e1c307061e293a2b6c689001216d42e1856c8d4f0cc415b916284ef09dc35346d7872a0e0c87846d58caa0ebc25c843d2159102e18388708223044420546c386fa200235ec62f2159039e19d81f505a6039c87846bb87020eb41e4469381ca131c36b467d8446178c0f24675856a22a2320c01700fd16f626382088b3b0c3c4e34573867243d22b7c63f0c822b5a2b6c30712cd01a618980688abf0c1c686451d8a3a06e46ee4523897610f427d87ef111913f61838ac689b713b42444493863221a2045c693011511b61a980108887097c20fc3df20090fd685e80f087e718b405543d59dc611a2004c27300110e962f28a6a869f428c5ad84b5111d05060a08740840b15b42b786da81331894316862b0c6602ac0de80988407167426d41fd861e25520f0c33b21b9052614e87a0823b1b6c20f40bb842a0bba04cc56f042a0472038c62d0c4a1c0417a402d8a1a44ba004c02d00121a54038808b8ca60d4c292868a80e300b4004807118c6026435f91b080e30264016800901763f8c0388149031a078418c808a83c309b41ed908723621ca418c8811113222943a4887682930c64004802d01763f8c04c831b097a157c0454099805a002405d8fe300e2052404c818d885a13240aecfd71fda1b320a4c0bb005a00247f184bd0abe05220acc05f0982074c8b740f9885213ec7c3838d236e031648c9016813316d42364009801200b4036c65306a60ca2007c5ef12a500261fa800f20da0fd400780090176148c8374027898e01a44e58208801f0fd4007908707ea003c00480bb0a46422a007c00907ea009c04c800f004e002433e83f500da422415c802d06322264408850d225e1e243c98203018a22941ed8f86818b21fc06285e511ce20ea007c027001219f431e83f500da0784007884f01330c3c3978ed0801f12a428681cd0e260c64007406d804e00241fa806d09fa41ec07591b080db002401383f503b6197c42781cd061e3b4414284b90fa60c6441d887f00da021469740278cbe002407c80df00e202ec01382b903fa1b7431a83f512de0c3c263805f20421fd43708159072a189c2218099151d03e605d802700120ae40fe86dd07ea00b407c84a912dd03e636e896f0a1a0c3c47784c70b7a44bc53487930bca239c4e94027801219f431e83f5004e063432f80df1e5a02ec07c850d061e2974263805f068a05740e28712831b197c01380bb001219f431e83f501f214341878523119629741a2871281f302ec18785231505009e00481fd017500261fa800920da0fd40048205004e19f41fa800916ae03e45b88fa7174600b41878a99050a1c1c51280bd18561da42f282030319009e1fa8009004e0816796906e804f0fd40048b13174602ec016805f01f224541878a99050a0abc4a38a25004e19d42f2818d97161c1459b40278a060fcc5c5844b0d7a179459b400987ea))) (q (q (ReplayFast.packedGroup 6 0x17b416f87350376140c1e885e7036a068c05e8063020e081c205406393fe084c10380630086023c5ca420790520772041c08303f3032c1e282488107008c07383690e6a020c26541b1965e17845bf4083894218a401180e706d21cd41ba80170b960f442f38473093e0b7c0d885cf01060a2c05e858903f20b84083886710e2081a0fcc6290b620a7c0fc82e110ce13b4103c891114e081c46042e186320c144c4414f8c8e0b840a741f986aa03d40f2802b9d823ac4755802b1a95053e33c8677202214247738ae480470a04011406389b617842f189f68047053c2b98063091a07e4011884f070223b2011c14f1f3a018c02f814f22720ad40118e9682230dbc387402380c6053c89c916b0b9207e4264848d056a0d1c248817900be0adc317826106aa046c31b821b0e0a02042a38023022201bc32f8a2f1212266a037cdeb1c3e33fc0378d4a83f3053c031889d00c612340a781f9109e44e41c0862d0c5e164c1bc83ad0e1d07e60a78f9d03f10c86027845083f3018c246814f109e172405e916b227218b4152862f0d2e062c28083dd0e1e017c2ec824b0ba6179c1d68379085e26041bd86e9094213f411183210f8e07e459f83e58bba2ec20fcc22307ca19e40fc43218e621dac190845d160513f64fc85db0bc213f433a44db94161794592444b8aee43ca1a3c84f0896006c26d419d856a3a5a04bcb09068a0d1c55b402380be163c10d8d4719f6025c011884f075a0f2c7579109033a3ad21d7c29f186508ce31290f2829f0ebc03182d3059a038415a814f00be146c12282190a9608cc84f454b859a0ad402f824504920864316858b05a603843828607134a427a28dc0630d4e0b3431686290c5e0b4c070851a829f0b3415a806305a603840a7854b140209122a5c6a70c5a18a4317851b92ee18dc2c98722875f45ac031420593862172031c28100c5072e4aa883f0bb620ea031c1cb040a018c2e485731fc6222c489803d045e0ebc44044ed9462272a1d7c1cb040a018c44585c9122600f4117805d122a44e47f18637075e45d4276804d0a8e0f3a276c1cb00c6172489c8fe3040a222c48a891300ba00f411783af22ea0d5428d84ed13d1146e2a8854b031513b60e580630b923f8c102888b122600f4117857309210ebe3168629097a1af41d7870f0a360f7a031c2050396210c21686950c6e1b44084834909da018c32d886c90e320a4205486d8c6e0b4c16689151df218b41ef872280c710b425e888b00c6244a3c9ca51060e21b21fcc5df07f10a463c9829090870814166862d1116162448982d3007a072c41cc22f12ed20462f188111156263c45d48339066210a41ac9d512ed205e1aa81db102e365c70482dd10e1102e20588c0906720cc41c86ff106920a63708f3e8b5316a429485030bc623c21a7c25f1cc909de13b85db069d19d65b48ba7170e1bfc5de4583860a2bda156c8970559072e10282d3059a19d444589130c5a00f402e85831fd609140e58218892327e411141cb85020d5434b8a2d020e12441e583cf075e10bc10b81cb1129124608386970b120d5425084cb075e3ae41e485e7085e062c27889cb045620a443c886f118222c424888a6945b076c51683cb009a0ebc8ba4a2d8d2e162414084a109960ebc1e4842f031613c418c89750bb628b2414ca3103b63cfc4144a318b7e157a517c5dd0bb62cfa516c81112a1160e02e862d0b120a041aa81db0492091410c8a2722ea132c0268107042e394c7548e1b1d8a160c4084a27875e3ae4504c0cb0791281618c81fa8427088c10981fa93ff0d5433e89ba88c7154c2f690a684af45d44ff4205859a0ad4317825705020b3423182d301da081436b8209a2ea08244ffc1790a5e16a24fecf3b12ed118e16682b505a6130c23189fd13fe0a6c7cc86db07b23e1a4ffc697031527f614082d308c60b3415a80ed18da27f44ff8a019dda399410c49ff859a0ad414086370486097c7b0822693fb0b4c26184630e3f18dc38f48b7853e0922436c86d0bb621a2440c8810bba178445b49f98bb617845638b4706962bfa4faccfb026e386a4f4c9e9026e049465d49e99b2e04a466749d5856643c41de89ac939f1f4411549cb91720c1c43449c78dc207724e1c01b09de0f7424449bf86320c1447d48958a5e225476149bb9b72049470f488391721784441431387ba0c4a478c8f116c503ce2ef85db107627bc5058a1f144a03cc46e48fd91fa25524d7c83f11c227c45078a2901e628824d6c62d132243c235cc63709721ae41028886934b0eb47e347938f2616e42df8bae93473e445ca49a184be08c226dc3dd09b5266e5b48af7124a2e641338b20902b205428888a710de22441338878933312f4102499187b217624c7c5750e25262657c8ad115c2081c57247ab8c4e0eb41bc87ab078d260e5b08f1d17212606217870492ef25dc2ef85dd0bb627f24bbc9771462179459e49778bc2178c5004975924a2da45cc8b21117e03cc5d348978bbe178c5d847ab87b210ba1f5cb6f07d61eac2828b8888f3373471b8ecf1db23b6c23c8125112d258e21783c692ab177c2f188b691fb177c2f1891d173e2c645b080f3172121c656188fd15c621c478d8ad2892b127c0a1849492a3247c5c98b1b1e362d8a4a5c569013116c62f685b0928f38dc0928dcc921f243c1b486b89287) (ReplayFast.packedGroup 6 0x19b4202825f138e053a099c0830d3619b425083c509c210142f3821906ce081c40b4129802e00ac33685a1002e0cec0768339005603641658109066619b431b8df30252068433686670c160f1409941a19be604cc22f8462826737cc1044129849209142a98edf0bb2089c48c8a088213005c0158129002e0424015833906760ccc242834e82530ce4199834f056a0b42084c0170cce19b41998339005615c42f68e6502123bb41d941258bc6176c514402b8056005c19c83ae8057005c333866d025200ac099803787860f04267402b824a005c199835506720cec1398083005600dc3c981db0426068434d89f48427078c13b8896806f00ac139812502520f0c01b84ca828b0f0c74b402b802e0cec09282cb0672051400b8129024a084c139802b0ae20ce4168862f0c52105c4bb402b8ae20ccc19d86370596010448a84850f5a0e8426582170055084e19c833304e619f2092c129002e0ce41c6839312ed04860908131024a3582090cd6b0242365a0a2c2d1090a05120d0cd7f024226fc6da81b70fb904a600b83391dea04a419d81a10d3620e20d0c01702670ce445b41298252068409940f391fa03cc4d74037802e0ccc19d83390982020c1aa866d0f2600dc116831901e625d2099c01706720ccc09941a3939e1f444df41a1802e0cec0d081a300be121419c81290289068609481a103ab005474b41a18346005c094833906760ccc0ea80d10bea068411341d5890a3a5a0d1c1a3002e04a419983390cda11a431585f503a9068e00b82cb02523bd41998339067619b431b81a30426132c32d805f01a2038412b801d0af218c43878ef907b60ec481642578aa62682115c0f100ba3a5a109c4c1090a3a5c34d83c5080a25da0eac29f0baa3bb412141a3859618dc25c80ed01b2117c32d882e8307060c1154129802e04a477a833905a222dc02e88348253005c165833906760ccc33686370ae2209c0d181b1116e017c0ed829f00ba1eb410b8128836303b41ea41a3802e0ce41658571104e0ccc31b81a30362017402f87ad099506c62b8863704920914513825f099617542ec80d101c2168c1bb801e8347005c19c882706760ccc26386d50db60c4c12b413382660b420d0ceed03230a7c120418b873e0e2a099c62d056a2682096c1b7037e3702088c47508dd041e5768305117103ae42f8ac8812f176c2f188e080570d540ed91750b8e386c6da81251129008e0908db0802f008c015863721ba0a0400b406f928e04b409d8da2806f104c0994017804607d401190d30dea008c037862d01ce005c1ee870e802f008c015806f0c5a039c075824d05a602f415b803702220a2c1af801706aa086c42481070bce089c76f80970dc2068204bd0350426025a083c849020e084c4148290828b0a7c0d14107a06a433404b88290f6206c43b58c2b212a2b4a037c28100dd03ae1c083d9084e0412037c02300de07d204bc661012e1ec2037c02b004613e403780dd03b20512037c02301ce0b4c1d6884d004603ac170802b04e6075403785d1020e04a414c8305060e2942094c3551d39041e011802b1f8e213403785d104e604a41e182370b9e1bb44bb406f85c218bc15b802300563f1c0ea811906aa05ec31b824903160f2c02683cd06d2041c06583e304c2150c3e7826f00dd062e170862f056e008c01581d504e604641aa84f902f604a41848261031615141f181c303220d1c083806f80de14441838862868f0d541a389e8861309cc4bb42e1804607d401bc02301ce00dc0154129802e18dc4ea83d90a92436201bc017133100ae140802301ce00dc015801b802e006c00e822704be44e414d89a5034500ae01b8daf00560dcc01180370252174a11bc62f120106867638eb11caa0f4c735414f93763a1c11187e7106100ae01b85770ba60da44b1802306d2163401b814f0e6a1a5c1ee801d094208dc13085c921a63a5c05e84cb03160f1423981a100560a2e51786f9176100ae3708355219a1ec404b802a846f0da42c689768447352c76083ed1d55025e3b58223012e178478e8afb068a2cd20a7c3690e6a15dc31b89a51d721b141bb84cb0f5500de01180e7004600dc094801d06e61d4c0a78ecd21e5053e01b8373075a0442094c36f01cd00de01180370252053c2d786030f1204120ccc0e7032f15dc0cac3bd1321053e011803709fe1c7a094c023006e0f64073406f99fa35243cf8db7025233f201bc02321a600dc037829b046e17b48ab406f804601bc43f8037227218bc31490ad042e17241aa814f032a09f40cb8e9c832b21942fa414f885e0f3201bc0370c6e0b3431786290c5a1c8a037c355006e179c011821b01ce007400d82e104c244e42e4862f054a18b4126837909960e141e18245049244f41008697081a0a2c0c5826f032a06641a3806f06120db40a780fb13d222021b6ca2f15ed053e0a7830511810c2651884ed0612124a037c06f026f33fc09b8e1e868f088c44281fa85c3008c12684cb088e00dc00e82e106da43ca170c57706f100de01190d3006e008c2e782370b92173c34b828b84f606840c54037804600dc0fa4083940a041a01bc02301ce007401b8083019610bc2f681a38432090a041c02301ce0da41e340378046039c1b48735099607e401b40638196092201bc0830046039c0df84a106d21bd44bb83c9006e)) (q (ReplayFast.packedGroup 6 0x4c03680238046004c00085ef0c6e0a0442d82d103ea0b34336812101da036411385530ba600cc4a98136824312142f7803312a60482092c5ef0d221c22090c80702421894225813722990486403811587be08ca011c013000217bc011801d056a15e416685d30cda00cc4a983de806714ac43d4023850200042f7802305a20384068825f044d008e3168858802704a4090812900661284009855d083619b401181b081e70c4c36d401382520ac44ab80128077075c1734013850204a4019814503961284158855d03ea121409280f3002603c401d89768027004c05a811521ce12aa092c129056207d40a2812512ed072e1fc90ae8323154c112414582520abc0a2855d01a2154c4d0820b00be06420c7c44d04163e6a0a2c145006604a4158841b03ea063c0e3c08b01e5063e32984a10962143c10b4145825205141578653056218dc2ae80d1038e0a1c105818e838f194c0d0c553031e18c400e8ef8831f154c00f837721e50516329805f055e0ac431b855d01a2154c226820b032104ee2a98cee80ff01fc00f412f8986133a090c20b104501fe1c3837700fe246a019c03312ee048427d813a824300cc0728120806704a40198f2d0241049e31e863f0632226a092c2b10b8e0b42019c03302430c640e540b98ac61662019c2810065025e19986ae806704a41588957012e04a41578009024225dc0d080b90eb219843d8803309ee0492090c097025200240e387590cc21ec43b581ce812f04a44288129055e0024097812112ee068427b81250f62025a092c9770ed61dec0a281270bbe2d845c888ef0249049e5058a1f11ba36440b0837b03ce0f4409341458ef61dac2ed85e3028a283c510812583ce36441e8837b024d04860948009034200cc04bccf7012e25145d540978bb61ff2019c97707c21ec43dc86f30ed61dec3c78097031e00cc5b08b9111de260c48e8d9103fe079c05e837b00d60f44795866d080500ce2ef8a0b143e237421a8d911e3a058489784d700660d8a04bc7b90f1e1ec43bd876b0de6049404b85db0bc604840a28a0f144215040ff81e71b22106403583d106f60ffa097c129001204bc0e7876f0f7233dc330863f1432177c5c041cf825207540f185df16c2073c5bd41e38252282c0e78a1683ab176c2f18a0f1436073e4308c2a81730abc1588637050e02e410582250aa618ac0688fcc838f1bac22281c10c11051604b85db0bc60584510412f855e0ac431b850f110e213a094c12f028a04a20d1c1a3060e2bac2dc8ae8834716fc2da830715e106860d085db0bc627c2066c8d5019a3b820d0c9ef0bbe2c620cfc5270ca222b424c86650e21067618388d0831f2e7c2ef8a248307157c0a2c5db025d04ee1c68110826f097c00e83de826b13bc25c88ac8267194411d880682630c1c43488f9159e44ec56e412f93ce177c78941298bc60a0a090c097039a0492084c5ed0ae24112075c5e10bc627ea066c24b02be04e205bc1c7039e245a04dcb410bca28d2048c553033d0216214838d22b5020e2ba8a150bc227ea02bc5030bce1cca022c5e3142500f62f18a0c8077010401e822e806b1a6c1e1822e80574144195402387061b6a00bcb21124a2bdc45f8b690a0e2e62002c8b916c62e4c58d913b123d000600b866d00560ce419d8005085213840f58023006a0e441c089d507b6173c015801709c2000402f86930c6e020c12280d1001a3f5c260844f08c5001601580170002017c011804506721a4c02f80831d2e091406880e11dbe001411380cb001a0f22011c0170056000402f8339066608341a740018002008c46f803b07220e0487882d08077015c011801706720ccc042803b003a0da4225408580020424041c19d05a1015e00080230dae0b42011c1090056005c19c833b0cda008c01ac429080a1a6c0ea807e804700ac77a80010212005c19c833b066619b404280230a160d5433e81db138e3b146c08d4b1c3e04d40c14023802e0cec199835506720424000802b1dea00d433e80850436128402b87a1085a12f405b8083079201742e882d1012243c411b83dd019a026c0118d7a819b063c183881481370d5409081c50dc2033471d89508123088c7358db905ba03aa041c919076200741b990f280af19f41aa86370586076c02b83c505a218bc3148e67138e360470f8223012204c44184057899611cc33e89c703b60d547558d811c3e33fc09b8033025e015c6f586ab036e1b648838db8806b000400b866d0221000613980170676000402083390cce01fc084833306aa19b401a84850d6e03c40a28e97015e00dc12f81db0106068c10b81e3012209942d440918fce3a1a01ac017067600040208339005601fc084833306aa19b4232838d0b42076c04180350782271c039ce1f1a963b14760813b0a7221f44074035802e0424000802b08ca091474b82491dbe07b404883cd001a1382000c017021200ac199835506720cec33686370b1a04a424281330a621e844a4842d1d2e142c7a085d104be017425e849d0d6e196c1fa85cb000219f44e38eab1caa3b046a58e87006a026c3f380728267005c19d8129090a2454015810906660ce474b805d1b8a1adc09980f0829f204441941339d2e163434d81db06aa020c09982170996068a099c69b0cda04cc0a7842907761d3c879836707bd053e1aa808303b6) (ReplayFast.packedGroup 6 0x3b7c00b86510b92010c15a8637122a0e5c12240878a5a1252021c2b5008501d600b863702660c2200bc017010e0a1489c82b500e90236348884a810f005c00386a703b901765be8b630e2e2e8201ccb1b06862bb200bc0870562005c15a82b7011a08aa00bc08d010e0adc1588119056a18b4314862f000e18dc2e480170a3a1c8c1ee801f04e6017401c40178b92021c15a825f0126216c04682b1000e005a049c58d083e0da48024017800a176c00b408d810e0ad4317808d040a13bc16586d702210236043808d059609cc0418f9d000e0a2a041c007010502360038087056a172412f81dd2196107a043c0072272020e13981dc80e70f7c2ec400596fa22e400284a716c5018e155873709bd014614d8268809b158c21986c28083160c45f40178b6e42cc00b403d872a1c3201cc1db042e220c2658dd8803717942ef8b44800f18dc0038261050a0ce4000801b105635cc2f9864f0ae244dc20e82cd0b9200e41f086b11b5e35b442980e721e20e5c03d804101c2076c82284cb042e45d40268051007a16fc40983708073001c19c82cd0c5e0a14000801b0be6208429581ad19f206e433284e48037001c1428339059a0ad403a800706720b3415a862d0c52172400d82850c6e01cc0318e9700720e5c4d68f5107b20e1c137891a80e7001c02ac33900fa42dc12c805501aa0f641c090ba80ab13fc3ec8da480a338dc68a8dcd1ab6048c028403d826221da00dc007050a0004140803d01ce01542f7801a80c7001c14282431dbe1bb202ac03d21a6018a01ec00700aa0a6c0038339059a18a43178285000200f4039852d0bfd01ce00382850b9200f419c82cd056a01bc0038339059a0ad42e482850002010e07686b8807b001c14283390b921a7c13d824b017a0b3431482a50c5e0a04139800100e6018c07080e5109e20f401e81a3008500f61ee803c808715bc33087b10e621dac3bd819d064e020c364804301ee058448540838bba176c8ce8b370e5e4514598406384e6018a039c00706720b3415a828500e601d602f8e9680e718dc00382850672000427a82cd0b920ad4037c91300723a5a031c319110101560038285067209f419086ec808b08f48a985d880872e7c2f08b38807b02c429586650d1606e427540138c6e062c813400784e6004c00391370a2e000201bc1b3012500ce250821708520572011c2b10dd6044c0c780d10119001e0098023028a001c01987d3006b0ac40fa841b0aba18dc01e8429090a196433680430b9608943c88fee8067001c011841b0cce0ac40fa801301f2001c0a28023083619b433382b103ea0a042ae80330026002431b8485006a241c31290f3123210a41228f411b8a101417783c3006e06cc0e0821708f100d63338035007a172c21480438cda3d04200403d8852138201ac9150b8e3be4242825f001243cc2ea86311232179c1768429006a3edc11f86e4806b08042e384850eb202f425084cb006a072c1bd86610f6e1e1c3d8876b08ba010c0e28045105208d405c803c808b011402a40438d5a1db42818dbb1125001e011855d0562010c00380ed01b204ea003c023008619640a2841b056207d4140855d0026121448a825f120e018c03780730c56121412f800703820034670407387be175a037c761231243ca031c66d088a048400340438046106c33682810aba0ac403180ed01b2154c021806f00e601d400e81b080eb3e6c31390f3221211a41e2824480e7082c7768ee321e6442411381f908d101be2ae841b0cda0ac40fa8281087e270c36d820b0169010e011855d00c603640768033028a154c15881f5010e106c33686670502004c00480af003a082c7cd8627016a032c2f380830b42076c02187bd0876026c03982eb00de01d204dc0eb0bc212d404d40cb87be174a05ac121025a0bba057c0230aba018c06c80ed0066154c20d86670cda0ac40fa828100123b8c00f90f304be0c4c1b4822708d2020e2f384a1025e010e0218dbb0aea178c041409b868a21ca021c0430135018e0a28023083619b415881f5050215740098485122a097c43580af0072091405a80630baa175c1ef862b024244840db81bf09c902d633383b1039502be011855d05020ac40fa8145090a097c48a8087083619b433380bd0066004c004863701e202bc05a811507be180487985d72242032c1a081b3038203d42ac8a07128e20ca08ac0af122a12140e7811505e9073e48a886b090a199c270831d039502d6011855d056207d40a280f1015e02d4140848504be021c20d866d0066004c0048e41039e07542ea81212241075630081b50a06179c06580f5140e147c6dd8398839f008c20d866d0aba0ac40fa814501e2390405781cf03820bba0e7c0230aba0ac40fa8145083624541d8886b090a199c00981cb8792120c30941458046106c2ae82b103ea0a0400982af01a2063c0a281918aa6064410581f3085219b427085cf03d5065621481ea8323154c0ca801e831f0abc1588637050e082c0c84145850218dc0098023056215740fa841b0cda0abc07280d1028a063c00e820b0af2072c0d8c3df0362174a0e5c86b03961fb480041cb90d63c04800418f8502008c2ae82af01a2097c113801f0a6a0da41b7818e8363032c121418fa002032c61941458aa6063c31380b107ba007c1058449024306e40e084e48067)))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c736822081af18ac1f940cb84ba035a05bc0b7074a275a05bc5dd0bbe272205ac21113b902662f085e3125d025e49c85e512fd024e18b892a8123075c40181bf02a901fe18b8824802709641f74005800a1afc00940458c7e1aca020c297052900be34d8f6522dd004e00280130562021a009c013012e0012009c041000a04fc0028285000a0104009850f0835004e0028041005e0ac431b88870026071c06c80ed0a41004e02080050ca618dc00980b4808300143298619008a00bc0008041090a026489b8214808300bc00282b10c6e02440178637000a194c07680010132085400e8f3908be0102022c005050a011447b8092808b00141428005012600bc03f848505620004151825f0116132c0228fc11f7d02d62b587910b19024e017807f090a00040494099800a194c483407f800a0a1431b8005056200bc03f80918472194c0a5407f812201fc01789fd01da1104020c4610081024601780050562024439d84611949024601780ed01b2001432982b1012200bc31b80050562194c04c863106d6162204cc099000901fe002802f01da0364158863708be01fc22a82f880ff0014017845f016a25dc32980ed01b20ac431b861b1e7201fa05ac0050c6e0ac4329802f08be18c404cc0010131024e002865300c30ac4026c2151f35011610b81db043a13440228e051c22098c70a40459e8e2062020ccdb00020182017c55d0009006e06880e1003d0016140801b21a60012015cb15160e128c586401b80360494015401b800200bc00d853e80730c0c579401b803600bc000854d0bb602da00dc02f003628ba017c00112d20c5c017401b8ae6006a017c001003615cc18385db12c9006e000802f0a7e00bc000801a805f00044b483170002177c21040138ad6004c2c6402b805600042b885f30baa46043ce402b80560ce40008637008200e445a8045074e09cc0658093022e00bc155804d0d1100ce0198b3a809b0c0c4de899d132601540268984808b01140158573016a2bb4062c5db15ed02d600086170bb614f2022c001005615cc0624039808200ac02280b50ae600e4065c02b016a15cc00080c58d12018e2ed8968808b031402280410002018c05ac0b50195018e03180b6818b011431b802b06721ac406580b5060e03142f085db158d031657585dd158902d6314808c808b18dc01583390d6215ac02282590b1a12cc89c4041819618bc15b82b500560ce402084ef01e6122448787428083032c152802b023a18dc19c84f5000202d40178041012602dc0628ad915c22bcc47d8437228a158c78740c5860600bc4b580c5134d032e89c802a818b26f44ce88d30ac61de2020c041136102de4db830315d902d601580b50c6e0ce427a8001060e239c18b856f12c2231c4af8967039a12a428285b51e0502d6015811d012b0004344402f805e2b643248af2805f192c3268b82805700bc015885b012902c60b089a6806b24641e3402f8dea00ae015803503e20004017802b006a07740f883170d1201be18385e112b500d601782ad025200be01a854d0002001c2a6806e805702c40008637005e00aa058c09501620b4405a80d101c218dc0b781a0816b0b440588485122a153422140b185a20004072818503064312057c31720ed026e2f189ea812b04a4156409392f20c0c560408f93d61794564408389462b42037c9690bbe17744ef401b8bbe006a02ac203136226742518992806b17bc01a915080830c0c57240359fee097a019c4a3165900be34885ef08520a74308402b8bde201c011c625229a04dc2e9401ba22224f2003c01b1406177451e40058002431440e800185020014011800700020ac410789dc800f001489b8023000e00ac19c8d73091a0a2c2c98094805723fc0024023800a008c491800080470014327865d000e001489b804104e602ba00bc25b005500161408005002e01540cc4005805e0004002806f01060a1400b8023006900160498017010600bc00082850562106c00280d101c20642002c06f010609cc0178001083619b404980bd050a005c00385c7000a076c26580330a5e0fac71a81c906b202dc3cc814e800b001405e81950a160f4425085e31286288c0478a10812700bc2ae800080df00bc000828500de020e0178001050a020a043c65308d900be017800f002d01be0628016805f005c003863701060a1419c91390b920a9405e86b1005e021c03782e5091a213c1ad80930bb62edc5b48af71732026c2b1864b1ee9024e58d891f17262e84049832f18c901be04186370672005c358802f010e44e415a85c9050a01ba017c01706720a14003802f05ca2314246884f06b600e601c80638bb6018a01ccb9316fa00e42828ba0805f0a1400b8007008200bc057c5db020d00be19c8193005d018e5db8b8716422da45d88af7013610cc031409b924a2c842db8af70b362e6201cc03911e1024e58d8aed114a2e4a041c007055a153400b40758c5a397c87840178502005c19d80750836000203ac01700ea014442d81f480eb001c139828a802f0a0400b403b8cce132401d4017802e00041428082808739cc5da40178c6e005c03a82852272172431682b50086067c09a8651098224541cb8e96810f172489c80ed05ed010e03a91390c5e172419c80170ca2010c070884f0756021a021c075050a0ce489c862d008a) (ReplayFast.packedGroup 6 0x68401ad1650043008401a800b097e02ec63184d90692025205dc0d9006a03fc04a87d3020602ea06cc021063600d606c8021006a045e34a84c9034213cc0da873c81b300847f1803480ef01f421381a90376433a01ac07700420024264811709ee109c0d380eb0aaa036401a83fc81e317040a0847080ef00840ba84c900be109c37240218012008400580771e4203c44a681a11e3e01f42578159027e3c5c6638515086201f40bd811b04c213042149023230a0edc0b3415980ee03c407fc2a1034103c6010815900ed02ee12990d50576085203bc02100ee02ce2608163016501de3e98094804301dc2fb818f129a43a4254800901e219843dc878f0f5e1dcc77287b10ed6046c16a81a107c202ec78f87170866060c78b83d70a1a45ec7828f0308720114051802101fd060e00781a0817700240c7894d21d212a40788661034201dc3d787731dca01b405d4077831e00240d08183067a01f403b81ab81be04720c1c00901e2063c4a690e90952068433087b90f1e1ec43b581ab030502ee78b83d71efa14342f38341083a36bc37187a705c6007c08580ba8357063c0d081a7898e0e340238f3b02461e9c313862f19b610747e082f306a617d20c7c89d03560cf40d3817d01e20024330811700fa176c0c741ab913a069c0be80f1001219843d887b90ed61e3c0c18116834f069c0aad05d02a9069e079809480970d043af850300950696317862d21d60eb41c083d906f101ee03d8391045d029631d863f062e267a010c021084501de05290e9129a3c7c31f87c30cc1016e03b80db00b640a20d1c0ed001243a44a68f1f0c7e10cc33087b10f721dac3c78183067a01f428a41a18bc204620cec30f1ce106661a984488323176c256418f861e2a7454387c314f1062e3b587270f2a161c75982c508a61e920c1c17d0bb60c3c5438a9d11e629e411081cd06f6150485084191e122a4a0bec30f0e7105d6000811682ab0cf402f9021098e1fd41ca83830c5618bc86f820b03e609043c1815482e73b8c23540f389f60e3426384690c5618bc079839a82db0c3c8174117861e045a0aac0df035504161ec8381020904e62b885ed03a60cdc27f8138828f1f8c0824139827205540a3415d87b20e042bb905882ab05b406781a6828f36bc2ea825d003d04e606d9060814b080c188873880df0f6c0ba40638af601bc03185bf014a00042b6815512d10296031865f0b6a16fc03789411c161a8c2e1800f101217b433f83d107b63a2476983fb014a3b54057c429027102962c0904a80c70c1c0318093000a02940a38063012600144a0806f0d2246da052c063012600140ae409392da000433f406987b601a2031c307015e02941408001103a018c0b985e30d1e024a0b9c173062e43844ac875e80c70294000806300de0294000881d09ee18dc0c486d0814b0c1c03780af02fa0fec0528ed30a12060c25487d3026d060e31d80f79e060d643af40a5815e3b4c0be83fb0a12250410d8ed5095e3a3c663875f07a203dc1a082610a3202920bec3071282176c2f186a31fc6167207bc7b90f1e1ec43bd876b0bc603da0b2c1610fa902be0578165050225020b2c00100de02bc09d8164815f02bc0be800100c505f60a380af80de05f40c18941103a0ce434788af015e1bc48b680bd05a5060e183806f000205f401f83fb0436098405284d51da902962578cc70f721eec3c78747061e05fc52087e10fbe07341a285411e7e02941ae417d860e059400085e3012505ce18b827e82cb0c1c0aec5e30b39015e79f80570ebd05562f6842909c2000431b824f0599051627d84c7114104e61c68744824b0cd412d8da906c2049403d82bf058240e201fc42b0d2a13dc1ed81451e12100401f8271027205cc29a414589e20f6c4068621034904f62ed85c482770f6c09e85190c56211a07bc8d713ca27844f184af01ee1f540be834c82670f6c136409584e6051404a813300023722099c273028a025443a412fa2da263204ac15502ba0254004813b028a09cc099830f150604bc5548a99119618fc32985ef0d2212a43778686826718ec1878a831532232c099415d8bca0514139830f062e04bc4e98fe3129d02561398145012a41aa03fc31900fd04ee09d8155828a000413983170d12106c19c809682770514139830f02aa04ec2f289d282770c3c1398145062e04ec4a741558bba2a920a7c20b20e5052e005833e8133026440d4145828a01bc2f08001029623942ae80bd000a00240a78317130e25ec8b6897c829f051403785e10002052c20d83390502196437582870226130477681c11be23bdc1918f010bb1052e18c8317103d05162f08029076a09cc0a28c3305360c3c2f189c8828b0c3c097409985b2026209dc00b1f3904d631a843f0e96009a037c317026a01ba09bc30f060e291a09ac0010bc21c82099c50d0fe504c61808706825f045c09741158bc60452097caa50bba29a2096c001111d04a623987be824b15dc4c8412388821fba054c645015101c62b48070823b13fc4674119876a3e5a08bc5e1116504562f089c881570f7c09e407984b601e204cc635087a1964089879b0d9e02ac1d590ea812f026404b4111861e40c206cc37b01b1041e07d804481f310f425d86d281e7082c0b240f18c7e18f42f840ed862e080a075cf1f094a43a206ccf1f21d2)) (q (ReplayFast.packedGroup 6 0x1cc4864824b1cca26f42b187a5086610dc4c989a701be05aa009c0ff00f200440108f691e2e253400985e10232029c87d88af061625e44c989a7039a031c284840e814f0c2c4bc8993068a371a009c021017203fc78b894d0bc2046427d811f115e052c0e888a9014e0fa4009411f802200847b490fb061614343228979020607341a287c70e261dec250914500d2269a08ac8af034103fe00880ff2125040e29b897881ff008400885e30b2903a600891b9004200442ed8f248173008440d40a582ce43641bd83d12095025e37f83591e4d0136242804c80f30ae403c405382c22a5201ec2bb030d00d6074803c804300440108035023e00047f185e3014900d600880210246014c01a80ff0572025c1a88659002215ec05c409780023c2c04b812711b6178c2f080a50052022412a813b02be0d0480981811f0a1f5207fc02100220004095857b01fe194c1a880b981720ca415640ff8572004400080211e16178401485e3014a022412a813b02be0d041d49012806b0044010803500021784014800f022900d600880210246014c07f8001024e3c2c321831f012e236c08a80350852040c80985090bc6029414d860f0bce19dc3e3877b0faa3a440b083d121b2138a081c15d088a13c4784917902420e440db814c81ff00040938f0b063e025c2b188db0256085c265850d0bc200a42ed8497085203fc1bd8f090a5e160476d40ff886603fc22b82a90ed23b9404a40538206000401080528207047c081800f006b000401080348207004400080210256048c08f88db1e1617840148f8708520e3426a83d11232404c1e38edd09421dfc3bd87cb020504ae544830d113d049e45e830d1559048e28b811f8042000400881158bb6125a052c841061a276204bd09b11210086010808189920292010c1df0102227404080210ca6017c04b842912a6066404382ff1dda00341e48381072243aa010c081113a0082078c75507ad008600880210bc628aa010c01100420204000811500be047c09180f12125048e02f837b012e10a40a3900112320ffc32083b081e303c42b185e3143a28fc25180a901fe0d641628f26823f145c04041158022178c508410f84421da43b58ee502071e2c13540f18bc628e2076d0bb07b20fc408e40d98f161f1c13540818042020400080ec8103008407880d922ca017c00085db06f600445588ba716d22edc5c3848b0ac610cc324808102062ef42c280b916420aa4352872b0f2e1c94492877d059201f405e8cb10d422e62081c50d015216042c2835903161e12040c011010103fe2198649100103662ed8021000200448b28bb701b203b602580e3810a02ca06cc56300222da45d38ab10af6122c5c384330c9208843b4876f0d4a2c8415c82ad0f4602e412a82c519ea2ef2069c05f0d9a1ba443540bb953e380453d402180421314052c05f021e27b2040c57b055900860108011014a02ec05e80e301a6131c079805f01da03fc14d80d90102009c087815b038a06cc0da868d08120fac2f0890516922ccc2078b0081ff029407980f180221be2076c04b0eae1e6a075c1ef047902ee263805f0bf902e615c835104a9029604b84c700be0e343e9812322ca336a04bc01102a102565598a9f151214dc530402182aa008202bcab315120ea454a40218af6004482e81dc8023008402b800100220c6418b85e31031015e0108011061e0c642f1882c8043008404a841b0202004404a8021062e1bac1a08f2d000a00042bd802d0012178c04b8931127e24dc2578057050202e204ac011014a077c01040858226196489684c1019e036c00f84770756126a025c2bb029d00b63e98f21012900860428f2d0096004405d80210bb6178c0028001062e24fc499893b11861ca4099892d0e9224d2010c0211e5a00140008011001203b433087b90f1e178c18b893f126624dc01688c281770214462804a817324fc49b88c3126a24b47de8168810b021400880a5861e178c18b8928810b012c008830f010a003c09e4085814a0044042818d017102161878085002200240be819d0f5e1ee4772878f0bc627444ed826b1399029618780110cae083c646813c810b012c00880a50176131c0428429071a3ee205dc01101730c3c09e40a5a0ba012e008804b000215ec18b80968097004418781148043001400080a480230a14008804b0042004440d875d00220444004859f017607f42f084af005233dc3db8787032218f4008881b00120a6c214860f0bce02e4100824281b3082c12140bb80220084029c7d30069008600880210097206c7f181908043004401086571036083c646819080430044004816d103615ec01084cb0bc200a40c8829b236e10a475186910c1e3c2c2f3835710510086008859f001205b467b87af1dca049c40d8021053600d48db84290d22183c78585e70cee135408f40358bc200a2010c1910023004402980208023004401a804b004244dc78b90e900122534254850d1b761d7c2f3834101b202ec78f40d9801218fc33087af0ee6195c2199143008a0e8c07d812a817704d4263892080970364008c0350042132405d84f7084e01ec2aa8f1701e203ac0d280090cae012c00840f1871a05cc1e7821101e1036601a800921d218fc4a684a90cc21ebc3b980210176068c27d84c71e7620dc218839b04221d0424085ac8177) (ReplayFast.packedGroup 6 0xa8c01285bb006200bc07a4009802635cc0038011000200240138005007602f40728033007900260048d73002500260038005000e0a1400380290076039405e80130562000400882a3001200840168fbe8043001c068801301c236f4108841b00360ccc2d98020805300a40034013800e1afc009402d9f8208a2009c03b000e00b437e8013056200040b7804c802700041c98012805b00dc0038005005a000401d80bd007a00a4019c189083500264db8009006500f6008803d062e2ed45be8b63012e2e8201ec997135626e404b898c807715740034037800e001401482b100021b7407282cf222a199c3368037098a02441bf4037802200c401b8317123e2ed45be804317420a4c7be81cd0eb500de4cb89ab119a26e44db8973136614340e684a9068a0252016c02d050a001a016c007002200040168317055900ce4cb89b9025e26da018c939062e28ca012c55d0002001415886370286009417a87b5046100b649c85df136900a60008011004f01fc4db83151171009631280d6800f001c012881b0662042c038858a804b001c00888a3000e00442124015804a009c21f801501d5001e139800700520a6c0088c33100900a61398029005a004418d8804805b09cc0148011005a201402584c1225a10bc069879b07561e9a016c029002220140258085002200a4402804b0a4602ca014c27300520044003889d100900a61398011090e00a4008828b0bba21d2014c029000e00448b2802d00f6121c019803711da0dec1c68381011643ac03b803100760024834872d094a39b201dcaa7123e2d8c063843308b61da47728e4306820954021402d8052015c82e8011000e0f848b28037005a00c401e81d300b61c74067801f010e0e04076402d802200cc324802d090e17a43e387c90f6600ec004817d0cc100ee3b58649154e1fec3fc8b6300ba128c219803a80af001c0149165002203cc0198037005a192402b8009132a05f4834866108661ec43dc86a90ed61e3c063822111960dec2a090a108323c240554057954e247c5b1854f018e073425184190e2e1dc43b586fb0f163a6c850806b17260f6c6c24041886601042868106806f23ac5d6403392de2df2016d06f174100a613980111009001e003802d005202c42f283b48053004401680070a9a228a003c0290102001a014c02d006600a401680110a9a46c2019c30f20f900b60038033029200b2019c273000e004455380811e91001e0088007006e228c01980b0806f001c0088089084a00ce2a68056805b02242ef880a800f0044003802d0066044483781130a6600dc3734033805a001c008811120de14cc0438007005a00448378111030a419c0be91a3001206743d8876b0662042c02f8067185500b6016806d0066001c00885f90bbe3ca2016c2730059019e2f580bd0822019a020c63b0a1a45b46b38f02806700cc2a680b680670c3c003402d800e00448d88033009600b407140338022422c31d8009061e2a0c254850d01ed001e0088007174228ac2c6838f0bca2cea003c273000e004455381df1e91001e00389d900222a9c2c6838f0bca29b2003c03300da001a019c041030a16341bd838f015e00cc2f28b48806716341bd838f015e17945938b2d0066043a057ca3f143a2844251810e805317940144041800e145c008800716fa2ed45198f490c8a1fe43fd8bad03ba17940578b63094610cc0204007855a16341c7800681630c5c87b40ab861e2a3a053c4f107b6122204cc5cd0b9e43ca04ac6430e2502262ca89d880f315ac6b6404181b2025c3b5803b817e032416282210e061e92009c94b0b1100460098285002601e400882b10c6e0a042ae82af01a202d43a68dbd003e0dd44ee80219dda1762008c0790026157420d833905023cb40448021002215ec04c803b0cda05e404a85bb00820a8c10f8de511a602c44bc4099802601e4157855d01a2106c3368089000a00843da82270bea02560eb86ca80f3004c14280788113004c1428011002601e479680050502239404486eb038237e42f188e3145628fc50889f30206288a044c01300f20044472855d017a00142f18a2b147e287404b8a1080f3008400880790bc624f203cc5e3062a2102009c021002603a408b80b880ef0cf426484f903b201da02bc5e50231004e074806d002603fc01080e90172004403c80950572015c15c82e904b6022488081710155015e044825502be05c41a08056812b0084008801300f202e404a80ff01d2029c46440958022004c0108f1700f203fc4a680b9012a1f1c3e5876b0f1e1784536807d03562a242868a7b017614ec110841906f61c5203cc0211e2e004400980ff017223d403c82b905e22534544825b04aa3e841a087cd1ef901e60088021129a004c78b807914c223d404c8a7b0206045454a4103868a14240b281610b4902660088021129a004c78b809900f329841a288f5039a2a2404a86450a1a156c3e3871314f61dec2f084a1228a29b40348a94802703a4036801300423c5c07f80e90172004403c82b905d2096c044825502be05c41a08fd9075243ec88080ab803a15e485b80aa80f3004c01080ff01d202e403c81a1014f0cf403e84ff20ae044c37390d505760af40768215023a202406d910880f303fc009833d00423c5c4a680e90172004487d8645061625e408182a90f8e))) (q (q (ReplayFast.packedGroup 6 0xf942f7914d0ba63b7c1e889191d5a032405f805f00320a240264087967e1414153905f10021c640cd408580ea00ec3288fe90c9e00e4021863900962cec042856304e62e82042c2a710020dec1be858d174100ee3128fdb010a19447f480750c9e00e402186530c721894043800f174e2bdc5c38bb117320a9c2b1850520be418c0cd877d0ede1ddc00983d11f261c5c23f85d302be393c07d868103a600ea043c085001e2da2042c5db00ea18947ed808680eb001403a805702de030203ac00501860014849805180a20092021c0750ca200140218653026101d632880050086194c04282fb00e9021632880050086194c7d2404d8b220132041c339005101ee2b58177226901d60418ad880e70004019401980321a62030c34b0556191c219850d1efa128c03d400d86060c2c18b800c809f013c0028080809f01840278a9680c3001c00089a906062b8a027c007208d01366748d050b2e345a022c6471c25010602680a50f16155a01dc68303850066003803b00320c3c18b87e100021f5a01dc307003100b601d83db0c061fda00cc01905f61f9400080610fb5006600387e88023004400285e10112003c0294011803201140198079095e00b4042801300be013c1bd837d01120044020802f098201961b280538bb6015a008c00700c6011400c8033009e0df4044837b005a004c02f8079095e02142f185b50b7e004402b87f1058e04e4017807d03ca02a2027c045003200cc03c84af010a013c2da85bf0022015c084810f005d013e022802d0026017c0038019006601e4257808500c6331c02087b1005e1dac6c882df01010116003806321a6004a00cc00700c60934003806300263c84042811b00f200bc00c87f50952331c3dc878f0f5e1dcc3d8877b203a14343af828f0c7610c421f8075008a11f404084151f262114032834c8033001c03185b50b7e004400c8056803f00c40438aa6803b014c5304015802610f400a9169003e007414d8028803b005436f87d30b7a007400583e901f2416402785cf04e9013e00a801f0c1a37ca00ec01d009d007e00a85bd09721f4c21e801f009e1b4a00fc015096e12e43e983ab12c500563e98383002a13bc0278467087a1b3c25c801f021a055c1c1843d0d9e1f4c00a84ef009e007c0868467036a027c0d79126809f15e404a401587063c8425c87d3001618d483d809707d2223412c841d00e63d8400a8279009e469c24783e6812f41ec1c184b90fa60fa44468259012e067c039409787063c843e9800b0c6a096420e8073002a19542fa409584b201ca049d09702522e22048c1b3051901960518064811f001c0bf40618616018202dc05b03e1022e003867e8113001c8b94087800e3982042c0070125020600385fa80ff2704003896880f71f043e3857f228101363b5877b009901e600383fa80ef015c161800100c2270203ac04505b61d7a038c007157601d452d807700e101d6000800700e901de0008a5b05f62aea03acabb060625c2038c2fd12e101be02f801280db13dc28940698992004a033c0070e410186181800c80bb27cc1a28a3e80b713c402d866700dd016e1ed84f10276016c360819480b7188427886ba80b318dc01440178c8a10cc3ff400d80b2001c4378a53002e2bb402d80070ae6001457c833315820cec47d81fb13d617945648193001a2b44570810302c22b941d4810115b1016e003805910de294c00b8aed0e020b342b9805b032e01d202dc0070ae6023a00bc00714a6016443785e313d60ce402d8ac10566005a02dc007018a001c5b38007000a016c47d833915f218dc3478ad100ba0d24572405d800e040c00d405b81ba04740038b6680b3046c009401b801a2b82009c01b0025015e00386a2809b10d41c4404b800e2b3417d830314e600044c540358c7a00d2021c739017500ee1ed8d6d0c5600ec8bc403d886213a47f4403b89fe464a01cc0070b8600e400089bc8073001c01c4037800e1a2201ac64b0c862be200dc001003500ce0038ed48063001c835402f800e04dc7418a88805b001c4a04029800e3dba013c09d00b1009600380051edd0086050809d1c31006e00387508033001c00d80010bda20247328021003204e400940198ae2009400c85a6804b0dbc7808035019500862f688091cca008401285ab076e0912012c39503d23bb43b2829b077e183a010c0012042004a00dc24d1281006631387f500250026004857516fd004e00390248023001c2e1400d801a0e740138aec801b004c0128ae500362bdc00883a715f20f6c0138aed00f2401404c800d0032008405340278136004e00d8af700220e9c57c88fb004a2b941ed880915e604ec45783f715b2073428680950ab612840348ad0802305ec00d8af700260042012c01b15ee00fc008c01113d5006e2a6801a804310fc2228ad115b2143425183d701e21f2c1bd878f0aae3c2200dc5db15d9004e47d801305361cfa009c96b002610a486c873f0c0a10741ec87eb01aa0c2c529401389fe19bc7b740118bc61534576400d8bce01e2004c5751345001e0068d730012001c1588637001a41c401482870422006c168400d800e0034004865900023fdc030400d8012001c0008011005204b4375828703d2106c142829d038237c40068e7e8023002432c8007000200440148f2d025a0a1c0f4855d050a) (ReplayFast.packedGroup 6 0x9c007803900860aac02640438a9a007c2b1800d016a010c031405b8a9a007c0238007000600dc06a8109007200d42b1842900020a6c00a860f013a179c3b187c70f4a016c013c02700bd011e2a6801f0bc60034023808080af01dc029c5db00a50016002800300ad0196018840080b710d40194051806200b41fe4019801a01ec00c8066808309cc020404d801a01d2020c01f0bc600dc020804780020042022c007012d010601b800d010100fe17d80148077034c0538505015100862738020805b0f6c01040278a52008200ec0470e7d00560168015010a178c2f28064802b005403d80c2802b000c04c801d00761a5401f8027002900ee0018099003a01e4028800701721bdc3e38731006e02ec0668014803b0074016c06900ad007603f8003013209cc00f85e30bc2021406180592172035c03e84ff005a01e405d802100a2007405b803b0025007627f807d008210d40fb805b03a63c4200ac021003a02ec00a87810e6e3dec026401582f602ec1a2870b018a052c037824b008a45442eb801f07a2178c0f38085002a02da037c0bb068a01a402b83250e6e1f3403780890cf6142403c8273009e007c2f080c281131854339805a80df0d1470787630c2a00e442b84d680d317742ed80658186153400f40458bce0114026405b89a61e043bf87370f962362028c5030a12143401085610189013600380b8805f031c7934025817a4452011c2fb011d00660008088801f003404840038006001c0348889004600640074023853a091400cc01900de0a7200cc2430049003e123802480070144001800f0c4a0232007c00f0a561a32007d14d0bde174c02d800f0d0a1374026400f80ca00bc00c84ef10f5000e02885ef001e008c00140118022021204ec2a9054e0272034d1371dbe45342bc821880cb036c034806481b701ec002806680f709cc2f0801e80cb149439e4037806e049403d8065003d00de12d833520a5004600880368037004400d40d9802243f2049c01101250076008801c80ef004403b405d8022017201cc011007100f6008803c8057004401540d7802203ba06ac01103f5034e008900a81a300445a840cf80222b62065c011161903260088b74818b004454440c3802229b2060c011122d02fe00888e28177004453040b98022294a05bc01114f502d600889b0816700444e240b180222842057c011145502b60088a3e8157004459140a980222e22053c0111751028e0088af8814300445b5409f802227ca04ec0111581026e0088b06813300445594097802227aa04ac01112050246008897881170044493408980222612043c0111439021600889d88103004449e407f802223d203ac01112d501ce008891080db004447d40638022264a024c011121900b603e802d0091017e2b0802080230044029c273003d004600380130022018c264805301ba017a029c00700c6014c008404789fe0cf485b87eb008e096406780db113101962f0806680bf0cec47440538026076427c86cb00a500de0038ff2803f00dc000801e8007000c4034059800636aa027c003069101360018e668093000c778404780061f12014c013008e03940a2838d0d8e007c2638065005100c62788020805f17bc6c4402180420202013c00300d900860008021000e00040069078804300344d34009801a01fa001c0030c6e004c61980288007004c02c80030992017c334866303ae43bc4014003800e000c33486330c3a188c33586630c4200840d98091036a06bc19684e5001218cc31b8c71003e00440fd402180be086c08d80030c3a198c026807300ea021433880310d1606fc877852b02a6128402780bd0c6a3fa43198637005e007c01980791d5a11643b5878b04a22f446378021185a012401340858c66188c33586350c6e0214017801f0066022c2518011015207ec88783591871021631b807880eb187433186370a061a2c03a807880130fac008800880eb18dc017850d011501ce31a80030c3a198c31b8419005e00cc03c80730a061434345808a80e7128c219861d0cc614ec3c5878d0ed61dd422c80bd02a603ec0df847f0d1604a2026c05f023606f40e081b90e36054c05e804d07720efc334862109ca18cc31a8637005e007c0198079010210cc38b85050ede2f6c64d8c391826308c6418c7b013a02b423d857d0f520b5c3d1404d838219a431081b909ca18d410d86330c6e00bc00f803300f20204756850517b6324405088550093101c35a87670bc2176c2114003800618cc31b8053003d000e001829d00de012426080128093004c8d491188083142402040438a1210d43e0403b81be436a018c03b006225740094031800e018c0184019803200ee0088031800a09cc01840198076006402184cd0ca6006a021c03b0ca62b242f0816f15d900ee17d8074803301d432780390086194c32886390c4a3fa401d801916a22b6415380491002158c1398b7c80932cb41bd837d0b122df200cc03b0ca23fa4021865300322b445728ae11592141402684570ed21dac78a878b1dba37d41e8804915ed01361bd837d0b1a2bb200cc671009e193c01c80190ac615ec0428075054e00ec3288fe90c7214140cd828b07a2012200cc02500e619c4027808500ea00ec3288fe9004a086c32780390086194c31c86250a0a03f4009816f167e1fe404385670aca)) (q (ReplayFast.packedGroup 3 0x10a408280e6801b002c0008057002a008c00e80128017015c004c04f1fc6020a000c057006e001c06a8003012610a42a6801f0012002c02580a10a1a0734389800d0066000402a400b812610cc00580a70146128c155800f0076099a007c02d00a220241bd861f0071002e385802d0036014440482ab00c20dec01c8563001a005c05a80c700020052004c03701aa024c2a6801f01a202a406480cf02060aac018802d00ca2024035803922aa158c0af803d0042140c3e0400380a6000c0048001002a001c029869d0007001c001800b014600340598001007d002e023800b009e001c001803701aa042401c803500b6) (q (ReplayFast.packedGroup 2 0x1e000854d003e178c020809f015a02c40018087015e0184022400180ae000c01b80010156001c04a8009006e032c0558645013601c401580d9039a1c4c0178f2701aa009400a4007813610a402c90d900e200ac052802c8003015c001854d003e001c0058001001a003c03680c1011601cc0308048801f) (ReplayFast.packedGroup 1 0x190052006402980050006153400f85e300ae00040438041000e002405f809f015a0174385802d04d900262f181e10021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29409 : (runProg 6 (evenMask 217) (s29409,get4 s29409 0) p29409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h82 h96 h100 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5265,Z917,Z917⟩,⟨(R Z1974 u118 118),Z6150,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2897,(R Z7405 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4856,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),Z5383,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,⟨Z3254,(R Z7641 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R Z515 u15 15),Z4973,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1398 28),(R Z5540 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2396,Z6858,Z2396,Z2396⟩,Z3471⟩,⟨⟨Z657,Z5143,Z657,Z657⟩,⟨(R u100 Z1739 100),Z5808,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u54 Z2572 54),(R Z7143 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4759,Z35,Z35⟩,⟨Z973,Z5289,Z973,Z973⟩,⟨(R Z2052 u36 36),Z6274,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2952 121),Z7462,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4875,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5402,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3322,(R Z7721 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u28 Z549 28),Z5046,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5584 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2433,Z6911,Z2433,Z2433⟩,Z3545⟩,⟨⟨Z696,Z5166,Z696,Z696⟩,⟨Z1763,(R Z5841 u124 124),Z1763,Z1763⟩,⟨Z2656,Z7199,Z2656,Z2656⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4782 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5313,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u121 Z2117 121),(R Z6366 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R (R Z7499 u82 82) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,(R Z4903 u124 124),Z452,Z452⟩,⟨(R u121 Z1280 121),(R Z5429 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2277 100),Z6760,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3380,(R Z7789 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z574,Z5073,Z574,Z574⟩,⟨Z1553,Z5742,Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6988,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3614⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5190 u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1857 100),Z5958,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2679,Z7272,Z2679,Z2679⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4803,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1076,(R Z5338 u124 124),Z1076,Z1076⟩,⟨Z2171,Z6506,Z2171,Z2171⟩,⟨(R (R Z3092 u58 58) u64 64),Z7582,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4934,Z480,Z480⟩,⟨Z1367,(R Z5486 u124 124),Z1367,Z1367⟩,⟨Z2339,Z6807,Z2339,Z2339⟩,Z3428⟩,⟨⟨Z609,Z5094,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7044,Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7347,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4736,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z5270,Z942,Z942⟩,⟨(R u7 Z1984 7),(R Z6178 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,Z7414,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z302 7),Z4861,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5388 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2223,Z6654,Z2223,Z2223⟩,⟨(R Z3259 u125 125),Z7661,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u79 Z520 79),Z5015,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1404 28),Z5550,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,Z3495⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5148,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,(R Z5816 u124 124),Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u118 118),Z7160,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z978 28),Z5295,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2068 100),Z6302,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2957 121),Z7474,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6727,Z2248,Z2248⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z554 28),Z5057,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1475,Z5719,Z1475,Z1475⟩,⟨(R u79 Z2440 79),Z6928,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3566⟩,⟨⟨Z702,Z5171,Z702,Z702⟩,⟨(R Z1790 u36 36),(R Z5852 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2661 u116 116),Z7221,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4788,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5319,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u121 Z2125 121),(R Z6382 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z7518 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,Z4912,Z460,Z460⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5462 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u100 Z2286 100),Z6775,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3386,Z7804,Z3386,Z3386⟩⟩,⟨⟨Z581,Z5079,Z581,Z581⟩,⟨Z1564,(R Z5752 u124 124),Z1564,Z1564⟩,⟨Z2491,Z7006,Z2491,Z2491⟩,Z3620⟩,⟨⟨Z771,Z5197,Z771,Z771⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5974 u82 82),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2691 u36 36),(R Z7281 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4807,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1083 54),Z5367,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2183,(R Z6526 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3205 126),Z7599,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,Z4942,Z484,Z484⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R Z2346 u125 125),(R Z6816 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨(R Z625 u15 15),Z5099,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5786 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z7064,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),Z5219,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨Z2830,Z7366,Z2830,Z2830⟩,(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5275 u124 124),Z958,Z958⟩,⟨(R u7 Z1992 7),Z6214,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u118 118),Z7430,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4866 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨Z2233,Z6678,Z2233,Z2233⟩,⟨(R u126 Z3292 126),Z7674,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u79 Z526 79),(R Z5027 u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1409 28),(R Z5564 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2413,(R Z6876 u116 116),Z2413,Z2413⟩,Z3503⟩,⟨⟨Z683,Z5154,Z683,Z683⟩,⟨(R u100 Z1751 100),Z5825,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z7182,Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,Z5300,Z982,Z982⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7479,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4887 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5415 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,Z6742,Z2255,Z2255⟩,⟨Z3355,(R Z7780 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u28 Z558 28),Z5063,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1498 u125 125),Z5726,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,(R Z6953 u82 82),Z2454,Z2454⟩,Z3591⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5176 u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5860 u124 124),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2665,Z7257,Z2665,Z2665⟩,Z3859⟩⟩,⟨⟨⟨Z162,Z4792,Z162,Z162⟩,⟨(R Z1047 u53 53),Z5324,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2136,(R Z6398 u82 82),Z2136,Z2136⟩,⟨(R u121 Z3056 121),(R Z7534 u82 82),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z469,Z4918,Z469,Z469⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5471 u124 124),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6785,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,Z7833,Z3415,Z3415⟩⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨Z1592,(R Z5759 u124 124),Z1592,Z1592⟩,⟨Z2499,Z7022,Z2499,Z2499⟩,Z3642⟩,⟨⟨(R Z780 u15 15),Z5201,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u117 Z2764 117),Z7298,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4031⟩⟩,⟨⟨⟨Z269,Z4812,Z269,Z269⟩,⟨Z1110,Z5374,Z1110,Z1110⟩,⟨Z2188,Z6590,Z2188,Z2188⟩,⟨Z3211,Z7618,Z3211,Z3211⟩⟩,⟨⟨Z488,Z4947,Z488,Z488⟩,⟨(R Z1389 u92 92),Z5500,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2382 126),Z6824,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩,⟨⟨Z635,Z5108,Z635,Z635⟩,⟨(R u65 Z1700 65),Z5796,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7091 u82 82),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3715⟩,⟨⟨(R u65 Z856 65),Z5232,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1946 u46 46),Z6090,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2856,Z7377,Z2856,Z2856⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4751,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5280,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2030,(R Z6238 u82 82),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4870,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5397,Z1205,Z1205⟩,⟨Z2238,(R Z6694 u116 116),Z2238,Z2238⟩,⟨Z3317,Z7684,Z3317,Z3317⟩⟩,⟨⟨(R Z543 u67 67),Z5041,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5574,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2425 u15 15),Z6895,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3519⟩,⟨⟨Z691,Z5160,Z691,Z691⟩,⟨Z1755,(R Z5835 u124 124),Z1755,Z1755⟩,⟨Z2635,Z7194,Z2635,Z2635⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z987 28),(R Z5305 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2099 57),Z6338,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z7490 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4892 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2270 100),Z6752,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3373,(R Z7785 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z564,Z5067,Z564,Z564⟩,⟨(R u126 Z1544 126),Z5735,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2472,Z6973,Z2472,Z2472⟩,Z3608⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5182,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u100 Z1849 100),Z5867,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2671,(R Z7263 u116 116),Z2671,Z2671⟩,Z3863⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4797 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u117 Z1056 117),Z5332,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6434,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z7554 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z476,Z4926,Z476,Z476⟩,⟨(R u28 Z1346 28),(R Z5479 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2321 u61 61),(R Z6798 u82 82),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3422,(R Z7844 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z596 u92 92),Z5088,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5769,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2503,Z7031,Z2503,Z2503⟩,Z3651⟩,⟨⟨Z797,(R Z5206 u124 124),Z797,Z797⟩,⟨(R u117 Z1903 117),Z6014,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7314 u82 82),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4171⟩⟩,⟨⟨⟨Z291,(R Z4824 u124 124),Z291,Z291⟩,⟨(R Z1126 u118 118),Z5379,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2207,Z6614,Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),Z7622,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z492,Z4960,Z492,Z492⟩,⟨Z1393,(R Z5508 u124 124),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z6850,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3456⟩,⟨⟨(R Z650 u69 69),(R Z5113 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7124,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3733⟩,⟨⟨Z879,Z5260,Z879,Z879⟩,⟨Z1963,Z6118,Z1963,Z1963⟩,⟨(R u54 Z2879 54),(R Z7386 u116 116),(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R Z4685 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5266 u124 124),Z938,Z938⟩,⟨(R Z1975 u118 118),Z6158,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2912,(R Z7406 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4857 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),Z5384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z6642,Z2217,Z2217⟩,⟨Z3255,Z7654,Z3255,Z3255⟩⟩,⟨⟨Z517,(R Z4977 u124 124),Z517,Z517⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5545,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩,Z3472⟩,⟨⟨Z663,Z5145,Z663,Z663⟩,⟨(R u100 Z1740 100),(R Z5809 u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,Z7152,Z2576,Z2576⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R Z5290 u124 124),Z974,Z974⟩,⟨(R Z2053 u36 36),Z6282,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2953 121),Z7463,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5403,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,⟨Z3323,(R Z7728 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z551,(R Z5049 u124 124),Z551,Z551⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5586 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u79 Z2434 79),Z6912,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3546⟩,⟨⟨Z699,Z5167,Z699,Z699⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨Z2657,(R Z7200 u116 116),Z2657,Z2657⟩,Z3833⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4783,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z5316,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6370 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7506 u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,Z4904,Z453,Z453⟩,⟨Z1288,Z5430,Z1288,Z1288⟩,⟨(R u100 Z2279 100),(R Z6762 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3382,Z7791,Z3382,Z3382⟩⟩,⟨⟨Z576,Z5074,Z576,Z576⟩,⟨(R u32 Z1554 32),(R Z5745 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2482,(R Z6990 u116 116),Z2482,Z2482⟩,Z3615⟩,⟨⟨(R u79 Z754 79),Z5191,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1859 100),Z5962,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2681,Z7278,Z2681,Z2681⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4804,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5339,Z1077,Z1077⟩,⟨Z2175,Z6514,Z2175,Z2175⟩,⟨(R u126 Z3200 126),Z7584,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z481,(R Z4935 u124 124),Z481,Z481⟩,⟨Z1378,Z5487,Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z6811,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨(R Z620 u15 15),Z5095,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1666 1),(R Z5777 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨(R u1 Z819 1),Z5214,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7349,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z945,Z5271,Z945,Z945⟩,⟨(R u7 Z1986 7),Z6186,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2925 u116 116) u118 118),Z7417,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z4862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5389,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2224,Z6662,Z2224,Z2224⟩,⟨(R Z3260 u125 125),Z7663,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z522,Z5018,Z522,Z522⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5553,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2406,Z6871,Z2406,Z2406⟩,Z3498⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5150,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z7167,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4766 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R Z5296 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2070,Z6306,Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z7475,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z6731,Z2249,Z2249⟩,⟨Z3351,(R Z7774 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨(R Z1495 u125 125),Z5720,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u79 Z2443 79),Z6940,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3570⟩,⟨⟨Z703,Z5172,Z703,Z703⟩,⟨(R u100 Z1793 100),Z5854,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2662 u116 116),Z7232,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5320,Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z6386 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R (R Z7520 u82 82) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z461,Z4914,Z461,Z461⟩,⟨Z1320,Z5464,Z1320,Z1320⟩,⟨(R Z2291 u124 124),(R Z6779 u82 82),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3388,Z7818,Z3388,Z3388⟩⟩,⟨⟨Z583,Z5080,Z583,Z583⟩,⟨Z1566,Z5754,Z1566,Z1566⟩,⟨Z2493,(R Z7007 u116 116),Z2493,Z2493⟩,Z3632⟩,⟨⟨(R u32 Z772 32),Z5198,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5978,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u117 Z2757 117),Z7282,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3885⟩⟩,⟨⟨⟨Z247,Z4808,Z247,Z247⟩,⟨(R u54 Z1086 54),Z5370,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2185,Z6570,Z2185,Z2185⟩,⟨(R u126 Z3206 126),(R Z7603 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z485,Z4944,Z485,Z485⟩,⟨Z1386,Z5496,Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z6817,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩,⟨⟨(R u79 Z629 79),(R Z5100 u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1694 65),(R Z5788 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7073,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R Z5220 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u54 Z1936 54),Z6070,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2849 u53 53),(R Z7368 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4748,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u87 87),Z5276,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u7 Z1995 7),Z6222,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u116 116) u118 118),Z7438,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4867,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u32 Z1193 32),Z5394,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2235,(R Z6682 u116 116),Z2235,Z2235⟩,⟨(R u126 Z3293 126),Z7675,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z529,Z5030,Z529,Z529⟩,⟨(R u28 Z1410 28),Z5566,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2415,Z6878,Z2415,Z2415⟩,Z3505⟩,⟨⟨Z684,(R Z5155 u124 124),Z684,Z684⟩,⟨(R u100 Z1752 100),(R Z5826 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,Z7183,Z2620,Z2620⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z984 28),(R Z5301 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2086 57),Z6326,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7480,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4888,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5417 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z6744,Z2258,Z2258⟩,⟨Z3357,Z7782,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z560 28),Z5064,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 Z1533 126),(R Z5730 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2459,(R Z6955 u82 82),Z2459,Z2459⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5178,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1845 100),Z5861,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2667,Z7259,Z2667,Z2667⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4793,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1048 u53 53),(R Z5325 u124 124),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z2145,Z6418,Z2145,Z2145⟩,⟨(R u121 Z3057 121),(R Z7535 u82 82),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z470,(R Z4919 u124 124),Z470,Z470⟩,⟨(R (R Z1340 u82 82) u92 92),Z5472,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6787,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3417,(R Z7835 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z593 u92 92),Z5085,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u79 Z1598 79),Z5762,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2500,Z7023,Z2500,Z2500⟩,Z3644⟩,⟨⟨(R u79 Z785 79),Z5202,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1893,Z5998,Z1893,Z1893⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7301,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4037⟩⟩,⟨⟨⟨Z270,Z4815,Z270,Z270⟩,⟨Z1116,Z5375,Z1116,Z1116⟩,⟨Z2189,(R Z6594 u116 116),Z2189,Z2189⟩,⟨Z3228,Z7619,Z3228,Z3228⟩⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨(R Z1390 u92 92),(R Z5501 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2384 126),Z6825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩,⟨⟨(R u79 Z638 79),Z5109,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1701 65),Z5799,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z7101,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩,⟨⟨(R Z859 u82 82),(R Z5233 u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1954,(R Z6094 u116 116),Z1954,Z1954⟩,⟨(R u117 Z2862 117),Z7383,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5282,Z970,Z970⟩,⟨Z2032,Z6246,Z2032,Z2032⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7457,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4871,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1221,Z5398,Z1221,Z1221⟩,⟨Z2239,(R Z6702 u116 116),Z2239,Z2239⟩,⟨Z3318,Z7699,Z3318,Z3318⟩⟩,⟨⟨Z546,Z5042,Z546,Z546⟩,⟨(R u28 Z1414 28),(R Z5575 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2428,Z6897,Z2428,Z2428⟩,Z3521⟩,⟨⟨Z692,Z5162,Z692,Z692⟩,⟨Z1756,(R Z5837 u124 124),Z1756,Z1756⟩,⟨Z2639,Z7196,Z2639,Z2639⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z988 28),Z5306,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u57 Z2102 57),(R Z6342 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),(R Z7492 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4893,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2272,Z6755,Z2272,Z2272⟩,⟨Z3375,Z7786,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z565 28),Z5070,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u126 Z1545 126),(R Z5736 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6976,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5184,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1851 100),(R Z5868 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2673,Z7266,Z2673,Z2673⟩,Z3864⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4798,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u117 Z1058 117),Z5333,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6442 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3069 u124 124),(R (R Z7555 u82 82) u116 116),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z477,Z4927,Z477,Z477⟩,⟨(R u28 Z1347 28),Z5480,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2326,(R Z6800 u82 82),Z2326,Z2326⟩,⟨Z3424,(R Z7849 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z597 u92 92),Z5091,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5771,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2504,(R Z7032 u116 116),Z2504,Z2504⟩,Z3665⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5207,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u117 Z1905 117),Z6018,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7326,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨Z292,Z4825,Z292,Z292⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5380 u124 124),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2209,Z6618,Z2209,Z2209⟩,⟨(R (R Z3234 u61 61) u64 64),Z7637,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4964 u124 124),Z493,Z493⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5534,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2391 126),Z6852,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩,⟨⟨Z652,Z5138,Z652,Z652⟩,⟨Z1712,Z5804,Z1712,Z1712⟩,⟨Z2560,Z7137,Z2560,Z2560⟩,Z3735⟩,⟨⟨Z885,Z5261,Z885,Z885⟩,⟨Z1965,Z6122,Z1965,Z1965⟩,⟨Z2888,Z7387,Z2888,Z2888⟩,(R Z4687 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4734,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5267,Z940,Z940⟩,⟨(R Z1976 u118 118),(R Z6162 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2913,(R Z7407 u82 82),Z2913,Z2913⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4859,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5385,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z6646 u116 116),Z2220,Z2220⟩,⟨Z3256,Z7656,Z3256,Z3256⟩⟩,⟨⟨(R Z518 u15 15),(R Z5010 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5546,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2402,(R Z6867 u116 116),Z2402,Z2402⟩,Z3489⟩,⟨⟨(R Z674 u46 46),(R Z5146 u124 124),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1741 100),Z5810,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u54 Z2579 54),Z7158,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z975 28),Z5292,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2055 u36 36),(R Z6286 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z7464,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2245,Z6725,Z2245,Z2245⟩,⟨Z3325,Z7769,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z552 28),(R Z5054 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5711,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u79 Z2437 79),Z6914,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3563⟩,⟨⟨Z700,Z5169,Z700,Z700⟩,⟨(R Z1787 u36 36),(R Z5845 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,(R Z7209 u82 82),Z2658,Z2658⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5317,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u121 Z2121 121),(R Z6374 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z7508 u82 82),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z456,Z4905,Z456,Z456⟩,⟨(R u28 Z1291 28),Z5458,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2281,Z6771,Z2281,Z2281⟩,⟨Z3384,(R Z7792 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z577,Z5077,Z577,Z577⟩,⟨(R u32 Z1557 32),(R Z5750 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2486,Z7003,Z2486,Z2486⟩,Z3618⟩,⟨⟨Z758,(R Z5192 u124 124),Z758,Z758⟩,⟨(R u100 Z1862 100),Z5966,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2684,Z7279,Z2684,Z2684⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5363,Z1079,Z1079⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,⟨(R u126 Z3202 126),(R Z7586 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z482,Z4937,Z482,Z482⟩,⟨Z1381,(R Z5492 u124 124),Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z6812,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩,⟨⟨(R Z621 u15 15),Z5096,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1672 1),Z5778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7049,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3691⟩,⟨⟨(R u1 Z821 1),Z5215,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7351 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4740,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z5272,Z947,Z947⟩,⟨(R u7 Z1987 7),Z6202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7423,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z4863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5390,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,(R Z6666 u116 116),Z2230,Z2230⟩,⟨(R Z3261 u125 125),Z7667,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z523,(R Z5019 u124 124),Z523,Z523⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5557 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2407,(R Z6872 u116 116),Z2407,Z2407⟩,Z3500⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5151,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1749 100),(R Z5821 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z7169,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4768,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z5297,Z980,Z980⟩,⟨(R u100 Z2073 100),Z6314,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2962 121),Z7476,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5410 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2252,Z6733,Z2252,Z2252⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z556 28),Z5059,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1496 u125 125),(R Z5723 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u79 Z2446 79),Z6941,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3575⟩,⟨⟨Z704,Z5173,Z704,Z704⟩,⟨(R u100 Z1794 100),(R Z5855 u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2663 u116 116),Z7233,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4790,Z141,Z141⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨(R u121 Z2128 121),(R Z6390 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7532 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z464,Z4915,Z464,Z464⟩,⟨(R (R Z1336 u82 82) u92 92),Z5466,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,⟨Z3412,Z7819,Z3412,Z3412⟩⟩,⟨⟨Z585,Z5081,Z585,Z585⟩,⟨(R Z1579 u15 15),Z5755,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2495,Z7011,Z2495,Z2495⟩,Z3633⟩,⟨⟨(R u32 Z774 32),Z5199,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5982,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u117 Z2758 117),(R Z7288 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3886⟩⟩,⟨⟨⟨Z267,Z4810,Z267,Z267⟩,⟨Z1088,(R Z5371 u124 124),Z1088,Z1088⟩,⟨Z2186,Z6578,Z2186,Z2186⟩,⟨(R u126 Z3209 126),Z7606,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z486,Z4945,Z486,Z486⟩,⟨Z1387,(R Z5497 u124 124),Z1387,Z1387⟩,⟨(R u126 Z2377 126),Z6821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3447⟩,⟨⟨Z631,Z5101,Z631,Z631⟩,⟨(R u65 Z1695 65),Z5790,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z7076,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u65 Z853 65),Z5221,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u117 Z2852 117),Z7371,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u87 87),Z5277,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),(R Z6226 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z7440,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4868,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u32 Z1197 32),(R Z5395 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2236,Z6686,Z2236,Z2236⟩,⟨(R u126 Z3304 126),(R Z7676 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z535,Z5036,Z535,Z535⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5570 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2423 u15 15),(R Z6879 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3506⟩,⟨⟨Z685,Z5158,Z685,Z685⟩,⟨(R u100 Z1753 100),Z5827,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2623,Z7184,Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z985 28),Z5302,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u57 Z2089 57),Z6330,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7483,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4889,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6749,Z2261,Z2261⟩,⟨Z3359,Z7783,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z562 28),Z5065,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1535 126),Z5731,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,(R (R Z6957 u82 82) u116 116),Z2461,Z2461⟩,Z3595⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5180,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1846 100),(R Z5862 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2668,Z7261,Z2668,Z2668⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4794,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1049 u53 53),Z5326,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R u121 Z3058 121),(R (R Z7537 u82 82) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z472,Z4921,Z472,Z472⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6789,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3418,(R Z7838 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z594,(R Z5086 u124 124),Z594,Z594⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5766 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2501,(R Z7025 u116 116),Z2501,Z2501⟩,Z3647⟩,⟨⟨(R u79 Z788 79),Z5203,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1894 u53 53),Z6002,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7302,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4103⟩⟩,⟨⟨⟨Z271,Z4816,Z271,Z271⟩,⟨(R (R Z1124 u82 82) u118 118),Z5376,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2196,Z6602,Z2196,Z2196⟩,⟨Z3231,Z7620,Z3231,Z3231⟩⟩,⟨⟨Z490,(R Z4950 u124 124),Z490,Z490⟩,⟨(R Z1391 u92 92),Z5502,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z6835,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3454⟩,⟨⟨(R u79 Z641 79),Z5110,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1703 65),(R Z5800 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z7112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨Z875,Z5234,Z875,Z875⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨(R (R Z2876 u87 87) u103 103),Z7384,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z5283 u124 124),Z971,Z971⟩,⟨Z2044,Z6262,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7458,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4873,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5400,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2240,(R Z6710 u116 116),Z2240,Z2240⟩,⟨Z3319,Z7701,Z3319,Z3319⟩⟩,⟨⟨Z547,Z5044,Z547,Z547⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨Z2430,Z6901,Z2430,Z2430⟩,Z3522⟩,⟨⟨Z693,(R Z5163 u124 124),Z693,Z693⟩,⟨Z1757,Z5838,Z1757,Z1757⟩,⟨Z2651,Z7197,Z2651,Z2651⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4779,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z990 28),(R Z5310 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2112 121),(R Z6350 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z7495 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4896 u124 124),Z440,Z440⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2273 100),Z6756,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3376,Z7787,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z566 28),(R Z5071 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 Z1546 126),Z5740,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6978,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5185 u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u100 Z1853 100),(R Z5872 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2675,Z7267,Z2675,Z2675⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4799,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u117 Z1067 117),Z5334,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6446,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u28 Z3080 28),(R Z7558 u82 82),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z478,Z4931,Z478,Z478⟩,⟨(R u28 Z1349 28),Z5482,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2332,(R Z6801 u82 82),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R Z598 u92 92),Z5092,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5772 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2505,Z7033,Z2505,Z2505⟩,Z3670⟩,⟨⟨Z811,Z5208,Z811,Z811⟩,⟨(R u117 Z1914 117),(R Z6022 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7337,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4235⟩⟩,⟨⟨⟨Z293,Z4852,Z293,Z293⟩,⟨(R (R Z1128 u82 82) u118 118),Z5381,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2210,(R Z6622 u116 116),Z2210,Z2210⟩,⟨(R (R Z3235 u61 61) u64 64),Z7638,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4965,Z503,Z503⟩,⟨(R u28 Z1396 28),Z5536,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2393 126),Z6853,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3469⟩,⟨⟨Z653,Z5139,Z653,Z653⟩,⟨Z1729,(R Z5805 u124 124),Z1729,Z1729⟩,⟨Z2563,Z7139,Z2563,Z2563⟩,Z3737⟩,⟨⟨Z887,Z5262,Z887,Z887⟩,⟨(R Z1971 u118 118),Z6134,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2890 54),Z7392,(R u54 Z2890 54),(R u54 Z2890 54)⟩,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z5268,Z941,Z941⟩,⟨(R u7 Z1981 7),Z6174,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,(R Z7408 u82 82),Z2914,Z2914⟩⟩,⟨⟨(R Z298 u69 69),Z4860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z5387,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6650,Z2222,Z2222⟩,⟨(R Z3258 u125 125),(R Z7658 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z519 u15 15),Z5013,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5549 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2403,Z6868,Z2403,Z2403⟩,Z3491⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5147,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R Z5814 u124 124),Z1743,Z1743⟩,⟨(R Z2584 u58 58),Z7159,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z5293,Z976,Z976⟩,⟨(R u100 Z2067 100),(R Z6294 u82 82),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),Z7468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4881 u124 124),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5406 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,Z6726,Z2246,Z2246⟩,⟨Z3326,Z7770,Z3326,Z3326⟩⟩,⟨⟨Z553,(R Z5056 u124 124),Z553,Z553⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5715 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2439,Z6926,Z2439,Z2439⟩,Z3564⟩,⟨⟨Z701,(R Z5170 u124 124),Z701,Z701⟩,⟨(R Z1788 u36 36),(R Z5850 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2660 u116 116),(R Z7210 u82 82),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4785,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5318,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R Z6378 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R (R Z7510 u82 82) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4906,Z459,Z459⟩,⟨(R u28 Z1302 28),Z5461,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2283 100),Z6773,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3385,(R Z7796 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z579,Z5078,Z579,Z579⟩,⟨(R u32 Z1560 32),Z5751,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2488,Z7005,Z2488,Z2488⟩,Z3619⟩,⟨⟨(R u32 Z770 32),Z5193,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5970,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2687 u36 36),Z7280,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨Z2180,Z6522,Z2180,Z2180⟩,⟨(R u126 Z3203 126),Z7597,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z483,Z4938,Z483,Z483⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨(R Z2345 u125 125),Z6814,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨(R Z623 u15 15),Z5097,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5781 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z7062,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩,⟨⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1930 54),(R Z6046 u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2825,Z7364,Z2825,Z2825⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4744,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z5274,Z952,Z952⟩,⟨(R u7 Z1990 7),Z6210,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7428,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z4865,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z5391,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2232,Z6674,Z2232,Z2232⟩,⟨(R Z3263 u125 125),Z7673,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u79 Z525 79),Z5023,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5560,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2412,Z6874,Z2412,Z2412⟩,Z3501⟩,⟨⟨Z680,Z5152,Z680,Z680⟩,⟨(R u100 Z1750 100),Z5823,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z7173,Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4770,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),Z5298,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6318,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7477 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5411,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,Z6739,Z2254,Z2254⟩,⟨Z3353,Z7778,Z3353,Z3353⟩⟩,⟨⟨Z557,Z5062,Z557,Z557⟩,⟨(R Z1497 u125 125),Z5724,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2448 u103 103),Z6942,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3589⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5175,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1799 100),Z5856,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2664 u116 116),Z7242,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨Z158,Z4791,Z158,Z158⟩,⟨(R Z1046 u53 53),Z5322,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2131,(R (R Z6394 u82 82) u116 116),Z2131,Z2131⟩,⟨(R u121 Z3055 121),(R Z7533 u82 82),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z467,Z4916,Z467,Z467⟩,⟨(R Z1337 u92 92),Z5467,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2310,Z6784,Z2310,Z2310⟩,⟨Z3413,(R Z7828 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z587,Z5082,Z587,Z587⟩,⟨(R u79 Z1591 79),Z5758,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2497,Z7012,Z2497,Z2497⟩,Z3635⟩,⟨⟨(R u32 Z777 32),Z5200,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5986,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u117 Z2761 117),Z7289,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4029⟩⟩,⟨⟨⟨Z268,(R Z4811 u124 124),Z268,Z268⟩,⟨Z1105,Z5373,Z1105,Z1105⟩,⟨Z2187,Z6582,Z2187,Z2187⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7612,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z487,Z4946,Z487,Z487⟩,⟨(R Z1388 u92 92),Z5498,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2380 126),Z6823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449⟩,⟨⟨Z632,Z5107,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5794 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7089 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),Z5229,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1940 54),Z6086,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2853 117),Z7373,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z968 u67 67) u87 87),Z5279,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),Z6234,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4869,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1200 32),Z5396,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2237,Z6690,Z2237,Z2237⟩,⟨(R (R Z3315 u96 96) u124 124),Z7677,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5040 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5572,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2424 u15 15),(R Z6883 u116 116),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3517⟩,⟨⟨Z689,Z5159,Z689,Z689⟩,⟨(R u100 Z1754 100),(R Z5830 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2632,Z7193,Z2632,Z2632⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5304,Z986,Z986⟩,⟨(R u57 Z2095 57),Z6334,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7484 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4891,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5421,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R Z6750 u82 82),Z2269,Z2269⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z563 28),Z5066,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1536 126),Z5732,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,Z6965,Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5181 u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u100 Z1848 100),(R Z5866 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2670,Z7262,Z2670,Z2670⟩,Z3862⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4796,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1054,Z5330,Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),Z6426,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z7552 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4922,Z473,Z473⟩,⟨(R u28 Z1344 28),Z5476,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6791 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨(R Z595 u92 92),Z5087,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5768,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2502,Z7027,Z2502,Z2502⟩,Z3649⟩,⟨⟨(R u79 Z791 79),Z5205,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1902,Z6010,Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7303,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4131⟩⟩,⟨⟨⟨Z290,Z4820,Z290,Z290⟩,⟨(R (R Z1125 u82 82) u118 118),Z5377,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2198,Z6610,Z2198,Z2198⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7621 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4952,Z491,Z491⟩,⟨(R Z1392 u92 92),(R Z5506 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),(R Z6837 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3455⟩,⟨⟨Z644,Z5112,Z644,Z644⟩,⟨(R u65 Z1704 65),Z5801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3722⟩,⟨⟨Z877,Z5258,Z877,Z877⟩,⟨Z1959,(R Z6114 u82 82),Z1959,Z1959⟩,⟨Z2878,Z7385,Z2878,Z2878⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4757,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z972 28),Z5286,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2051 u36 36),Z6270,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u121 Z2951 121),(R Z7459 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4874 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5401 u124 124),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2241,Z6714,Z2241,Z2241⟩,⟨Z3320,Z7720,Z3320,Z3320⟩⟩,⟨⟨Z548,(R Z5045 u124 124),Z548,Z548⟩,⟨Z1461,Z5580,Z1461,Z1461⟩,⟨(R u79 Z2431 79),Z6908,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3524⟩,⟨⟨Z695,Z5164,Z695,Z695⟩,⟨Z1758,Z5840,Z1758,Z1758⟩,⟨Z2655,Z7198,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4781,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R Z5312 u124 124),Z1002,Z1002⟩,⟨(R u121 Z2115 121),(R Z6354 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7497 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4901 u124 124),Z450,Z450⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z6758,Z2275,Z2275⟩,⟨Z3378,Z7788,Z3378,Z3378⟩⟩,⟨⟨Z573,Z5072,Z573,Z573⟩,⟨(R Z1547 u96 96),(R Z5741 u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6980 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5186,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u100 Z1855 100),Z5954,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2677,Z7269,Z2677,Z2677⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4802,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5335,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2166,Z6470,Z2166,Z2166⟩,⟨(R u28 Z3091 28),Z7572,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z479,Z4932,Z479,Z479⟩,⟨Z1358,Z5485,Z1358,Z1358⟩,⟨Z2336,(R Z6802 u82 82),Z2336,Z2336⟩,Z3427⟩,⟨⟨Z599,Z5093,Z599,Z599⟩,⟨Z1659,Z5774,Z1659,Z1659⟩,⟨Z2506,Z7038,Z2506,Z2506⟩,Z3675⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6026,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7339,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4253⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4853,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),Z5382,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6626,Z2212,Z2212⟩,⟨Z3246,Z7639,Z3246,Z3246⟩⟩,⟨⟨(R Z514 u15 15),Z4969,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1397 28),Z5539,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2394 126),(R Z6854 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3470⟩,⟨⟨Z654,Z5142,Z654,Z654⟩,⟨(R Z1735 u36 36),Z5806,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u54 Z2566 54),Z7141,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3739⟩,⟨⟨Z888,Z5263,Z888,Z888⟩,⟨(R Z1973 u118 118),Z6146,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2891 54),Z7394,(R u54 Z2891 54),(R u54 Z2891 54)⟩,(R Z4703 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29409 ok29409)
